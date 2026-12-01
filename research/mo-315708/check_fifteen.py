"""Checkpointed exact signed-polynomial screen using the C++ generator and PARI."""

from hashlib import sha256
from itertools import combinations, groupby, islice
from math import gcd, isqrt
from os import environ
from pathlib import Path
from subprocess import Popen, run, PIPE
import sys

from check_exact_nine import primes_below, root_count, symmetries
from check_exact_ten import same_local_data, signed_square_relation


GP = environ.get('LTS_PARI_GP', 'gp')
PRIMES = primes_below(170)
SQUARE_PRIMES = primes_below(47)
BATCH = 32768


def square_class_filter(discriminant):
    key = int(discriminant < 0)
    for p in SQUARE_PRIMES:
        parity, unit = 0, discriminant
        while unit % p == 0:
            parity ^= 1
            unit //= p
        residue = unit % 8 if p == 2 else int(pow(unit % p, (p - 1) // 2, p) != 1)
        key = 16 * key + 2 * residue + parity
    return key


def checkpoint_results(folder, batch, lines):
    signature = sha256(b''.join(lines)).hexdigest().encode()
    checkpoint = folder / f'checkpoint-{batch:04}.txt'
    if checkpoint.exists():
        saved = checkpoint.read_bytes().splitlines()
        if saved[0] == signature:
            return saved[1:]

    source = folder / 'current.gp'
    source.write_bytes(b''.join(lines))
    command = (
        f'v=readvec("{source}");iferr(for(i=1,#v,f=Pol(v[i]);'
        'if(polisirreducible(f),print(i," ",poldisc(f)))),e,'
        'print(e);quit(1));quit(0);\n'
    )
    result = run([GP, '-fq', '-s', '67108864'], input=command.encode(), capture_output=True,
                 timeout=45)
    if result.returncode or result.stderr:
        raise RuntimeError((result.stderr, result.stdout[-1000:]))
    temporary = checkpoint.with_suffix('.partial')
    temporary.write_bytes(signature + b'\n' + result.stdout)
    temporary.replace(checkpoint)
    return result.stdout.splitlines()


def coefficients(line):
    return tuple(map(int, line.strip()[1:-1].split(b',')))


def auto_bound(f, D):
    # Avoid retaining the millions of polynomial arguments at this stage.
    bound = len(f) - 1
    stab = 1 + sum(f == g for g in symmetries(f)) if bound % 2 == 0 else 1
    for p in PRIMES:
        if D % p == 0:
            continue
        bound = gcd(bound, root_count.__wrapped__(f, p))
        if bound == stab:
            return None
    return stab, bound


def screen(degree):
    folder = Path(f'shards-{degree}')
    folder.mkdir(exist_ok=True)
    count = 0
    records = []
    exceptions = []
    with Popen(['./generate', str(degree)], stdout=PIPE) as generator:
        for batch in range(1000):
            lines = list(islice(generator.stdout, BATCH))
            if not lines:
                break
            count += len(lines)
            previous = 0
            for row in checkpoint_results(folder, batch, lines):
                i, D = map(int, row.split())
                assert D and previous < i <= len(lines)
                previous = i
                line = lines[i - 1]
                if degree > 13:
                    f = coefficients(line)
                    side = auto_bound(f, D)
                    if side is not None:
                        print('exception', (f, D, *side), flush=True)
                        exceptions.append((f, D, *side))
                records.append((square_class_filter(D), D, line))
            if (batch + 1) % 5 == 0:
                print(degree, 'through', batch + 1, 'shards', count, 'candidates', flush=True)
        assert generator.wait() == 0
    print(degree, 'candidates', count, 'irreducibles', len(records), flush=True)
    print(degree, 'exceptions', {f: (D, s, k) for f, D, s, k in exceptions}, flush=True)
    pair_count = square_count = 0
    records.sort()
    for _, group in groupby(records, key=lambda row: row[0]):
        for (_, D, left), (_, E, right) in combinations(group, 2):
            if D * E < 0 or isqrt(D * E) ** 2 != D * E:
                continue
            f, g = coefficients(left), coefficients(right)
            if not same_local_data(f, g, D, E, PRIMES):
                continue
            pair_count += 1
            if signed_square_relation(f, g) or signed_square_relation(g, f):
                square_count += 1
            else:
                print('pair', (f, g, D, E), flush=True)
    print(degree, 'pairs', pair_count, 'squares', square_count, flush=True)


if __name__ == '__main__':
    screen(int(sys.argv[1]))
