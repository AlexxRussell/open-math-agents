"""Checkpointed exhaustive field comparison for signed source degree eighteen."""

from contextlib import ExitStack
from hashlib import sha256
from itertools import combinations, groupby, islice
from math import isqrt
from os import environ
from pathlib import Path
from subprocess import PIPE, Popen, run
import sys

from field_arithmetic import primes_below, same_local_data, signed_square_relation


RESEARCH = Path(__file__).resolve().parent.parent
PREVIOUS = Path(environ.get('LTS_PREVIOUS_SEVENTEEN', RESEARCH / 'degree17')).resolve()
OLDER = Path(environ.get('LTS_PREVIOUS_SIXTEEN', RESEARCH / 'degree16')).resolve()
GP = environ.get('LTS_PARI_GP', 'gp')
BATCH = 32768
FIELD_PRIMES = primes_below(170)
OLD_PARTITIONS = 127
NEW_PARTITIONS = 193
OLD_PRIMES = primes_below(71)
OLD_COUNTS = {15: 4247437, 16: 9164215, 17: 17269595}
OLD_IRREDUCIBLES = {
    15: (1054827, 2760075),
    16: (3033304, 5344377),
    17: (16200252,),
    18: (),
}
STRONG_PRIMES = primes_below(116)[1:]
CHARACTERS = [(p, tuple(int(pow(r, (p-1)//2, p) != 1) for r in range(p)))
              for p in STRONG_PRIMES]


def parity_unit(d, p):
    parity = 0
    while d % p == 0:
        parity ^= 1
        d //= p
    return parity, d


def old_square_class(d):
    key = int(d < 0)
    for p in OLD_PRIMES:
        parity, unit = parity_unit(d, p)
        residue = unit % 8 if p == 2 else int(pow(unit % p, (p-1)//2, p) != 1)
        key = 16 * key + 2 * residue + parity
    return key


def strong_square_class(d):
    parity, unit = parity_unit(d, 2)
    key = (int(d < 0) << 4) | (unit % 8 << 1) | parity
    for p, char in CHARACTERS:
        r = d % p
        parity = 0
        if not r:
            parity, unit = parity_unit(d, p)
            r = unit % p
        key = (key << 2) | (char[r] << 1) | parity
    return key


def checkpoint_results(folder, index, rows, exact_irreducibility=True, prior_folder=None):
    header = b'' if exact_irreducibility else b'discriminant-only\n'
    signature = sha256(header + b''.join(rows)).hexdigest().encode()
    checkpoint = folder / f'checkpoint-{index:04}.txt'
    if prior_folder is not None and not checkpoint.exists():
        available = prior_folder / checkpoint.name
        if available.exists():
            checkpoint.hardlink_to(available)
    if checkpoint.exists():
        saved = checkpoint.read_bytes().splitlines()
        assert saved[0] == signature, checkpoint
        return saved[1:]
    gp_input = folder / 'current.gp'
    gp_input.write_bytes(b''.join(rows))
    evaluate = ('if(polisirreducible(f),print(i," ",poldisc(f)))' if exact_irreducibility
                else 'D=poldisc(f);if(D,print(i," ",D))')
    command = (
        f'v=readvec("{gp_input}");iferr(for(i=1,#v,f=Pol(v[i]);{evaluate}),'
        'e,print(e);quit(1));quit(0);\n'
    )
    result = run([GP, '-fq', '-s', '67108864'], input=command.encode(), capture_output=True,
                 timeout=90)
    if result.returncode or result.stderr:
        raise RuntimeError((result.stderr, result.stdout[-1000:]))
    temporary = checkpoint.with_suffix('.partial')
    temporary.write_bytes(signature + b'\n' + result.stdout)
    temporary.replace(checkpoint)
    return result.stdout.splitlines()


def coefficients(line):
    return tuple(map(int, line.strip()[1:-1].split(b',')))


def fresh_candidates(degree, resources):
    gen = resources.enter_context(Popen(['./generate', str(degree)], stdout=PIPE))
    if degree == 18:
        yield from gen.stdout
        assert gen.wait() == 0
        return
    old = resources.enter_context(Popen([str(PREVIOUS / 'generate'), str(degree)], stdout=PIPE))
    earlier = next(old.stdout, None)
    earlier_key = coefficients(earlier) if earlier is not None else None
    old_count = overlaps = extra = 0
    for line in gen.stdout:
        current = coefficients(line)
        while earlier is not None and earlier_key < current:
            old_count += 1
            earlier = next(old.stdout, None)
            earlier_key = coefficients(earlier) if earlier is not None else None
        if current == earlier_key:
            overlaps += 1
        else:
            extra += 1
            yield line
    old_count += int(earlier is not None) + sum(1 for _ in old.stdout)
    assert gen.wait() == 0 and old.wait() == 0
    assert old_count == OLD_COUNTS[degree]
    print(degree, 'old representatives', old_count, 'repeated by source degree 18', overlaps,
          'total candidates', old_count + extra, flush=True)


def classify(degree, folder, split_count):
    count = retained = 0
    exact_irreducibility = degree <= 16
    key_function = strong_square_class if degree == 18 else old_square_class
    with ExitStack() as resources:
        partitions = [
            resources.enter_context((folder / f'fields-{k:03}.txt').open('wb'))
            for k in range(split_count)
        ]
        source = fresh_candidates(degree, resources)
        for index in range(3000):
            rows = list(islice(source, BATCH))
            if not rows:
                break
            count += len(rows)
            last = 0
            prior_folder = None
            if degree == 18:
                prior_folder = Path('gp18-0000-0796' if index < 796 else 'gp18-0796-1591')
            for line in checkpoint_results(folder, index, rows, exact_irreducibility, prior_folder):
                i, D = map(int, line.split())
                assert D and last < i <= len(rows)
                last = i
                key = key_function(D)
                record = f'{key} {D} 1 '.encode() + rows[i-1]
                partitions[key % split_count].write(record)
                retained += 1
            if (index + 1) % 10 == 0:
                print(degree, 'through', index + 1, 'GP shards', count, 'fresh candidates',
                      flush=True)
        assert next(source, None) is None
    label = 'fresh irreducibles' if exact_irreducibility else 'nonzero discriminants'
    print(degree, 'fresh candidates', count, label, retained, flush=True)
    if degree == 18:
        assert count == 52110651
    (folder / 'classify-complete.txt').write_text(f'{count} {retained}\n')


def exact_irreducible(polynomials, folder):
    polynomials = sorted(set(polynomials))
    gp_input = folder / 'comparison.gp'
    command = (
        f'v=readvec("{gp_input}");iferr(for(i=1,#v,if(polisirreducible(Pol(v[i])),print(i))),'
        'e,print(e);quit(1));quit(0);\n'
    )
    exact = set()
    for start in range(0, len(polynomials), 8192):
        batch = polynomials[start:start+8192]
        gp_input.write_bytes(b'\n'.join(batch) + b'\n')
        result = run([GP, '-fq', '-s', '67108864'], input=command.encode(),
                     capture_output=True, timeout=90)
        if result.returncode or result.stderr:
            raise RuntimeError((result.stderr, result.stdout[-1000:]))
        indices = list(map(int, result.stdout.split()))
        assert all(1 <= i <= len(batch) for i in indices)
        exact.update(batch[i-1] for i in indices)
    return exact


def compare_fields(degree, folder, split_count):
    assert (folder / 'classify-complete.txt').is_file()
    possible = []
    previous = () if degree == 18 else (PREVIOUS,)
    if degree in (15, 16):
        previous += (OLDER,)
    older_counts = [0] * len(previous)
    for k in range(split_count):
        def records(path, fresh):
            with path.open('rb') as source:
                for line in source:
                    key, D, _, polynomial = line.split()
                    key = int(key)
                    assert key % split_count == k
                    yield key, int(D), fresh, polynomial
        name = f'fields-{k:03}.txt'
        current = list(records(folder / name, True))
        keys = {record[0] for record in current}
        for i, source in enumerate(previous):
            for record in records(source / f'shards-{degree}' / name, False):
                older_counts[i] += 1
                if record[0] in keys:
                    current.append(record)
        if not current:
            continue
        assert len({row[3] for row in current}) == len(current)
        current.sort()
        for _, rows in groupby(current, key=lambda row: row[0]):
            group = list(rows)
            if degree >= 17 and len(group) > 256:
                exact = exact_irreducible((row[3] for row in group if row[2]), folder)
                group = [row for row in group if not row[2] or row[3] in exact]
            for (_, D, fresh, left), (_, E, fresh2, right) in combinations(group, 2):
                if not fresh and not fresh2:
                    continue
                product = D * E
                if product < 0 or isqrt(product)**2 != product:
                    continue
                f, g = coefficients(left), coefficients(right)
                if not same_local_data(f, g, D, E, FIELD_PRIMES):
                    continue
                possible.append((left, right, f, g, D, E))
        if (k + 1) % 25 == 0:
            print(degree, 'compared', k + 1, 'field partitions', flush=True)
    assert tuple(older_counts) == OLD_IRREDUCIBLES[degree]
    if previous:
        print(degree, 'previous irreducible counts', older_counts, flush=True)
    print(degree, 'pairs before final irreducibility filter', len(possible), flush=True)
    exact = (exact_irreducible((row[i] for row in possible for i in (0, 1)), folder)
             if degree >= 17 else None)
    pairs = squares = 0
    for left, right, f, g, D, E in possible:
        if exact is not None and (left not in exact or right not in exact):
            continue
        pairs += 1
        if signed_square_relation(f, g) or signed_square_relation(g, f):
            squares += 1
        else:
            print('pair', (f, g, D, E), flush=True)
    print(degree, 'new pairs', pairs, 'squares', squares, flush=True)


if __name__ == '__main__':
    degree = int(sys.argv[1])
    assert 15 <= degree <= 18
    folder = Path(f'shards-{degree}')
    folder.mkdir(exist_ok=True)
    split_count = NEW_PARTITIONS if degree == 18 else OLD_PARTITIONS
    if sys.argv[2:] != ['compare']:
        (folder / 'classify-complete.txt').unlink(missing_ok=True)
        classify(degree, folder, split_count)
    compare_fields(degree, folder, split_count)
