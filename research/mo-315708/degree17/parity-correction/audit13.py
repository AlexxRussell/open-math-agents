"""Certify the degree-17 signed source correction for degree-13 proper factors."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from math import isqrt
from os import environ
from pathlib import Path
from subprocess import run

from field_arithmetic import canon, evaluate, primes_below, same_local_data, signed_square_relation

PARTITIONS = 127
PRIMES = primes_below(170)
KEY_PRIMES = primes_below(71)
BATCH = 8192
CANDIDATE_DIGEST = '7b2ca7687fba521df2604c07bb38f5d402851e8ff71b3e2a6f3130f22495a9bd'


def coefficients(raw):
    return tuple(map(int, raw[1:-1].split(b',')))


def square_class(disc):
    assert disc
    key = int(disc < 0)
    for p in KEY_PRIMES:
        unit, parity = disc, 0
        while unit % p == 0:
            parity ^= 1
            unit //= p
        res = unit % 8 if p == 2 else int(pow(unit % p, (p-1)//2, p) != 1)
        key = 16 * key + 2 * res + parity
    return key


def previous_records(directories):
    for directory in directories:
        count = 0
        for partition in range(PARTITIONS):
            path = directory / 'shards-13' / f'fields-{partition:03}.txt'
            for row in path.open('rb'):
                key, disc, _, poly = row.split()
                key, disc = int(key), int(disc)
                assert key % PARTITIONS == partition and key == square_class(disc), (path, row)
                count += 1
                yield key, disc, poly
        print(f'Loaded {count} irreducible records from {directory}', flush=True)
        assert count == directories[directory]


def irreducible_batches(polynomials, gp, cache):
    cache.mkdir(exist_ok=True)
    for start in range(0, len(polynomials), BATCH):
        batch = polynomials[start:start+BATCH]
        rows = b'\n'.join(batch) + b'\n'
        signature = sha256(rows).hexdigest().encode()
        checkpoint = cache / f'checkpoint-{start//BATCH:04}.txt'
        if checkpoint.is_file():
            header, *output = checkpoint.read_bytes().splitlines()
            assert header == signature, checkpoint
        else:
            batch_file = cache / 'batch.gp'
            batch_file.write_bytes(rows)
            script = (
                f'v=readvec("{batch_file.resolve()}");'
                'iferr(for(i=1,#v,f=Pol(v[i]);'
                'if(polisirreducible(f),print(i," ",poldisc(f)))),'
                'e,print(e);quit(1));quit(0);\n'
            )
            result = run([gp, '-fq', '-s', '67108864'], input=script.encode(),
                         capture_output=True, check=True, timeout=90)
            assert not result.stderr, result.stderr
            output = result.stdout.splitlines()
            temp = checkpoint.with_suffix('.partial')
            temp.write_bytes(signature + b'\n' + result.stdout)
            temp.replace(checkpoint)
        last = 0
        for line in output:
            index, disc = map(int, line.split())
            assert last < index <= len(batch) and disc
            last = index
            yield square_class(disc), disc, batch[index-1]


def match_pairs(new, previous):
    buckets = defaultdict(list)
    for key, disc, poly in new:
        buckets[key].append((disc, poly, True))
    for key, disc, poly in previous:
        if key in buckets:
            buckets[key].append((disc, poly, False))
    hits = [0,0]
    for group in buckets.values():
        for (d, f, fresh), (e, g, other) in combinations(group,2):
            if not (fresh or other):
                continue
            product = d*e
            if product < 0 or isqrt(product)**2 != product:
                continue
            f, g = coefficients(f), coefficients(g)
            assert f != g
            if not same_local_data(f,g,d,e,PRIMES):
                continue
            hits[int(fresh and other)] += 1
            assert signed_square_relation(f,g) or signed_square_relation(g,f), (f,g,d,e)
            print('signed_square', f, g, flush=True)
    return hits


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('sixteen', type=Path, help='cumulative degree-16 exact run')
    parser.add_argument('seventeen', type=Path, help='fresh degree-17 exact run')
    parser.add_argument('--gp', default=environ.get('LTS_PARI_GP','gp'))
    parser.add_argument('--candidates', type=Path, default=Path('odd-candidates.txt'))
    parser.add_argument('--cache', type=Path, default=Path('odd-shards'))
    args = parser.parse_args()

    previous = {}
    for key, disc, poly in previous_records({args.sixteen:495985, args.seventeen:67157}):
        assert poly not in previous, poly
        previous[poly] = key, disc
    assert len(previous) == 563142

    rows = args.candidates.read_bytes()
    candidates = rows.splitlines()
    digest = sha256(rows).hexdigest()
    assert len(candidates) == 66024 and digest == CANDIDATE_DIGEST
    print('Odd-source candidates', len(candidates), 'sha256', digest, flush=True)
    fresh = []
    last = ()
    for row in candidates:
        f = coefficients(row)
        assert len(f)==14 and f[0] == 1 and abs(f[-1]) == 1 and last < f == canon(f)
        assert evaluate(f, 1) % 2 and evaluate(f, -1) % 2
        last = f
        if row not in previous:
            fresh.append(row)
    new = list(irreducible_batches(fresh,args.gp,args.cache))
    assert len(fresh) == 42471 and len(new) == 36379
    print('Fresh candidates compared after old irreducible rows skipped', len(fresh), flush=True)
    print('Fresh irreducibles', len(new), flush=True)
    hits = match_pairs(new,((key,disc,poly) for poly,(key,disc) in previous.items()))
    assert hits == [12,0]
    print('Surviving old–new and new–new signed-square pairs', hits, flush=True)


if __name__ == '__main__':
    main()
