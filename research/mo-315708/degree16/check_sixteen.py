"""Checkpointed exact search through the degree-sixteen source polynomials."""

from contextlib import ExitStack
from hashlib import sha256
from itertools import combinations, groupby, islice
from math import isqrt
from os import environ
from pathlib import Path
from subprocess import PIPE, Popen
import sys

from check_exact_nine import primes_below
from check_exact_ten import same_local_data, signed_square_relation
from check_fifteen import BATCH, PRIMES, auto_bound, checkpoint_results, coefficients


PREVIOUS = Path(environ.get('LTS_PREVIOUS_FIFTEEN', '..'))
SQUARE_PRIMES = primes_below(71)
PARTITIONS = 127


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


def previous_records(degree):
    """Yield the earlier signed candidate representatives in lexicographic order."""
    if degree == 16:
        return
    with Popen([str(PREVIOUS / 'generate'), str(degree)], stdout=PIPE) as source:
        for batch in range(1000):
            lines = list(islice(source.stdout, BATCH))
            if not lines:
                break
            path = PREVIOUS / f'shards-{degree}' / f'checkpoint-{batch:04}.txt'
            data = path.read_bytes().splitlines()
            assert data[0] == sha256(b''.join(lines)).hexdigest().encode()
            accepted = dict(tuple(map(int, row.split())) for row in data[1:])
            for i, row in enumerate(lines, 1):
                yield coefficients(row), accepted.get(i)
        assert source.wait() == 0


def fresh_results(folder, batch, rows, previous):
    old = []
    new = []
    for row in rows:
        if previous.head:
            f, D = previous.head
            g = coefficients(row)
            assert g <= f, (f, g)
            if g == f:
                if D:
                    old.append((row, D, False))
                previous.advance()
                continue
        new.append(row)
    if new:
        for line in checkpoint_results(folder, batch, new):
            i, D = map(int, line.split())
            assert D and 1 <= i <= len(new)
            old.append((new[i - 1], D, True))
    return old, len(new)


class Previous:
    def __init__(self, degree):
        self.rows = iter(previous_records(degree))
        self.advance()

    def advance(self):
        self.head = next(self.rows, None)


def classify(degree, folder):
    previous = Previous(degree)
    candidates = new_candidates = irreducibles = new_irreducibles = 0
    exceptions = {}
    with ExitStack() as resources:
        partitions = [
            resources.enter_context((folder / f'fields-{k:03}.txt').open('wb')) for k in range(PARTITIONS)
        ]
        source = resources.enter_context(Popen(['./generate', str(degree)], stdout=PIPE))
        for batch in range(1000):
            lines = list(islice(source.stdout, BATCH))
            if not lines:
                break
            candidates += len(lines)
            records, new_count = fresh_results(folder, batch, lines, previous)
            new_candidates += new_count
            for line, D, new in records:
                irreducibles += 1
                new_irreducibles += int(new)
                if new and degree in (14, 15):
                    f = coefficients(line)
                    side = auto_bound(f, D)
                    if side:
                        print('exception', (f, D, *side), flush=True)
                        exceptions[f] = (D, *side)
                key = square_class_filter(D)
                prefix = f'{key} {D} {int(new)} '.encode()
                partitions[key % PARTITIONS].write(prefix + line)
            if (batch + 1) % 10 == 0:
                print(degree, 'through', batch + 1, 'shards', candidates, 'candidates', flush=True)
        assert previous.head is None
        assert source.wait() == 0
    print(degree, 'candidates', candidates, 'irreducibles', irreducibles, flush=True)
    print(degree, 'fresh candidates', new_candidates, 'fresh irreducibles', new_irreducibles, flush=True)
    print(degree, 'exceptions', exceptions, flush=True)


def compare_fields(degree, folder):
    pairs = squares = 0
    for k in range(PARTITIONS):
        records = []
        with (folder / f'fields-{k:03}.txt').open('rb') as source:
            for line in source:
                key, D, new, polynomial = line.split()
                records.append((int(key), int(D), new == b'1', polynomial))
        records.sort()
        for _, group in groupby(records, key=lambda row: row[0]):
            for (_, D, fresh, left), (_, E, fresh2, right) in combinations(group, 2):
                if not fresh and not fresh2:
                    continue
                product = D * E
                if product < 0 or isqrt(product) ** 2 != product:
                    continue
                f, g = coefficients(left), coefficients(right)
                if not same_local_data(f, g, D, E, PRIMES):
                    continue
                pairs += 1
                if signed_square_relation(f, g) or signed_square_relation(g, f):
                    squares += 1
                else:
                    print('pair', (f, g, D, E), flush=True)
        if (k + 1) % 25 == 0:
            print(degree, 'compared', k + 1, 'field partitions', flush=True)
    print(degree, 'new pairs', pairs, 'squares', squares, flush=True)


if __name__ == '__main__':
    degree = int(sys.argv[1])
    assert degree in range(13, 17)
    folder = Path(f'shards-{degree}')
    folder.mkdir(exist_ok=True)
    classify(degree, folder)
    compare_fields(degree, folder)
