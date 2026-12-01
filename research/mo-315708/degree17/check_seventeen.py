"""Checkpointed exact arithmetic for new candidates at signed source degree 17."""

from contextlib import ExitStack
from itertools import combinations, groupby, islice
from math import isqrt
from os import environ
from pathlib import Path
from subprocess import PIPE, Popen
import sys

PREVIOUS = Path(environ.get('LTS_PREVIOUS_SIXTEEN', '../degree16')).resolve()
sys.path.insert(0, str(PREVIOUS))

from check_exact_ten import same_local_data, signed_square_relation
from check_fifteen import BATCH, PRIMES, checkpoint_results, coefficients
from check_sixteen import PARTITIONS, square_class_filter


def fresh_candidates(degree, resources):
    """Check old source inclusion and build a restartable fresh-candidate stream."""
    old_process = None
    if degree != 17:
        old_process = resources.enter_context(
            Popen([str(PREVIOUS / 'generate'), str(degree)], stdout=PIPE))
    old = old_process.stdout if old_process else iter(())
    new_process = resources.enter_context(Popen(['./generate', str(degree)], stdout=PIPE))
    earlier = next(old, None)
    count = 0
    for row in new_process.stdout:
        if row == earlier:
            earlier = next(old, None)
        else:
            if earlier is not None:
                assert coefficients(row) < coefficients(earlier), (row, earlier)
            yield row
        count += 1
    assert earlier is None
    assert new_process.wait() == 0
    if old_process:
        assert old_process.wait() == 0
    print(degree, 'total candidates', count, flush=True)


def classify(degree, folder):
    candidates = irreducibles = 0
    with ExitStack() as resources:
        partitions = [
            resources.enter_context((folder / f'fields-{k:03}.txt').open('wb'))
            for k in range(PARTITIONS)
        ]
        source = iter(fresh_candidates(degree, resources))
        for batch in range(2000):
            lines = list(islice(source, BATCH))
            if not lines:
                break
            candidates += len(lines)
            last = 0
            for line in checkpoint_results(folder, batch, lines):
                i, D = map(int, line.split())
                assert D and last < i <= len(lines)
                last = i
                key = square_class_filter(D)
                prefix = f'{key} {D} 1 '.encode()
                partitions[key % PARTITIONS].write(prefix + lines[i - 1])
                irreducibles += 1
            if (batch + 1) % 10 == 0:
                print(degree, 'through', batch + 1, 'fresh shards', candidates,
                      'fresh candidates', flush=True)
        assert next(source, None) is None
    print(degree, 'fresh candidates', candidates, 'fresh irreducibles', irreducibles, flush=True)


def compare_fields(degree, folder):
    pairs = squares = 0
    for k in range(PARTITIONS):
        def records(path, new):
            with path.open('rb') as source:
                for line in source:
                    key, D, _, polynomial = line.split()
                    yield int(key), int(D), new, polynomial

        name = f'fields-{k:03}.txt'
        current = list(records(folder / name, True))
        if not current:
            continue
        if degree != 17:
            keys = {record[0] for record in current}
            old = PREVIOUS / f'shards-{degree}' / name
            current.extend(rec for rec in records(old, False) if rec[0] in keys)
        current.sort()
        for _, group in groupby(current, key=lambda row: row[0]):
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
    assert 13 <= degree <= 17
    folder = Path(f'shards-{degree}')
    folder.mkdir(exist_ok=True)
    classify(degree, folder)
    compare_fields(degree, folder)
