"""Independently check signed source membership and discriminants in saved rows."""

from itertools import islice
from pathlib import Path
import sys

from field_arithmetic import canon, discriminant, multiply


def find_signed_multiple(f, cofactor_degree):
    if cofactor_degree == 0:
        return tuple(f) if all(abs(c) <= 1 for c in f) else None

    def extend(factor):
        i = len(factor)
        if i == cofactor_degree:
            for constant in (-1, 1):
                source = multiply(f, factor + (constant,))
                if all(abs(c) <= 1 for c in source):
                    return tuple(source)
            return None
        known = sum(c * f[i - j] for j, c in enumerate(factor))
        for target in (-1, 0, 1):
            source = extend(factor + (target - known,))
            if source is not None:
                return source
        return None

    return extend((1,))


def sample(degree):
    samples = 0
    for partition in range(0, 193 if degree == 18 else 127, 7):
        path = Path(f'shards-{degree}/fields-{partition:03}.txt')
        with path.open('rb') as records:
            for line in islice(records, partition, partition + 2):
                _, saved, _, polynomial = line.split()
                f = tuple(map(int, polynomial[1:-1].split(b',')))
                assert len(f) == degree + 1 and f == canon(f)
                assert find_signed_multiple(f, 18 - degree) is not None
                assert all(find_signed_multiple(f, c) is None
                           for c in range(18 - degree))
                assert discriminant(f) == int(saved)
                samples += 1
    assert samples > 0
    print(f'{samples} degree-{degree} signed-source and discriminant checks passed.')


if __name__ == '__main__':
    for degree in map(int, sys.argv[1:]):
        sample(degree)
