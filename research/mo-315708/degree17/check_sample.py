"""Independently check signed source membership and discriminants in saved rows."""

from argparse import ArgumentParser
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_exact_nine import canon, discriminant, multiply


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


def sample(degree, legacy_even):
    samples = 0
    folder = Path('shards-13-complete' if degree == 13 and not legacy_even else f'shards-{degree}')
    for partition in range(0, 127, 7):
        path = folder / f'fields-{partition:03}.txt'
        with path.open('rb') as records:
            for line in islice(records, partition, partition + 2):
                _, saved, _, polynomial = line.split()
                f = tuple(map(int, polynomial[1:-1].split(b',')))
                assert len(f) == degree + 1 and f == canon(f)
                assert find_signed_multiple(f, 17 - degree) is not None
                assert all(find_signed_multiple(f, c) is None
                           for c in range(17 - degree))
                assert discriminant(f) == int(saved)
                samples += 1
    assert samples > 0
    print(f'{samples} degree-{degree} signed-source and discriminant checks passed.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('degrees', type=int, choices=range(13, 18), nargs='+')
    parser.add_argument('--legacy-even', action='store_true')
    args = parser.parse_args()
    if args.legacy_even and args.degrees != [13]:
        parser.error('--legacy-even is only used for degree 13')
    for degree in args.degrees:
        sample(degree, args.legacy_even)
