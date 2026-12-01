"""Verify the seven-point counterexample to the OEIS A228728 conjecture."""

from itertools import permutations
from math import factorial


POINTS = (0, 1, 2, 3, 4, 5, 8)
RAINBOW_CYCLE = (0, 3, 4, 2, 8, 1, 5)


def distances(cycle):
    return tuple(abs(x - y) for x, y in zip(cycle, cycle[1:] + cycle[:1]))


def verify():
    assert tuple(sorted(RAINBOW_CYCLE)) == POINTS
    lengths = distances(RAINBOW_CYCLE)
    assert lengths == (3, 1, 2, 6, 7, 4, 5)
    assert len(set(lengths)) == len(POINTS)

    count = 0
    for interior in permutations(POINTS[1:-1]):
        fixed_cycle = (POINTS[0], *interior, POINTS[-1])
        assert len(set(distances(fixed_cycle))) < len(POINTS), fixed_cycle
        count += 1
    assert count == factorial(len(POINTS) - 2) == 120
    print(f"Rainbow distances {lengths}. Excluded all {count} endpoint-fixed cycles.")


if __name__ == "__main__":
    verify()
