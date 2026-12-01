"""Check the positive counterexample to Sun's Conjecture 3.10(ii)."""

from itertools import permutations
from math import factorial


def verify():
    points = (2, 3, 4, 6)
    assert len(points) == len(set(points)) == 4 and min(points) > 0

    count = 0
    for cycle in permutations(points):
        edges = tuple(zip(cycle, cycle[1:] + cycle[:1]))
        differences = {a - b for a, b in edges}
        products = {a * b for a, b in edges}
        assert len(differences) < 4 or len(products) < 4, cycle
        count += 1
    assert count == factorial(4)
    print(f"All {count} cyclic orderings with a marked start fail for {points}.")


if __name__ == '__main__':
    verify()
