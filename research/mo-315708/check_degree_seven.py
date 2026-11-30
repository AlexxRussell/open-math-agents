"""Certify the finite discriminant calculation in ExactDegreeSeven.md.

Uses only Python 3's standard library. Polynomial tuples here list coefficients
in descending order, starting with the leading coefficient.
"""

from itertools import combinations, product
from math import comb, isqrt


def canonical(poly):
    """Take the least monic representative under x -> -x and x -> 1/x."""
    signed = tuple((-1) ** i * coeff for i, coeff in enumerate(poly))
    reverse = tuple(poly[-1] * coeff for coeff in reversed(poly))
    reverse_signed = tuple(signed[-1] * coeff for coeff in reversed(signed))
    return min(poly, signed, reverse, reverse_signed)


def possible_factors():
    for degree in range(1, 4):
        ranges = []
        for j in range(1, degree):
            bound = comb(degree, j) * 2**j
            ranges.append(range(-bound, bound + 1))
        for inner in product(*ranges):
            for constant in (-1, 1):
                yield (1, *inner, constant)


def divides(divisor, poly):
    rem = list(poly)
    for i in range(len(poly) - len(divisor) + 1):
        lead = rem[i]
        if lead:
            for offset, coeff in enumerate(divisor):
                rem[i + offset] -= lead * coeff
    return not any(rem)


def determinant(matrix):
    """Bareiss elimination, with pivoting and exact integer divisions."""
    a = [row.copy() for row in matrix]
    sign = 1
    previous = 1
    n = len(a)
    for i in range(n - 1):
        pivot_row = next((r for r in range(i, n) if a[r][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            a[i], a[pivot_row] = a[pivot_row], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                numerator = a[j][k] * pivot - a[j][i] * a[i][k]
                value, rem = divmod(numerator, previous)
                assert rem == 0
                a[j][k] = value
            a[j][i] = 0
        previous = pivot
    return sign * a[-1][-1]


def discriminant(poly):
    """The signed Sylvester resultant of a monic polynomial and its derivative."""
    d = len(poly) - 1
    derivative = [(d - i) * poly[i] for i in range(d)]
    rows = []
    for coeffs, count in [(list(poly), d - 1), (derivative, d)]:
        for i in range(count):
            rows.append([0] * i + coeffs + [0] * (count - 1 - i))
    return (-1) ** (d * (d - 1) // 2) * determinant(rows)


def square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def check():
    assert discriminant([1, 0, -5]) == 20
    assert discriminant([1, 0, -1, -1]) == -23
    factors = list(possible_factors())
    discs = []
    seen = set()
    total = 0
    for middle in product((-1, 0, 1), repeat=6):
        for constant in (-1, 1):
            total += 1
            rep = canonical((1, *middle, constant))
            if rep in seen:
                continue
            seen.add(rep)
            if any(divides(q, rep) for q in factors):
                continue
            disc = discriminant(rep)
            assert disc != 0 and not square(disc), (rep, disc)
            discs.append(disc)
    assert total == 1458
    assert len(discs) == 229
    for left, right in combinations(discs, 2):
        assert not square(left * right), (left, right)
    print(f"{total} degree-seven inputs, {len(seen)} symmetry orbits, "
          f"{len(discs)} irreducible orbits, "
          f"{comb(len(discs), 2)} distinct pairs of discriminant square classes verified.")


if __name__ == "__main__":
    check()
