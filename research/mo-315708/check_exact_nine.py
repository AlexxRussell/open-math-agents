"""Exact arithmetic certificate for the lower bound in ExactNine.md.

Run with Python 3 and assertions enabled. The standard library is sufficient.
Polynomial coefficients are in descending degree order.
"""

from functools import cache
from itertools import combinations, product
from math import gcd, isqrt


def evaluate(poly, point):
    value = 0
    for c in poly:
        value = point * value + c
    return value


def remainder(poly, monic):
    assert monic[0] == 1
    rest = list(poly)
    final = len(rest) - len(monic) + 1
    for i in range(final):
        lead = rest[i]
        for j, c in enumerate(monic[1:], 1):
            rest[i + j] -= lead * c
    return rest[max(0, final):]


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] += a * b
    return result


def compose_remainder(p, q, monic):
    result = [0]
    for c in p:
        result = remainder(multiply(result, q), monic)
        result[-1] += c
    return result


def symmetries(poly):
    neg = tuple(c * (-1) ** i for i, c in enumerate(poly))
    return (neg, tuple(poly[-1] * c for c in reversed(poly)),
            tuple(neg[-1] * c for c in reversed(neg)))


def canon(poly):
    return min(poly, *symmetries(poly))


def bareiss_det(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot_row = next((i for i in range(k, n) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
        previous = pivot
    return sign * a[-1][-1]


def discriminant(poly):
    n = len(poly) - 1
    derivative = [(n - i) * c for i, c in enumerate(poly[:-1])]
    matrix = [([0] * i + list(poly) + [0] * (n - 2 - i)) for i in range(n - 1)]
    matrix += [([0] * i + derivative + [0] * (n - 1 - i)) for i in range(n)]
    return (-1) ** (n * (n - 1) // 2) * bareiss_det(matrix)


def primes_below(bound):
    return tuple(p for p in range(2, bound)
                 if all(p % j for j in range(2, isqrt(p) + 1)))


def signed_divisors(value):
    assert value != 0
    n = abs(value)
    return tuple(d for d in range(-n, n + 1) if d and n % d == 0)


def has_proper_factor(poly):
    at_one = evaluate(poly, 1)
    at_minus_one = evaluate(poly, -1)
    if not at_one or not at_minus_one:
        return True

    at_two = evaluate(poly, 2)

    def divides(factor):
        value = evaluate(factor, 2)
        return value and at_two % value == 0 and not any(remainder(poly, factor))

    for u, v in product(signed_divisors(at_one), signed_divisors(at_minus_one)):
        if (u - v) % 2:
            continue
        even_terms = (u + v) // 2
        odd_terms = (u - v) // 2
        for constant in (-1, 1):
            if even_terms == 1 + constant and divides((1, odd_terms, constant)):
                return True
            if divides((1, even_terms - constant, odd_terms - 1, constant)):
                return True
            for first in range(-7, 8):
                if divides((1, first, even_terms - 1 - constant, odd_terms - first, constant)):
                    return True
    return False


def irreducible_classes():
    for middle in product((-1, 0, 1), repeat=8):
        for constant in (-1, 1):
            f = (1, *middle, constant)
            if f == canon(f) and not has_proper_factor(f):
                yield f


@cache
def root_count(f, prime):
    return sum(evaluate(f, a) % prime == 0 for a in range(prime))


def check():
    classes = list(irreducible_classes())
    assert len(classes) == 2165
    assert discriminant((1, 0, -1, -1)) == -23
    primes = primes_below(170)
    records = [(f, discriminant(f)) for f in classes]
    for f, D in records:
        assert D != 0
        size_bound = 9
        for p in primes:
            if D % p:
                size_bound = gcd(size_bound, root_count(f, p))
                if size_bound == 1:
                    break
        assert size_bound == 1, f

    remaining = []
    for (f, D), (g, E) in combinations(records, 2):
        disc_product = D * E
        if disc_product < 0 or isqrt(disc_product) ** 2 != disc_product:
            continue
        if any(D % p and E % p and root_count(f, p) != root_count(g, p) for p in primes):
            continue
        signs = [sign for sign in (1, -1) if not any(compose_remainder(f, (sign, 0, 0), g))]
        assert len(signs) == 1, (f, g)
        remaining.append((f, g, signs[0]))
    assert remaining == [
        ((1, -1, -1, 1, 0, -1, 1, 1, -1, 1), (1, -1, 1, -1, 0, 1, -1, 1, -1, 1), -1),
        ((1, -1, 0, -1, -1, 1, -1, -1, -1, -1), (1, -1, 0, 1, -1, 1, -1, 1, -1, 1), 1),
        ((1, -1, 0, 0, 0, 1, -1, -1, -1, -1), (1, -1, 0, 0, 0, 1, -1, 1, -1, 1), 1),
    ]
    print(f'{len(records)} nonic classes, all with trivial automorphism group.')
    print(f'{len(remaining)} remaining cross-class pairs, each related by a signed square.')


if __name__ == '__main__':
    check()
