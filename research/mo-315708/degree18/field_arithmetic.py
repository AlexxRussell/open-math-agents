"""Integer polynomial arithmetic for the degree-eighteen field comparison."""

from functools import cache
from itertools import product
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


@cache
def root_count(f, prime):
    return sum(evaluate(f, a) % prime == 0 for a in range(prime))


def same_local_data(f, g, D, E, primes):
    return all(root_count(f, p) == root_count(g, p) for p in primes if D % p and E % p)


def signed_square_relation(f, g):
    inverse_x = tuple(-g[-1] * c for c in g[:-1])
    inverse_square = remainder(multiply(inverse_x, inverse_x), g)
    return any(not any(compose_remainder(f, tuple(sign * c for c in q), g))
               for q, sign in product(((1, 0, 0), inverse_square), (-1, 1)))
