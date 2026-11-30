"""Exact arithmetic for ExactSix.md. Run with Python 3 and assertions enabled.

All coefficient tuples in this file are in descending degree order.
"""
from itertools import combinations, product
from math import comb, gcd, isqrt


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


def possible_small_factors():
    for degree in range(1, 4):
        bounds = [comb(degree, i) * 2 ** i for i in range(1, degree)]
        for middle in product(*(range(1 - b, b) for b in bounds)):
            for constant in (-1, 1):
                yield (1, *middle, constant)


def irreducible_sextic_classes():
    factors = tuple(possible_small_factors())
    classes = set()
    for middle in product((-1, 0, 1), repeat=5):
        for constant in (-1, 1):
            f = (1, *middle, constant)
            if f == canon(f) and all(any(remainder(f, g)) for g in factors):
                classes.add(f)
    return sorted(classes)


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


def cyclotomic(poly):
    # Divisibility by any X^n - 1 already excludes the class.
    return any(not any(remainder((1, *(0,) * (n - 1), -1), poly))
               for n in (7, 9, 14, 18))


def check_no_independent_sextics():
    classes = irreducible_sextic_classes()
    assert len(classes) == 84
    primes = primes_below(150)
    discr = {f: discriminant(f) for f in classes}
    assert all(discr.values())
    root_counts = {f: {p: sum(evaluate(f, a) % p == 0 for a in range(p))
                       for p in primes if discr[f] % p} for f in classes}
    for f, g in combinations(classes, 2):
        prod = discr[f] * discr[g]
        if prod < 0 or isqrt(prod) ** 2 != prod:
            continue
        candidates = root_counts[f].keys() & root_counts[g].keys()
        assert any(p < 100 and root_counts[f][p] != root_counts[g][p] for p in candidates)
    trivial, order_two, torsion = 0, 0, 0
    for f in classes:
        if cyclotomic(f):
            torsion += 1
            continue
        count_gcd = gcd(*root_counts[f].values())
        if count_gcd == 1:
            trivial += 1
        else:
            assert count_gcd == 2 and f in symmetries(f)
            order_two += 1
    assert (trivial, order_two, torsion) == (62, 20, 2)
    return len(classes), trivial, order_two, torsion


def check_quintic_pair():
    f = (1, -1, 1, -2, 1, -1)
    g = (1, 0, 0, -1, 0)
    h = (1, -2, 2, -3, 2, -1)
    for poly in (f, h):
        for divisor in ((1, 0), (1, 1), (1, 1, 1)):
            assert any(c % 2 for c in remainder(poly, divisor))
    assert multiply(f, (1, 1)) == [1, 0, 0, -1, -1, 0, -1]
    assert multiply(h, (1, 1)) == [1, -1, 0, -1, -1, 1, -1]
    assert discriminant(f) == discriminant(h) == 1777
    assert not any(compose_remainder(h, g, f))
    assert evaluate(f, 1) < 0 < evaluate(f, 2)
    assert pow(-1, 8, 17) == 1
    for a, b, char_powers in ((2, 14, (1, 16)), (11, 10, (16, 16))):
        assert evaluate(f, a) % 17 == 0
        assert evaluate(g, a) % 17 == b
        assert (pow(a, 8, 17), pow(b, 8, 17)) == char_powers


if __name__ == '__main__':
    check_quintic_pair()
    total, trivial, order_two, torsion = check_no_independent_sextics()
    print(f'All arithmetic passed. Sextic classes: {total}; noncyclotomic automorphism orders '
          f'one: {trivial}, two: {order_two}; cyclotomic: {torsion}.')
