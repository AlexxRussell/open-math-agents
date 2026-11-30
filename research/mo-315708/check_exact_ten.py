"""Exact arithmetic certificate for ExactTen.md.

Run with Python 3 and assertions enabled next to check_exact_nine.py.
Polynomial coefficients are in descending degree order.
"""

from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt

from check_exact_nine import (
    canon, compose_remainder, discriminant, evaluate, multiply, primes_below,
    remainder, root_count, symmetries,
)


def signed_divisors(value):
    n = abs(value)
    assert n
    return {sign * d for k in range(1, isqrt(n) + 1) if n % k == 0
            for d in (k, n // k) for sign in (-1, 1)}


def reducible(poly, degree):
    at_one = evaluate(poly, 1)
    at_minus_one = evaluate(poly, -1)
    if at_one == 0 or at_minus_one == 0:
        return True

    at_two = evaluate(poly, 2)
    assert at_two > 0
    twos = signed_divisors(at_two)
    for u, v in product(signed_divisors(at_one), signed_divisors(at_minus_one)):
        if (u - v) % 2:
            continue
        even, odd = (u + v) // 2, (u - v) // 2
        for c in (-1, 1):
            if even == 1 + c and 4 + 2 * odd + c in twos:
                if not any(remainder(poly, (1, odd, c))):
                    return True
            base = 4 * even + 2 * odd - 3 * c
            if base + 6 in twos:
                if not any(remainder(poly, (1, even - c, odd - 1, c))):
                    return True
            for value in twos:
                if (value - base) % 6:
                    continue
                offset = (value - base) // 6
                t = offset - 2
                if -7 <= t <= 7:
                    if not any(remainder(poly, (1, t, even - 1 - c, odd - t, c))):
                        return True
                if degree == 10:
                    for t in range(-9, 10):
                        s = offset - 5 - 2 * t
                        if -39 <= s <= 39:
                            if not any(remainder(poly, (1, t, s, even - t - c, odd - 1 - s, c))):
                                return True
    return False


def signed_polynomials(degree):
    for middle in product((-1, 0, 1), repeat=degree - 1):
        for constant in (-1, 1):
            yield (1, *middle, constant)


def divide_linear(f, root):
    coefficients = []
    value = 0
    for c in f:
        value = root * value + c
        coefficients.append(value)
    return tuple(coefficients[:-1]) if value == 0 else None


def possible_nonics(decics):
    result = {canon(f) for f in signed_polynomials(9)}
    for f in decics:
        for root in (-1, 1):
            factor = divide_linear(f, root)
            if factor is not None:
                result.add(canon(factor))
    return sorted(result)


def same_local_data(f, g, D, E, primes):
    return all(root_count(f, p) == root_count(g, p) for p in primes if D % p and E % p)


def possible_same_fields(groups, primes):
    for D, polynomials in groups.items():
        for f, g in combinations(polynomials, 2):
            if same_local_data(f, g, D, D, primes):
                yield f, g
    for D, E in combinations(groups, 2):
        combined = D * E
        if combined >= 0 and isqrt(combined) ** 2 == combined:
            for f, g in product(groups[D], groups[E]):
                if same_local_data(f, g, D, E, primes):
                    yield f, g


def signed_square_relation(f, g):
    inverse_x = tuple(-g[-1] * c for c in g[:-1])
    inverse_square = remainder(multiply(inverse_x, inverse_x), g)
    return any(not any(compose_remainder(f, tuple(sign * c for c in q), g))
               for q, sign in product(((1, 0, 0), inverse_square), (-1, 1)))


def check_exceptions(exceptional, degree):
    if degree == 9:
        assert not exceptional
        return

    cyclotomic = tuple((-1) ** i for i in range(11))
    f = (1, -1, 1, 0, 0, 1, 1, 0, 0, 0, 1)
    assert exceptional == {cyclotomic: (2, 10), f: (1, 2)}
    assert multiply(cyclotomic, (1, 1)) == [1] + [0] * 10 + [1]

    numerator = (1, 0, 1, -1, 1, 0, 1, 1, -1, -1)
    scaled_f = tuple(c * 2 ** i for i, c in enumerate(f))
    assert not any(compose_remainder(scaled_f, numerator, f))
    cube = multiply(multiply(numerator, numerator), numerator)
    cube[-4] -= 8
    assert not any(remainder(cube, f))
    assert any(remainder(numerator[:-2] + (numerator[-2] - 2, numerator[-1]), f))


def check_degree(polys, degree, expected_classes, expected_pairs):
    primes = primes_below(170)
    groups = defaultdict(list)
    exceptional = {}
    for f in polys:
        if reducible(f, degree):
            continue
        D = discriminant(f)
        assert D
        gcd_bound = degree
        stabilizer = 1 + sum(f == g for g in symmetries(f))
        for p in primes:
            if D % p:
                gcd_bound = gcd(gcd_bound, root_count(f, p))
                if gcd_bound == stabilizer:
                    break
        if gcd_bound != stabilizer:
            exceptional[f] = (stabilizer, gcd_bound)
        groups[D].append(f)

    assert sum(map(len, groups.values())) == expected_classes
    check_exceptions(exceptional, degree)
    pairs = list(possible_same_fields(groups, primes))
    assert len(pairs) == expected_pairs
    for f, g in pairs:
        assert signed_square_relation(f, g) or signed_square_relation(g, f), (f, g)
    print(f'Degree {degree}: {expected_classes} irreducible classes,')
    print(f'{expected_pairs} cross-class pairs with signed square relations.')


def check():
    decics = list(signed_polynomials(10))
    nonic_candidates = possible_nonics(decics)
    decic_candidates = [f for f in decics if f == canon(f)]
    assert (len(nonic_candidates), len(decic_candidates)) == (5374, 10044)
    check_degree(nonic_candidates, degree=9, expected_classes=3313, expected_pairs=13)
    check_degree(decic_candidates, degree=10, expected_classes=6736, expected_pairs=3)


if __name__ == '__main__':
    check()
