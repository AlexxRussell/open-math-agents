"""Exact arithmetic certificate for ExactEleven.md.

Run with Python 3 and assertions enabled next to the degree-nine and degree-ten
certificates. Polynomial coefficients are in descending degree order.
"""

from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt

from check_exact_nine import (
    canon, compose_remainder, discriminant, multiply, primes_below, remainder, root_count, symmetries,
)
from check_exact_ten import check_exceptions
from check_exact_ten import divide_linear, possible_nonics, reducible, same_local_data
from check_exact_ten import signed_polynomials, signed_square_relation


new_automorphism_polynomial = (1, -1, 0, -1, 2, -1, 2, -2, 1, -1, 1)

# f, g, numerator of the root of f in Q[X]/(g), denominator, inverse cube
cube_pairs = (
    ((1, -2, 1, -1, 2, -3, 3, -2, 2, -1, 1),
     (1, -1, -1, 1, 0, 0, -1, -1, 1, 1, 1),
     (1, 0, -2, 1, 1, -1, -1, -1, 0, 1), 1, True),
    ((1, -2, 2, -1, 1, -2, 2, -1, 0, 0, 1),
     (1, -1, -1, 1, 1, -1, -1, 1, 0, 0, 1),
     (-2, 1, 0, 3, -3, -2, 1, 1, 3, -1), 5, False),
    ((1, -2, 3, -4, 5, -5, 4, -3, 2, -1, 1),
     (1, -1, -1, 0, 1, 1, -1, -1, 0, 1, 1),
     (-1, 1, 0, 0, 0, 0), 1, True),
)


def divide_quadratic(f, middle, constant):
    q = [1]
    previous = 0
    for c in f[1:-2]:
        previous, coefficient = q[-1], c - middle * q[-1] - constant * previous
        q.append(coefficient)
    if f[-2] == middle * q[-1] + constant * q[-2] and f[-1] == constant * q[-1]:
        return tuple(q)
    return None


def candidates(degree):
    undecics = signed_polynomials(11)
    if degree == 11:
        return (f for f in undecics if f == canon(f))
    decics = list(signed_polynomials(10))
    if degree == 10:
        result = {canon(f) for f in decics}
        for f in undecics:
            for root in (-1, 1):
                q = divide_linear(f, root)
                if q is not None:
                    result.add(canon(q))
    else:
        result = set(possible_nonics(decics))
        for f in undecics:
            for a, b in product(range(-3, 4), (-1, 1)):
                q = divide_quadratic(f, a, b)
                if q is not None:
                    result.add(canon(q))
    return sorted(result)


def square_class_filter(D, primes):
    result = [D < 0]
    for p in primes:
        valuation = 0
        unit = D
        while unit % p == 0:
            unit //= p
            valuation += 1
        residue = unit % 8 if p == 2 else pow(unit % p, (p - 1) // 2, p)
        result.append((valuation % 2, residue))
    return tuple(result)


def check_cube_relation(f, g, numerator, denominator, inverse_cube):
    scaled_f = tuple(c * denominator ** i for i, c in enumerate(f))
    assert not any(compose_remainder(scaled_f, numerator, g))

    cube = remainder(multiply(multiply(numerator, numerator), numerator), g)
    denominator_cubed = denominator ** 3
    if inverse_cube:
        # (numerator/denominator)^3 * X^3 = ±1.
        cube = remainder(cube + [0, 0, 0], g)
        index = -1
    else:
        # (numerator/denominator)^3 = ±X^3.
        index = -4
    cube[index] += denominator_cubed
    if any(cube):
        cube[index] -= 2 * denominator_cubed
        assert not any(cube)


def check_automorphisms(exceptional, degree):
    if degree != 10:
        assert not exceptional
        return

    f = new_automorphism_polynomial
    assert exceptional.pop(f) == (1, 2)
    check_exceptions(exceptional, degree)
    numerator = (-1, 1, 0, 1, -1, 1, -2, 1, -1, 1)
    assert len(numerator) - 1 < degree and len(numerator) > 2
    check_cube_relation(f, f, numerator, 1, False)


def same_field_candidates(buckets, primes):
    for records in buckets.values():
        for (f, D), (g, E) in combinations(records, 2):
            disc_product = D * E
            if disc_product < 0 or isqrt(disc_product) ** 2 != disc_product:
                continue
            if not same_local_data(f, g, D, E, primes):
                continue
            yield f, g


def check_degree(degree, expected_candidates, expected_classes, expected_pairs):
    primes = primes_below(170)
    square_class_primes = primes_below(43)
    buckets = defaultdict(list)
    exceptional = {}
    polys = list(candidates(degree))
    assert len(polys) == expected_candidates
    # Factor tests for degrees ten and eleven both stop at five.
    factor_test_degree = min(degree, 10)
    for f in polys:
        if reducible(f, factor_test_degree):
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
        buckets[square_class_filter(D, square_class_primes)].append((f, D))
    assert sum(map(len, buckets.values())) == expected_classes
    check_automorphisms(exceptional, degree)

    pairs = list(same_field_candidates(buckets, primes))
    assert len(pairs) == expected_pairs
    unresolved = {frozenset((f, g)) for f, g in pairs
                  if not (signed_square_relation(f, g) or signed_square_relation(g, f))}
    if degree == 10:
        assert unresolved == {frozenset((row[0], row[1])) for row in cube_pairs}
        for row in cube_pairs:
            check_cube_relation(*row)
    else:
        assert not unresolved
    print(f'Degree {degree}: {len(polys)} candidates, {expected_classes} irreducible classes, '
          f'{len(pairs) - len(unresolved)} signed-square and {len(unresolved)} signed-cube pairs.',
          flush=True)


def check():
    check_degree(9, expected_candidates=7727, expected_classes=4512, expected_pairs=21)
    check_degree(10, expected_candidates=16316, expected_classes=10411, expected_pairs=14)
    check_degree(11, expected_candidates=29646, expected_classes=20396, expected_pairs=3)


if __name__ == '__main__':
    check()
