"""Exact arithmetic for ExactFourteen.md, using the Python standard library.

Run alongside the degree-nine through degree-thirteen certificates.
"""

from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt

from check_exact_nine import canon, evaluate, primes_below, remainder, root_count, symmetries
from check_exact_ten import divide_linear, same_local_data, signed_polynomials, signed_square_relation
from check_exact_eleven import check_cube_relation, square_class_filter
from check_exact_twelve import (
    BINARY_IRREDUCIBLES, binary_factor_degrees, bit_remainder, irreducible,
)
from check_exact_thirteen import discriminant


EXPECTED = {13: (434756, 299099, 30), 14: (798984, 578504, 8)}
EXCEPTION = (1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 1, 0, 1)
EXCEPTION_IMAGE_NUMERATOR = (-1, 1, 1, -1, -1, 2, 0, -1, 1, 1, -2, 0, -1, 1)
SMALL_PRIMES = primes_below(2700)


BINARY_SEPTICS = tuple(q for q in range(129, 256, 2)
                       if all(bit_remainder(q, r) for r in BINARY_IRREDUCIBLES
                              if r.bit_length() <= 4))


def signed_divisors(value):
    n = abs(value)
    # The evaluations at ±1, ±2, ±3 have absolute value at most (3^15 - 1)/2.
    assert 0 < n < 2700 ** 2
    divisors = [1]
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        if n % p:
            continue
        basis = tuple(divisors)
        power = 1
        while n % p == 0:
            n //= p
            power *= p
            divisors.extend(d * power for d in basis)
    if n > 1:
        divisors += [d * n for d in divisors]
    return divisors + [-d for d in divisors]


def divisor_buckets(value, modulus):
    buckets = defaultdict(list)
    for divisor in signed_divisors(value):
        buckets[divisor % modulus].append(divisor)
    return buckets


def septic_factor_exists(poly):
    at_one, at_minus_one = evaluate(poly, 1), evaluate(poly, -1)
    assert at_one and at_minus_one
    twos = signed_divisors(evaluate(poly, 2))
    reverse_twos = divisor_buckets(evaluate(poly, -2), 24)
    threes = signed_divisors(evaluate(poly, 3))
    reverse_threes = divisor_buckets(evaluate(poly, -3), 720)
    for u, v in product(signed_divisors(at_one), signed_divisors(at_minus_one)):
        if (u - v) % 2:
            continue
        E, O = (u + v) // 2, (u - v) // 2
        for c in (-1, 1):
            even_two = 8 * E - 6 * c
            odd_two = 252 + 4 * O
            for q2 in twos:
                for rev2 in reverse_twos[(even_two - q2) % 24]:
                    difference = q2 - rev2 - odd_two
                    if difference % 12:
                        continue
                    A = (q2 + rev2 - even_two) // 24
                    B = difference // 12
                    even_three = 144 * A + 18 * E - 16 * c
                    odd_three = 4368 + 48 * B + 6 * O
                    for q3 in threes:
                        for rev3 in reverse_threes[(even_three - q3) % 720]:
                            difference = q3 - rev3 - odd_three
                            if difference % 240:
                                continue
                            t = (q3 + rev3 - even_three) // 720
                            s = difference // 240
                            w, z = A - 5 * t, B - 5 * s
                            if not (-13 <= t <= 13 and -83 <= s <= 83 and
                                    -279 <= w <= 279 and -559 <= z <= 559):
                                continue
                            q = (1, t, s, w, z, E - t - w - c, O - 1 - s - z, c)
                            if not any(remainder(poly, q)):
                                return True
    return False


def irreducible_fourteen(poly):
    # The older exact test checks all possible factors through degree six.
    if not irreducible(poly, 12):
        return False
    bits = 0
    for c in poly:
        bits = 2 * bits + (c % 2)
    can_have_septic = binary_factor_degrees(bits) & (1 << 7)
    if not can_have_septic:
        can_have_septic = any(not bit_remainder(bits, q) for q in BINARY_SEPTICS)
    return not can_have_septic or not septic_factor_exists(poly)


def candidates(degree):
    signed = signed_polynomials(14)
    if degree == 14:
        return (f for f in signed if f == canon(f))

    assert degree == 13
    result = {canon(f) for f in signed_polynomials(13)}
    for f in signed:
        for r in (-1, 1):
            q = divide_linear(f, r)
            if q is not None:
                result.add(canon(q))
    return sorted(result)


def is_irreducible(f, degree):
    if degree == 13:
        return irreducible(f, 12)
    assert degree == 14
    return irreducible_fourteen(f)


def automorphism_exception(f, D, primes):
    stabilizer = 1 + sum(f == g for g in symmetries(f))
    bound = 14
    for p in primes:
        if D % p:
            bound = gcd(bound, root_count(f, p))
            if bound == stabilizer:
                return None
    return stabilizer, bound


def check_fields(degree, candidate_count, records):
    expected_count, expected_irreducibles, expected_pairs = EXPECTED[degree]
    assert candidate_count == expected_count
    primes = primes_below(170)
    square_primes = primes_below(47)
    buckets = defaultdict(list)
    exceptions = {}
    count = 0
    for f, D in records:
        assert D
        count += 1
        if degree == 14:
            extra = automorphism_exception(f, D, primes)
            if extra is not None:
                exceptions[f] = extra
        buckets[square_class_filter(D, square_primes)].append((f, D))

    assert count == expected_irreducibles
    if degree == 14:
        assert exceptions == {EXCEPTION: (1, 2)}
        check_cube_relation(EXCEPTION, EXCEPTION, EXCEPTION_IMAGE_NUMERATOR, 2, False)
        assert EXCEPTION_IMAGE_NUMERATOR[0] and 1 < len(EXCEPTION_IMAGE_NUMERATOR) - 1 < 14

    pairs = 0
    for records in buckets.values():
        for (f, D), (g, E) in combinations(records, 2):
            disc_product = D * E
            if disc_product < 0 or isqrt(disc_product) ** 2 != disc_product:
                continue
            if not same_local_data(f, g, D, E, primes):
                continue
            pairs += 1
            assert signed_square_relation(f, g) or signed_square_relation(g, f), (f, g)
    assert pairs == expected_pairs
    print(f'Degree {degree}: {candidate_count} candidates, {count} irreducible classes, '
          f'{pairs} cross-class signed-square relations.', flush=True)


def check(degree):
    polys = list(candidates(degree))
    records = ((f, discriminant(f)) for f in polys if is_irreducible(f, degree))
    check_fields(degree, len(polys), records)


if __name__ == '__main__':
    check(13)
    check(14)
