"""Exact arithmetic for ExactTwelve.md, using the Python standard library.

Run alongside the degree-nine, degree-ten, and degree-eleven certificates.
Except for the binary polynomials, coefficients are in descending degree order.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt

from check_exact_nine import (
    canon, compose_remainder, discriminant, evaluate, multiply, primes_below, remainder,
    root_count, symmetries,
)
from check_exact_ten import (
    divide_linear, reducible, same_local_data, signed_divisors, signed_polynomials,
    signed_square_relation,
)
from check_exact_eleven import check_cube_relation, square_class_filter


X = (1, 0)
WITNESS = (1, -3, 5, -6, 7, -7, 6, -5, 4, -2, 1)
WITNESS_IMAGE = (-1, 2, -2, 1, -2, 2, -1, 1, -1, 0)

CYCLOTOMIC = {
    (1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1): (2, 12, 21),
    (1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1): (2, 12, 26),
    (1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1): (4, 12, 28),
    (1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1): (4, 12, 36),
}

EXTRA_INVOLUTIONS = (
    ((1, -1, 0, -1, 1, -1, 1, 1, -1, 0, 1, -1, 1),
     (1, -1, -1, 0, 2, 0, -1, 1, -1, -1, 1, 0), 1),
    ((1, -1, 0, -1, 1, 1, -1, -1, 1, 0, 1, -1, 1),
     (-1, 3, -1, -2, -2, -2, 5, 1, -3, 1, -3, 2), 5),
)

SIX_AUTOMORPHISMS = (1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1)


def bit_remainder(n, d):
    while n.bit_length() >= d.bit_length():
        n ^= d << (n.bit_length() - d.bit_length())
    return n


def binary_irreducibles():
    accepted = []
    for d in range(1, 7):
        for q in range(2**d + 1, 2**(d + 1), 2):
            if all(bit_remainder(q, r) for r in accepted if r.bit_length() <= d // 2 + 1):
                accepted.append(q)
    return accepted


BINARY_IRREDUCIBLES = binary_irreducibles()


@cache
def binary_factor_degrees(poly):
    factor_degrees = 1
    for q in BINARY_IRREDUCIBLES:
        degree = q.bit_length() - 1
        while not bit_remainder(poly, q):
            factor_degrees |= factor_degrees << degree
            quotient = 0
            scratch = poly
            while scratch:
                shift = scratch.bit_length() - q.bit_length()
                quotient ^= 1 << shift
                scratch ^= q << shift
            poly = quotient
    return factor_degrees


def sextic_factor_exists(poly):
    u1, v1 = evaluate(poly, 1), evaluate(poly, -1)
    assert u1 and v1
    twos = signed_divisors(evaluate(poly, 2))
    minus_twos = defaultdict(list)
    for v in signed_divisors(evaluate(poly, -2)):
        minus_twos[v % 24].append(v)
    threes = defaultdict(list)
    for w in signed_divisors(evaluate(poly, 3)):
        threes[w % 120].append(w)
    for u, v in product(signed_divisors(u1), signed_divisors(v1)):
        if (u - v) % 2:
            continue
        E, O = (u + v) // 2, (u - v) // 2
        for c in (-1, 1):
            even_sum = 120 + 8 * E - 6 * c
            odd_difference = 4 * O
            for at_two in twos:
                for at_minus_two in minus_twos[(even_sum - at_two) % 24]:
                    difference = at_two - at_minus_two - odd_difference
                    if difference % 12:
                        continue
                    s = (at_two + at_minus_two - even_sum) // 24
                    if not -59 <= s <= 59:
                        continue
                    W = difference // 12
                    base = 720 + 72 * s + 24 * W + 9 * E + 3 * O - 8 * c
                    for at_three in threes[base % 120]:
                        t = (at_three - base) // 120
                        w = W - 5 * t
                        if not (-11 <= t <= 11 and -159 <= w <= 159):
                            continue
                        q = (1, t, s, w, E - 1 - s - c, O - t - w, c)
                        if not any(remainder(poly, q)):
                            return True
    return False


def irreducible(poly, degree):
    if evaluate(poly, 1) == 0 or evaluate(poly, -1) == 0:
        return False
    bits = 0
    for c in poly:
        bits = 2 * bits + (c % 2)
    allowed_degrees = binary_factor_degrees(bits)
    if allowed_degrees & ((1 << min(6, degree // 2 + 1)) - 2):
        if reducible(poly, min(degree, 10)):
            return False
    if degree == 12 and allowed_degrees & (1 << 6) and sextic_factor_exists(poly):
        return False
    return True


def candidates(degree):
    signed = signed_polynomials(12)
    if degree == 12:
        return (f for f in signed if f == canon(f))
    assert degree == 11
    result = {canon(f) for f in signed_polynomials(11)}
    for f in signed:
        for root in (-1, 1):
            q = divide_linear(f, root)
            if q is not None:
                result.add(canon(q))
    return sorted(result)


def trimmed(poly):
    i = next((i for i, c in enumerate(poly) if c), len(poly))
    return tuple(poly[i:])


def reduced(poly, p):
    return trimmed([c % p for c in poly])


def gcd_mod(a, b, p):
    while b:
        inverse = pow(b[0], -1, p)
        b = tuple(inverse * c % p for c in b)
        a, b = b, reduced(remainder(a, b), p)
    return a


def check_witness():
    f, g = WITNESS, WITNESS_IMAGE
    signed = (1, -1, 0, 1, 0, 1, -1, 0, 0, 1, 1, 0, 1)
    assert multiply(f, (1, 2, 1)) == list(signed)
    p = 5
    f_mod = reduced(f, p)
    power = X
    for _ in range(1, 6):
        next_power = (1,)
        for _ in range(p):
            next_power = reduced(remainder(multiply(next_power, power), f_mod), p)
        power = next_power
        difference = [0] * max(0, 2 - len(power)) + list(power)
        difference[-2] -= 1
        assert gcd_mod(f_mod, reduced(difference, p), p) == (1,)

    assert not any(compose_remainder(f, g, f))
    assert trimmed(compose_remainder(g, g, f)) == X
    p, a, b = 97, 54, 77
    derivative = tuple((len(f) - 1 - i) * c for i, c in enumerate(f[:-1]))
    assert evaluate(f, a) % p == 0 and evaluate(derivative, a) % p == 86
    assert evaluate(g, a) % p == b
    assert (pow(a, 48, p), pow(b, 48, p)) == (1, p - 1)
    print('Degree-ten witness passed.', flush=True)


def check_exceptions(exceptions, degree):
    if degree == 11:
        assert not exceptions
        return

    expected = {f: bounds[:2] for f, bounds in CYCLOTOMIC.items()}
    expected.update({f: (1, 2) for f, _, _ in EXTRA_INVOLUTIONS})
    expected[SIX_AUTOMORPHISMS] = (2, 6)
    assert exceptions == expected

    for f, (_, _, order) in CYCLOTOMIC.items():
        assert not any(remainder((1,) + (0,) * (order - 1) + (-1,), f))
    for f, g, denominator in EXTRA_INVOLUTIONS:
        check_cube_relation(f, f, g, denominator, False)
        assert g[0] and 1 < len(g) - 1 < 12

    f = SIX_AUTOMORPHISMS
    g = (1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0)
    check_cube_relation(f, f, g, 1, False)
    assert g[0] and 1 < len(g) - 1 < 12
    g2 = compose_remainder(g, g, f)
    assert trimmed(compose_remainder(g, g2, f)) == X
    inverse = tuple(-c for c in f[:-1])  # X^(-1) modulo f because f(0)=1.
    negative_inverse = tuple(-c for c in inverse)
    assert not any(compose_remainder(f, negative_inverse, f))
    assert trimmed(compose_remainder(negative_inverse, negative_inverse, f)) == X
    assert trimmed(negative_inverse) != X


def check_degree(degree, expected_candidates, expected_classes, expected_pairs):
    primes = primes_below(170)
    square_class_primes = primes_below(43)
    buckets = defaultdict(list)
    exceptional = {}
    count = 0
    for f in candidates(degree):
        count += 1
        if not irreducible(f, degree):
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
    assert count == expected_candidates
    assert sum(map(len, buckets.values())) == expected_classes
    check_exceptions(exceptional, degree)

    n_pairs = 0
    for records in buckets.values():
        for (f, D), (g, E) in combinations(records, 2):
            mag = D * E
            if mag < 0 or isqrt(mag)**2 != mag or not same_local_data(f,g,D,E,primes):
                continue
            n_pairs += 1
            assert signed_square_relation(f, g) or signed_square_relation(g, f), (f, g)
    assert n_pairs == expected_pairs
    print(f'Degree {degree}: {count} candidates, {expected_classes} irreducible classes, '
          f'{n_pairs} cross-class square relations.', flush=True)


def check():
    check_witness()
    check_degree(11, expected_candidates=48435, expected_classes=31853, expected_pairs=19)
    check_degree(12, expected_candidates=89181, expected_classes=62457, expected_pairs=4)


if __name__ == '__main__':
    check()
