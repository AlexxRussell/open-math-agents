"""Exact arithmetic for ExactThirteen.md, using the Python standard library.

Run alongside the degree-nine through degree-twelve certificates.
Coefficients are in descending degree order.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from check_exact_nine import canon, compose_remainder, evaluate, multiply, primes_below, remainder
from check_exact_ten import same_local_data, signed_polynomials, signed_square_relation
from check_exact_eleven import square_class_filter
from check_exact_twelve import X, gcd_mod, irreducible, reduced, trimmed


WITNESS = (1, -2, 3, -3, 2, -2, 2, -3, 2, -1, 1, 0, 1)
WITNESS_IMAGE = (1, -2, 2, -1, 0, 0, 1, -2, 1, 0, 0, 0)
SIGNED_WITNESS = (1, -1, 1, 0, -1, 0, 0, -1, -1, 1, 0, 1, 1, 1)


def pseudo_remainder(f, g):
    rest = list(f)
    lead_g = g[0]
    steps = len(f) - len(g) + 1
    for i in range(steps):
        lead = rest[i]
        for j in range(i + 1, len(rest)):
            rest[j] *= lead_g
        for j in range(1, len(g)):
            rest[i + j] -= lead * g[j]
    return trimmed(rest[steps:])


def resultant(f, g):
    scale = Fraction(1)
    while len(g) > 1:
        rest = pseudo_remainder(f, g)
        if not rest:
            return 0
        m, n, k = len(f) - 1, len(g) - 1, len(rest) - 1
        content = gcd(*rest)
        factor = Fraction(g[0]) ** (m - k - n * (m - n + 1)) * content ** n
        scale *= -factor if m * n % 2 else factor
        f, g = g, tuple(c // content for c in rest)
    value = scale * g[0] ** (len(f) - 1)
    assert value.denominator == 1
    return value.numerator


def derivative(f):
    n = len(f) - 1
    return tuple((n - i) * c for i, c in enumerate(f[:-1]))


def discriminant(f):
    assert f[0] == 1
    n = len(f) - 1
    return (-1) ** (n * (n - 1) // 2) * resultant(f, derivative(f))


def check_witness():
    f, g = WITNESS, WITNESS_IMAGE
    assert multiply(f, (1, 1)) == list(SIGNED_WITNESS)
    p = 3
    f_mod = reduced(f, p)
    power = X
    for _ in range(6):
        next_power = (1,)
        for _ in range(p):
            next_power = reduced(remainder(multiply(next_power, power), f_mod), p)
        power = next_power
        difference = [0] * max(0, 2 - len(power)) + list(power)
        difference[-2] -= 1
        assert gcd_mod(f_mod, reduced(difference, p), p) == (1,)

    assert not any(compose_remainder(f, g, f))
    assert trimmed(compose_remainder(g, g, f)) == X
    p, a, b = 17, 2, 11
    assert evaluate(f, a) % p == 0 and evaluate(derivative(f), a) % p == 16
    assert evaluate(g, a) % p == b
    assert (pow(a, 8, p), pow(b, 8, p)) == (1, p - 1)
    print('Degree-twelve witness passed.', flush=True)


def check_degree_thirteen():
    primes = primes_below(170)
    square_primes = primes_below(43)
    buckets = defaultdict(list)
    count = 0
    for f in signed_polynomials(13):
        if f != canon(f):
            continue
        count += 1
        # Degrees twelve and thirteen both require factor tests through degree six.
        if not irreducible(f, 12):
            continue
        D = discriminant(f)
        assert D
        buckets[square_class_filter(D, square_primes)].append((f, D))
    irreducibles = sum(map(len, buckets.values()))
    assert (count, irreducibles) == (266085, 189719)

    pairs = 0
    for records in buckets.values():
        for (f, D), (g, E) in combinations(records, 2):
            mag = D * E
            if mag < 0 or isqrt(mag) ** 2 != mag:
                continue
            if not same_local_data(f, g, D, E, primes):
                continue
            pairs += 1
            assert signed_square_relation(f, g) or signed_square_relation(g, f), (f, g)
    assert pairs == 6
    print(f'Degree thirteen: {count} candidates, {irreducibles} irreducibles, '
          f'{pairs} cross-class square relations.', flush=True)


if __name__ == '__main__':
    check_witness()
    check_degree_thirteen()
