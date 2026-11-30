"""Exact arithmetic for SmallDegrees.md, using the Python standard library."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def canonical(poly):
    negate = tuple(c * (-1)**i for i, c in enumerate(poly))
    inverse = tuple(poly[-1] * c for c in reversed(poly))
    return min(poly, negate, inverse, tuple(c * (-1)**i for i, c in enumerate(inverse)))


def divmod_monic(poly, divisor):
    remaining = list(poly)
    count = max(0, len(remaining) - len(divisor) + 1)
    for i in range(count):
        leading = remaining[i]
        for j, c in enumerate(divisor[1:], 1):
            remaining[i + j] -= leading * c
    return tuple(remaining[:count]), remaining[count:]


def derivative(poly):
    return [(len(poly) - 1 - i) * c for i, c in enumerate(poly[:-1])]


def discriminant(poly):
    n = len(poly) - 1
    matrix = [
        [0] * i + list(coeffs) + [0] * (count - 1 - i)
        for coeffs, count in ((poly, n - 1), (derivative(poly), n))
        for i in range(count)
    ]
    result = Fraction((-1)**(n * (n - 1) // 2))
    for i, _ in enumerate(matrix):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            result = -result
        result *= matrix[i][i]
        for j in range(i + 1, len(matrix)):
            scale = Fraction(matrix[j][i], matrix[i][i])
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= scale * matrix[i][k]
    assert result.denominator == 1
    return result.numerator


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def sturm_remainder(poly, divisor):
    remaining = list(map(Fraction, poly))
    while len(remaining) >= len(divisor):
        leading = remaining[0] / divisor[0]
        for i, c in enumerate(divisor):
            remaining[i] -= leading * c
        index = next((i for i, c in enumerate(remaining) if c), len(remaining))
        remaining = remaining[index:]
    return remaining


def real_roots(poly):
    sequence = [list(poly), derivative(poly)]
    while remainder := sturm_remainder(sequence[-2], sequence[-1]):
        sequence.append([-c for c in remainder])

    def variations(at_negative_infinity):
        signs = [
            (p[0] > 0) ^ (at_negative_infinity and len(p) % 2 == 0)
            for p in sequence
        ]
        return sum(left != right for left, right in zip(signs, signs[1:]))

    return variations(True) - variations(False)


def evaluate(poly, point):
    value = 0
    for c in poly:
        value = value * point + c
    return value


def modular_roots(poly, prime):
    return [a for a in range(prime) if evaluate(poly, a) % prime == 0]


def has_quadratic_factor(poly, prime):
    return any(
        all(c % prime == 0 for c in divmod_monic(poly, (1, a, b))[1])
        for a, b in product(range(prime), repeat=2)
    )


def multiply(poly, other):
    terms = [0] * (len(poly) + len(other) - 1)
    for i, a in enumerate(poly):
        for j, b in enumerate(other):
            terms[i + j] += a * b
    return terms


def compose_mod(poly, inner, divisor):
    value = [0]
    for c in poly:
        value = divmod_monic(multiply(value, inner), divisor)[1]
        value[-1] += c
    return value


# Every nonzero signed root has modulus < 2. A monic quadratic factor has
# constant ±1 and its other coefficient is the negative sum of two roots.
small_factors = [(1, -1), (1, 1)]
small_factors += [(1, a, b) for a in range(-3, 4) for b in (-1, 1)]
factors = {degree: set() for degree in range(3, 6)}
for tail in product((-1, 0, 1), repeat=5):
    poly = (1, *tail)
    while poly[-1] == 0:
        poly = poly[:-1]
    for divisor in small_factors:
        while len(poly) >= len(divisor):
            quotient, remainder = divmod_monic(poly, divisor)
            if any(remainder):
                break
            poly = quotient
    if len(poly) >= 4:
        # Any proper factor of degree ≤5 has a factor of degree at most two.
        factors[len(poly) - 1].add(canonical(poly))

assert tuple(map(len, factors.values())) == (4, 16, 26)
assert all(discriminant(f) < 0 for f in factors[3])

primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 71, 73, 79, 83, 89, 97)
quartic_real_counts = {f: real_roots(f) for f in factors[4]}
assert set(quartic_real_counts.values()) == {0, 2}
exceptions = {(1, -1, -1, -1, 1), (1, -2, 1, -2, 1), (1, 0, -1, 0, -1)}
assert exceptions <= {f for f, count in quartic_real_counts.items() if count == 2}
assert all(f == tuple(reversed(f)) or f[1] == f[3] == 0 for f in exceptions)
for f, real_count in quartic_real_counts.items():
    if real_count and f not in exceptions:
        disc = discriminant(f)
        assert disc < 0
        assert any(disc % p and len(modular_roots(f, p)) == 1 for p in primes), f
for f, g in combinations(factors[4], 2):
    if quartic_real_counts[f] or quartic_real_counts[g]:
        assert not is_square(discriminant(f) * discriminant(g)), (f, g)

for f in factors[5]:
    disc = discriminant(f)
    assert not is_square(disc)
    has_three = has_four = False
    for p in primes:
        if disc % p == 0:
            continue
        roots = modular_roots(f, p)
        if len(roots) == 2 or (not roots and has_quadratic_factor(f, p)):
            has_three = True
        if len(roots) == 1:
            quotient, _ = divmod_monic(f, (1, -roots[0]))
            if not has_quadratic_factor(quotient, p):
                has_four = True
        if has_three and has_four:
            break
    assert has_three and has_four, f

p = (1, -1, -1, 0, 1, 1)
q = (1, -1, 0, 1, -1, 1)
b = (1, -1, 0, 0)
collisions = {frozenset((f, g)) for f, g in combinations(factors[5], 2)
              if is_square(discriminant(f) * discriminant(g))}
assert collisions == {frozenset((p, q))}
assert not any(compose_mod(q, b, p))
product_relation = multiply((1, 0), multiply(b, b))
product_relation[-1] += 1
assert not any(divmod_monic(product_relation, p)[1])
print('Verified: 4 cubic, 16 quartic and 26 quintic factor orbits and all certificates.')
