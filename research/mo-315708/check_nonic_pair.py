"""Check the nonic signed-root pair using exact integer arithmetic."""

from itertools import product
from math import isqrt

# Coefficients are listed from constant through leading term.
F = (1, -1, -1, 3, -2, 1, -1, 2, -2, 1)
G = (-1, 1, 1, -1, 0, 0, 0, -1, 1)
H = (1, -2, 1, 2, -2, -1, 2, 1, -2, 1)
P = (-1, -1, 1, 0, -1, -1, 0, -1, 1, -1, 1, 1, -1, 0, 0, 1, -1, 1)
Q = (-1, 1, 0, -1, 0, 0, 1, -1, 0, -1, 0, 1, 1, 0, -1, 1)


def remainder(poly, monic):
    assert monic[-1] == 1
    values = list(poly)
    while len(values) >= len(monic):
        leading = values.pop()
        offset = len(values) + 1 - len(monic)
        for i, c in enumerate(monic[:-1]):
            values[offset + i] -= leading * c
    return values


def multiply(left, right):
    terms = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            terms[i+j] += a*b
    return terms


def composition_remainder(poly, argument, modulus):
    values = [0]
    for coefficient in reversed(poly):
        values = remainder(multiply(values, argument), modulus)
        values[0] += coefficient
    return values


def evaluate(poly, a):
    value = 0
    for coefficient in reversed(poly):
        value = a*value + coefficient
    return value


for f in (F, H):
    assert len(f) == 10 and f[-1] == f[0] == 1
    for degree in range(1, 5):
        for constant_and_middle in product(range(2), repeat=degree):
            divisor = (*constant_and_middle, 1)
            assert any(c % 2 for c in remainder(f, divisor)), (f, divisor)

assert not any(composition_remainder(H, G, F))
assert len(P) == 18 and len(Q) == 16 and P[-1] == Q[-1] == 1
assert all(c in (-1, 0, 1) for poly in (P, Q) for c in poly)
assert not any(remainder(P, F))
assert not any(remainder(Q, H))

for prime, a, b, chi_a, chi_b in ((17, 4, 11, 1, -1), (37, 5, 13, -1, -1)):
    assert prime % 4 == 1 and all(prime % d for d in range(2, 1 + isqrt(prime)))
    assert evaluate(F, a) % prime == 0 and evaluate(G, a) % prime == b
    assert pow(a, (prime-1)//2, prime) == chi_a % prime
    assert pow(b, (prime-1)//2, prime) == chi_b % prime

print('Nonic field, signed multiples, and independence reductions verified.')
