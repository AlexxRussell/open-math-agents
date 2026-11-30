"""Check the degree-twelve field and its signed-root pair with integer arithmetic."""

from math import isqrt

# Coefficients are in ascending degree order. The transformation is G/11.
F = (1, 1, 0, -1, -1, 0, 0, 1, 0, -1, 0, 0, 1)
G = (-5, 2, -5, 1, 8, 2, 6, -9, 6, 1, 3, -2)
H = (1, 2, 4, 5, 6, 7, 5, 5, 3, 2, 2, 0, 1)
P = (-1, -1, -1, 0, 0, -1, 1, 0, -1, 0, 0, 1, 1, 0, 1, 1, -1, 1)


def trim(poly):
    values = list(poly)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def remainder(poly, monic):
    assert monic[-1] == 1
    values = list(poly)
    while len(values) >= len(monic):
        leading = values.pop()
        offset = len(values) + 1 - len(monic)
        for i, c in enumerate(monic[:-1]):
            values[offset+i] -= leading*c
    return tuple(values)


def multiply(left, right):
    values = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            values[i+j] += a*b
    return tuple(values)


def mod_reduce(poly, monic, prime):
    return trim(c % prime for c in remainder(poly, monic))


def gcd_mod(left, right, prime):
    while right:
        scale = pow(right[-1], -1, prime)
        monic = tuple(c*scale % prime for c in right)
        left, right = monic, mod_reduce(left, monic, prime)
    return left


def pow_mod(poly, exponent, monic, prime):
    result = (1,)
    while exponent:
        if exponent % 2:
            result = mod_reduce(multiply(result, poly), monic, prime)
        poly = mod_reduce(multiply(poly, poly), monic, prime)
        exponent //= 2
    return result


def evaluate(poly, a):
    result = 0
    for c in reversed(poly):
        result = a*result + c
    return result


def prime(p):
    return p >= 2 and all(p % d for d in range(2, 1 + isqrt(p)))


# Finite-field irreducibility criterion for degree 12 and prime divisors 2, 3.
assert prime(13)
x = (0, 1)
for polynomial in (F, H):
    assert polynomial[0] == polynomial[-1] == 1 and len(polynomial) == 13
    f13 = tuple(c % 13 for c in polynomial)
    v = x
    for k in range(1, 13):
        v = pow_mod(v, 13, f13, 13)
        if k in (4, 6):
            diff = list(v) + [0] * max(0, 2-len(v))
            diff[1] = (diff[1]-1) % 13
            assert gcd_mod(f13, trim(diff), 13) == (1,)
    assert v == x

# Horner evaluation of 11^12 H(G/11), modulo F.
v, scale = (H[-1],), 11
for c in reversed(H[:-1]):
    step = list(remainder(multiply(v, G), F))
    step[0] += scale*c
    v, scale = tuple(step), 11*scale
assert not any(v)

assert len(P) == 18 and P[-1] == 1
assert all(c in (-1, 0, 1) for poly in (F, P) for c in poly)
assert not any(remainder(P, H))

D = tuple(i*c for i, c in enumerate(F) if i)
for p, a, b, da in ((73, 5, 47, 20), (73, 53, 35, 10), (43, 5, 26, 1)):
    assert prime(p) and (11*a*b) % p != 0
    assert evaluate(F, a) % p == 0 and (evaluate(G, a) - 11*b) % p == 0
    assert evaluate(D, a) % p == da
assert 73 % 4 == 1 and 43 % 4 == 3
assert tuple(pow(z, 36, 73) for z in (5, 47, 53, 35)) == (72, 72, 72, 1)

print('Degree-twelve field, signed multiples, and independence reductions verified.')
