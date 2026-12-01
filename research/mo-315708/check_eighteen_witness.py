"""Exact degree-eighteen witness arithmetic using Python's standard library."""

from itertools import product
from math import isqrt


# Coefficients in descending degree order.
F = (1, 1, 1, 3, 5, 4, 4, 6, 6, 4, 3, 3, 3, 2, 1)
G = (-1, 0, 0, -3, -2, 0, -2, -4, -1, 0, -1, -1, -1, 0)
COFACTOR = (1, -2, 2, -2, 1)
SIGNED = (1, -1, 1, 1, 0, -1, 1, -1, -1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 1)


def multiply(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, c in enumerate(f):
        for j, d in enumerate(g):
            out[i + j] += c * d
    return out


def evaluate(f, x, p):
    value = 0
    for c in f:
        value = (value * x + c) % p
    return value


def trim(f, p):
    coefficients = [c % p for c in f]
    start = next((i for i, c in enumerate(coefficients) if c), len(coefficients))
    return coefficients[start:]


def remainder(f, g, p=None):
    scale = pow(g[0], -1, p) if p is not None else 1
    if p is None:
        assert g[0] == 1
    result = list(f)
    steps = max(0, len(f) - len(g) + 1)
    for i in range(steps):
        factor = result[i] * scale
        if p is not None:
            factor %= p
        for j, c in enumerate(g):
            result[i + j] -= factor * c
    tail = result[steps:]
    return trim(tail, p) if p is not None else tail


def multiply_mod(f, g, p):
    return remainder(multiply(f, g), F, p)


def power_mod(f, n, p):
    power = [1]
    while n:
        if n % 2:
            power = multiply_mod(power, f, p)
        f = multiply_mod(f, f, p)
        n //= 2
    return power


def gcd_mod(f, g, p):
    while g:
        f, g = g, remainder(f, g, p)
    return f


def is_prime(p):
    return p > 1 and all(p % t for t in range(2, isqrt(p) + 1))


def compose_mod(f):
    value = [0]
    for c in f:
        value = remainder(multiply(value, G), F)
        value[-1] += c
    return value


def signed_multiples(degree):
    for start in product((-1, 0, 1), repeat=degree):
        cofactor = [1]
        for i, target in enumerate(start, 1):
            cofactor.append(target - sum(c * F[i-j] for j, c in enumerate(cofactor)))
        source = multiply(F, cofactor)
        if abs(cofactor[-1]) == 1 and all(abs(c) <= 1 for c in source):
            yield tuple(cofactor), tuple(source)


def check():
    p = 11
    assert is_prime(p)
    x = [1, 0]
    power = x
    for _ in range(7):
        power = power_mod(power, p, p)
        difference = [0] * max(0, 2 - len(power)) + power
        difference[-2] -= 1
        assert len(gcd_mod(F, trim(difference, p), p)) == 1
    assert tuple(multiply(F, COFACTOR)) == SIGNED
    assert not any(compose_mod(F))
    assert compose_mod(G) == [0] * 12 + [1, 0]
    assert all(not list(signed_multiples(d)) for d in range(4))
    assert list(signed_multiples(4)) == [(COFACTOR, SIGNED)]

    p, a, b = 37, 32, 12
    q, c = 43, 33
    assert all(is_prime(prime) for prime in (p, q))
    assert evaluate(F, a, p) == evaluate(F, b, p) == evaluate(F, c, q) == 0
    assert evaluate(G, a, p) == b and evaluate(G, b, p) == a
    assert pow(a, 18, p) == p - 1 and pow(b, 18, p) == 1
    assert pow(-1, 21, q) == q - 1
    print('Irreducibility, unique shortest signed source, involution, and independence verified.')


if __name__ == '__main__':
    check()
