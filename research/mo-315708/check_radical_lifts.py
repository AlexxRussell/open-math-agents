"""Check the local witnesses in RadicalLifts.md using integer arithmetic."""

from math import isqrt


# Each row is (exponent prime p, residue characteristic q, simple root of F).
witnesses = (
    (3, 31, 4), (5, 31, 4), (7, 71, 44), (11, 23, 16), (13, 157, 79),
    (17, 307, 57), (19, 457, 20), (23, 599, 175), (29, 59, 16),
    (31, 683, 256), (37, 149, 88), (41, 821, 524), (43, 1033, 293),
    (47, 283, 128), (53, 107, 2), (59, 709, 122), (61, 1709, 805),
)

octic = (1, -1, -1, 1, 0, 1, 1, 0, -1)
derivative = tuple((8 - i) * c for i, c in enumerate(octic[:-1]))
twice_g = (-1, 0, 2, -1, -1, -1, -1)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def evaluate(coefficients, x, modulus):
    value = 0
    for coefficient in coefficients:
        value = (value * x + coefficient) % modulus
    return value


def conjugate_residue(q, root):
    assert is_prime(q) and q > 2
    assert evaluate(octic, root, q) == 0 and evaluate(derivative, root, q) != 0
    conjugate = evaluate(twice_g, root, q) * pow(2, -1, q) % q
    assert root % q and conjugate and evaluate(octic, conjugate, q) == 0
    return conjugate


if __name__ == '__main__':
    assert [p for p, _, _ in witnesses] == [p for p in range(3, 64) if is_prime(p)]
    for p, q, a in witnesses:
        assert (q - 1) % p == 0
        b = conjugate_residue(q, a)
        for unit in (a * b, a * pow(b, -1, q)):
            assert pow(unit, (q - 1) // p, q) != 1, (p, q, a, unit)

    b = conjugate_residue(31, 4)
    assert b == 10 and (-4 * b) % 31 == 22 and pow(22, 15, 31) == 30
    print('Verified 17 odd-prime witnesses and the nonsquare of -ab modulo 31.')
