"""Exact arithmetic for FourteenWitness.md, using only the standard library.

Polynomial coefficients are in descending degree order.
"""

from itertools import product
from math import isqrt


F = (1, 0, 2, 1, 3, 4, 4, 6, 5, 6, 4, 3, 2, 1, 1)
G = (1, 0, 2, 0, 4, 2, 4, 4, 4, 4, 2, 1, 0, 1)
COFACTOR = (1, -1, -1, 1, 1, -1)
SIGNED = (1, -1, 1, 0, 1, 1, 0, 0, 1, 0, -1, 0, 0, 1, -1, -1, -1, 0, 0, -1)
DERIVATIVE = tuple((len(F) - 1 - i) * c for i, c in enumerate(F[:-1]))

# Prime tested, residue prime, residues of the two generators.
ODD_PRIME_WITNESSES = (
    (3, 31, 16, 22), (5, 31, 16, 22), (7, 29, 26, 27), (11, 67, 9, 42),
    (13, 443, 42, 173), (17, 137, 78, 92), (19, 191, 137, 165),
    (23, 461, 15, 275), (29, 1277, 518, 1128), (31, 311, 116, 149),
    (37, 149, 20, 114), (41, 739, 44, 356), (43, 173, 32, 151),
    (47, 659, 153, 270), (53, 107, 26, 35), (59, 709, 134, 305),
    (61, 1831, 926, 1718), (67, 4021, 1780, 3601), (71, 853, 30, 718),
    (73, 293, 107, 268), (79, 317, 78, 182), (83, 499, 30, 131),
    (89, 1069, 39, 355), (97, 389, 96, 259), (101, 1213, 180, 919),
    (103, 2267, 463, 932), (107, 857, 340, 758), (109, 1091, 433, 488),
)


def multiply(f, g):
    coefficients = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            coefficients[i + j] += a * b
    return tuple(coefficients)


def remainder(poly):
    coefficients = list(poly)
    steps = max(0, len(poly) - len(F) + 1)
    for i in range(steps):
        lead = coefficients[i]
        for j, c in enumerate(F[1:], 1):
            coefficients[i + j] -= lead * c
    return coefficients[steps:]


def compose_at_g(poly):
    value = [0]
    for c in poly:
        value = remainder(multiply(value, G))
        value[-1] += c
    return value


def binary_remainder(n, d):
    while n.bit_length() >= d.bit_length():
        n ^= d << (n.bit_length() - d.bit_length())
    return n


def binary_gcd(a, b):
    while b:
        a, b = b, binary_remainder(a, b)
    return a


def evaluate(poly, a, q):
    value = 0
    for c in poly:
        value = (value * a + c) % q
    return value


def is_prime(q):
    return q >= 2 and all(q % n for n in range(2, isqrt(q) + 1))


def check_residues(q, a, b):
    assert is_prime(q)
    assert 0 < a < q and 0 < b < q
    assert evaluate(F, a, q) == 0 and evaluate(DERIVATIVE, a, q)
    assert evaluate(G, a, q) == b


def signed_multiples(cofactor_degree):
    for target in product((-1, 0, 1), repeat=cofactor_degree):
        cofactor = [1]
        for i, c in enumerate(target, 1):
            cofactor.append(c - sum(f * g for f, g in zip(F[i:0:-1], cofactor)))
        source = multiply(F, cofactor)
        if all(-1 <= c <= 1 for c in source):
            yield tuple(cofactor), source


def check():
    f_binary = sum((c % 2) << i for i, c in enumerate(reversed(F)))
    x_binary = 2
    power = x_binary
    for _ in range(7):
        square = sum(1 << (2 * i) for i in range(power.bit_length()) if power >> i & 1)
        power = binary_remainder(square, f_binary)
        assert binary_gcd(f_binary, power ^ x_binary) == 1

    assert not any(compose_at_g(F))
    assert compose_at_g(G) == [0] * 12 + [1, 0]
    assert multiply(F, COFACTOR) == SIGNED
    assert all(not list(signed_multiples(d)) for d in range(5))
    assert list(signed_multiples(5)) == [(COFACTOR, SIGNED)]
    print('Irreducibility, involution, and unique shortest monic signed multiple verified.')

    check_residues(137, 78, 92)
    check_residues(137, 92, 78)
    assert (pow(78, 68, 137), pow(92, 68, 137)) == (1, 136)
    assert pow(136, 68, 137) == 1
    check_residues(71, 44, 67)
    print('Both quadratic-character rows and the torsion check verified.')

    assert tuple(row[0] for row in ODD_PRIME_WITNESSES) == tuple(
        p for p in range(3, 112, 2) if is_prime(p)
    )
    for p, q, a, b in ODD_PRIME_WITNESSES:
        check_residues(q, a, b)
        exponent, rest = divmod(q - 1, p)
        assert rest == 0
        assert pow(a * b, exponent, q) != 1
        assert pow(a * pow(b, -1, q), exponent, q) != 1
    print('Both odd-prime saturation directions verified for every odd prime below 112.')


if __name__ == '__main__':
    check()
