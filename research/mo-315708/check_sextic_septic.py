"""Check the exact arithmetic for the bounds in SexticSeptic.md with Python 3.

Polynomial coefficients are listed in ascending degree order.
"""
from itertools import product
from math import isqrt


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def remainder(poly, divisor):
    assert divisor[-1] == 1
    result = list(poly)
    while len(result) >= len(divisor):
        offset = len(result) - len(divisor)
        lead = result.pop()
        for i, c in enumerate(divisor[:-1]):
            result[offset + i] -= lead * c
    return result


def compose_remainder(outer, inner, divisor):
    result = [0]
    for c in reversed(outer):
        result = remainder(multiply(result, inner), divisor)
        result[0] += c
    return result


def evaluate(poly, point):
    result = 0
    for c in reversed(poly):
        result = result * point + c
    return result


def check_mod_two_irreducibility(poly):
    degree = len(poly) - 1
    assert poly[-1] == 1
    for k in range(1, degree // 2 + 1):
        for lower_coefficients in product((0, 1), repeat=k):
            divisor = (*lower_coefficients, 1)
            assert any(c % 2 for c in remainder(poly, divisor))


def quadratic_character(value, prime):
    power = pow(value % prime, (prime - 1) // 2, prime)
    assert power in (1, prime - 1)
    return 1 if power == 1 else -1


def check_reductions(field_poly, second_unit, prime, rows):
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    assert quadratic_character(-1, prime) == 1
    for a, b, signs in rows:
        assert evaluate(field_poly, a) % prime == 0
        assert evaluate(second_unit, a) % prime == b
        assert (quadratic_character(a, prime), quadratic_character(b, prime)) == signs


def check_sextic():
    f = [1, -2, 2, -2, 2, -1, 1]
    second_unit = [-1, 1, -1, 2, 0, 1]
    check_mod_two_irreducibility(f)
    assert not any(compose_remainder(f, second_unit, f))
    assert multiply(f, [1, 1]) == [1, -1, 0, 0, 0, 1, 0, 1]
    check_reductions(f, second_unit, 17, [(7, 8, (-1, 1)), (8, 7, (1, -1))])
    assert evaluate(f, 5) % 11 == 0
    assert quadratic_character(-1, 11) == -1


def check_septic():
    f = [-1, 2, 0, -2, 2, 0, -1, 1]
    second_unit = [1, 0, 0, 1]
    h = [-1, 1, -3, 3, -3, 3, -2, 1]
    check_mod_two_irreducibility(f)
    assert evaluate(f, 0) == -1 and evaluate(f, 1) == 1
    assert not any(compose_remainder(h, second_unit, f))
    assert multiply(f, [1, 1, 1]) == [-1, 1, 1, 0, 0, 0, 1, 0, 0, 1]
    assert multiply(h, [1, 1, -1, -1, 1, 1]) == [-1, 0, -1, 0, 1, 0, -1, -1, 0, 1, 0, -1, 1]
    check_reductions(f, second_unit, 29, [(6, 14, (1, -1)), (18, 4, (-1, 1))])


if __name__ == '__main__':
    check_sextic()
    check_septic()
    print('All sextic and septic arithmetic checks passed.')
