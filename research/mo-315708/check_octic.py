"""Check the polynomial, irreducibility and interval certificates for c(8)."""

from fractions import Fraction

# Coefficients in ascending order. The octic is monic and already signed.
F = [-1, 0, 1, 1, 0, 1, -1, -1, 1]
G = [Fraction(c, 2) for c in [-1, -1, -1, -1, 2, 0, -1]]


def normalize(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def multiply(left, right):
    coeffs = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coeffs[i + j] += a * b
    return normalize(coeffs)


def remainder(poly, divisor):
    assert divisor and divisor[-1] == 1
    out = poly.copy()
    while len(out) >= len(divisor):
        shift = len(out) - len(divisor)
        lead = out[-1]
        for i, coeff in enumerate(divisor):
            out[i + shift] -= lead * coeff
        normalize(out)
    return out


def compose_mod_f(outer, inner):
    result = []
    for coeff in reversed(outer):
        result = remainder(multiply(result, inner), F)
        if not result:
            result = [0]
        result[0] += coeff
    return normalize(result)


def reduced(poly):
    return normalize([c % 11 for c in poly])


def monic(poly):
    unit = pow(poly[-1], -1, 11)
    return reduced([unit * c for c in poly])


def gcd_mod_eleven(a, b):
    while b:
        a, b = b, reduced(remainder(a, monic(b)))
    return monic(a)


def eval_poly(poly, point):
    result = 0
    for c in reversed(poly):
        result = result * point + c
    return result


def check():
    assert compose_mod_f(F, G) == []
    assert compose_mod_f(G, G) == [0, 1]
    x = [0, 1]
    power = x
    f_mod = reduced(F)
    for k in range(1, 5):
        next_power = [1]
        for _ in range(11):
            next_power = reduced(remainder(multiply(next_power, power), f_mod))
        power = next_power
        difference = power.copy() + [0] * max(0, 2 - len(power))
        difference[1] -= 1
        assert gcd_mod_eleven(f_mod, reduced(difference)) == [1], k

    lo, hi = Fraction(37, 50), Fraction(3, 4)
    assert eval_poly(F, lo) < 0 < eval_poly(F, hi)
    b_lo = sum(min(c * lo**i, c * hi**i) for i, c in enumerate(G))
    b_hi = sum(max(c * lo**i, c * hi**i) for i, c in enumerate(G))
    assert Fraction(-6, 5) < b_lo <= b_hi < -1
    assert -b_lo * hi < 1
    print("All octic identities, irreducibility tests and rational bounds passed.")


if __name__ == "__main__":
    check()
