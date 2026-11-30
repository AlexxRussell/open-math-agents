"""Check the exact arithmetic in the quintic construction for MathOverflow 315708.

Represent a polynomial by its integer coefficients in ascending degree order.
Run with Python 3.
"""


def multiply(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            product[i + j] += c * d
    return product


def remainder(a, monic):
    assert monic[-1] == 1
    out = list(a)
    while len(out) >= len(monic):
        shift = len(out) - len(monic)
        lead = out[-1]
        for i, coeff in enumerate(monic):
            out[shift + i] -= lead * coeff
        out.pop()
    return out


def evaluate(poly, x):
    value = 0
    for coeff in reversed(poly):
        value = value * x + coeff
    return value


def check():
    f = [1, 1, -1, -1, 0, 1]
    g = [1, 0, -1, -1, 1]
    h = [-1, -2, -2, 1, 2, 1]
    composite = [0]
    for coeff in reversed(h):
        composite = remainder(multiply(composite, g), f)
        composite[0] += coeff
    assert all(c == 0 for c in composite)
    assert [evaluate(f, x) for x in (-1, 0)] == [-1, 1]
    assert multiply(h, [1, -1, 1]) == [-1, -1, -1, 1, -1, 0, 1, 1]

    for poly, rem in [(f, [0, 1]), (h, [1, 1])]:
        assert len(poly) == 6 and poly[-1] == 1
        assert all(evaluate(poly, x) % 2 == 1 for x in [0, 1])
        assert [c % 2 for c in remainder(poly, [1, 1, 1])] == rem

    squares = {r * r % 13 for r in range(1, 13)}
    assert {4, 12} <= squares and not {8, 11} & squares
    for a, b in [(4, 8), (8, 11)]:
        assert evaluate(f, a) % 13 == 0
        assert evaluate(g, a) % 13 == b
    print("All quintic arithmetic checks passed.")


if __name__ == "__main__":
    check()
