"""Check the identities in SharpBound.md on exact rational examples."""

from fractions import Fraction
from math import comb, prod
from random import Random


def multiply(a, b):
    columns = tuple(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def diagonal(entries):
    return [[value if i == j else 0 for j in range(len(entries))]
            for i, value in enumerate(entries)]


def inverse(matrix):
    n = len(matrix)
    rows = [list(map(Fraction, row)) + eye for row, eye in zip(matrix, diagonal([1] * n))]
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [v / scale for v in rows[i]]
        for j in range(n):
            if i != j:
                scale = rows[j][i]
                rows[j] = [u - scale * v for u, v in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def residues(rates):
    return [2 * a * prod((a + b) / (b - a) for j, b in enumerate(rates) if i != j)
            for i, a in enumerate(rates)]


def verify(rates):
    a = list(map(Fraction, sorted(rates)))
    b = residues(a)
    n = len(a)
    assert [v > 0 for v in b] == [i % 2 == 0 for i in range(n)]

    # Partial fractions and the DC and feedthrough constants.
    direct = (-1) ** n
    assert direct + sum(y / x for x, y in zip(a, b)) == 1
    for s in (Fraction(1, 3), Fraction(11, 2), Fraction(100)):
        rational_value = prod((x - s) / (x + s) for x in a)
        assert rational_value == direct + sum(y / (s + x) for x, y in zip(a, b))
        assert rational_value / s == 1 / s - sum(y / (x * (s + x)) for x, y in zip(a, b))

    c = [[1 / (x + y) for y in a] for x in a]
    c_inv = inverse(c)
    d = diagonal(b)
    assert multiply(multiply(d, c), d) == c_inv
    h0 = multiply(d, c)
    assert multiply(h0, h0) == diagonal([1] * n)

    # For t = k log 2 and integer rates the translated Hankel matrix and
    # the tail concentration matrix have exact rational entries.
    for k in range(4):
        powers = [Fraction(1, 2 ** int(k * x)) for x in a]
        e = diagonal(powers)
        h = multiply(e, h0)
        tail_gram = multiply(multiply(e, c), e)
        q = multiply(c_inv, tail_gram)
        assert multiply(h, h) == multiply(multiply(h0, q), h0)
        response = 1 - sum(y * w / x for x, y, w in zip(a, b, powers))
        tr = sum(h[i][i] for i in range(n))
        assert 2 * tr == 1 - response
        assert 0 <= tr <= 1


def main():
    random = Random(507483)
    cases = 0
    for n in range(1, 9):
        for _ in range(12):
            verify(random.sample(range(1, 42), n))
            cases += 1
    for n in range(1, 21):
        a = [Fraction(1, i) for i in range(1, n + 1)]
        actual = [-y / x for x, y in zip(a, residues(a))]
        expected = [(-1) ** (n + j + 1) * comb(n, j) * comb(n + j, j)
                    for j in range(1, n + 1)]
        assert actual == expected
    print(f'Checked {cases} rational matrix examples and reciprocal coefficients through n=20.')


if __name__ == '__main__':
    main()
