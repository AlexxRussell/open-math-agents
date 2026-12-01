"""Compute the eigenvalue-3 kernel on six projective lines over F_5."""
from verify import IDENTITY, LOWER, MODULUS, SCALED_SWAP, UPPER

LINES = [(1, t) for t in range(MODULUS)] + [(0, 1)]


def representation(g, degree):
    a, b, c, d = g
    rows = []
    for x, y in LINES:
        u, v = (a * x + c * y) % MODULUS, (b * x + d * y) % MODULUS
        factor = u or v
        line_index = (v * pow(u, -1, MODULUS)) % MODULUS if u else MODULUS
        row = [0] * len(LINES)
        row[line_index] = pow(factor, degree, MODULUS)
        rows.append(row)
    return rows


def add(*matrices):
    return [[sum(entries) % MODULUS for entries in zip(*rows)]
            for rows in zip(*matrices)]


def scaled(matrix, coefficient):
    return [[coefficient * value % MODULUS for value in row] for row in matrix]


def rank(rows):
    rows = [row.copy() for row in rows]
    current = 0
    for column in range(len(rows[0])):
        pivot = next((j for j in range(current, len(rows)) if rows[j][column]), None)
        if pivot is None:
            continue
        rows[current], rows[pivot] = rows[pivot], rows[current]
        pivot_row = rows[current]
        inverse = pow(pivot_row[column], -1, MODULUS)
        for j in range(current + 1, len(rows)):
            factor = rows[j][column] * inverse
            rows[j] = [(a - factor * b) % MODULUS for a, b in zip(rows[j], pivot_row)]
        current += 1
    return current


if __name__ == '__main__':
    for degree_residue in (1, 3):
        identity = representation(IDENTITY, degree_residue)
        a_minus_three = add(representation(UPPER, degree_residue),
                            representation(LOWER, degree_residue), scaled(identity, -3))
        for beta in (2, 3):
            b_minus_beta = add(representation(SCALED_SWAP, degree_residue), scaled(identity, -beta))
            dimension = len(LINES) - rank(a_minus_three + b_minus_beta)
            print(degree_residue, beta, dimension)
            assert dimension == (1 if beta == 2 else 0)
