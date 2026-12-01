"""Check the operator obtained by dividing Q(A+J)Q by 2 modulo 2."""
from collections import defaultdict

I = (1, 0, 0, 1)
J = (0, 1, 1, 0)
T = (1, 1, 0, 1)
TT = (1, 0, 1, 1)
C = (0, 3, 1, 1)


def matrix_product(g, h, modulus):
    a, b, c, d = g
    e, f, i, j = h
    return tuple(x % modulus for x in (a * e + b * i, a * f + b * j,
                                        c * e + d * i, c * f + d * j))


def group_product(x, y):
    output = defaultdict(int)
    for g, a in x.items():
        for h, b in y.items():
            output[matrix_product(g, h, 4)] += a * b
    return {g: a % 4 for g, a in output.items() if a % 4}


def divided_operator():
    # Q = 1 - (1-C+C²)/3 over Z/4, where 1/3 = 3.
    q = {I: 2, C: 3, matrix_product(C, C, 4): 1}
    right_and_left_shifts_plus_swap = {T: 1, TT: 1, J: 1}
    full = group_product(group_product(q, right_and_left_shifts_plus_swap), q)
    sums = defaultdict(int)
    derivatives = defaultdict(lambda: [0] * 4)
    for lift, coefficient in full.items():
        g = tuple(x % 2 for x in lift)
        sums[g] += coefficient
        for i, x in enumerate(lift):
            derivatives[g][i] += coefficient * (x // 2)
    assert all(value % 2 == 0 for value in sums.values())
    return {g: tuple((sums[g] // 2 * x + d) % 2 for x, d in zip(g, derivatives[g]))
            for g in sorted(sums)}


def check_square_zero(terms):
    output = defaultdict(lambda: [0] * 4)
    for g, a in terms.items():
        for h, b in terms.items():
            row = output[matrix_product(g, h, 2)]
            for i, x in enumerate(matrix_product(a, b, 2)):
                row[i] += x
    assert all(x % 2 == 0 for matrix in output.values() for x in matrix)


if __name__ == '__main__':
    terms = divided_operator()
    for g, coefficient in terms.items():
        print(g, coefficient)
    check_square_zero(terms)
    print('square is zero')
