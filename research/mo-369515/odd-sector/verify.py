"""Check the two degree-six identities in F_5[SL_2(F_5)]."""
from collections import defaultdict

MODULUS = 5
IDENTITY = (1, 0, 0, 1)
UPPER = (1, 1, 0, 1)
LOWER = (1, 0, 1, 1)
SCALED_SWAP = (0, 2, 2, 0)
PHI = {UPPER: 1, LOWER: 1}


def matrix_product(g, h):
    a, b, c, d = g
    e, f, i, j = h
    return tuple(k % MODULUS for k in (a * e + b * i, a * f + b * j,
                                         c * e + d * i, c * f + d * j))


def product(lhs, rhs):
    terms = defaultdict(int)
    for g, a in lhs.items():
        for h, b in rhs.items():
            terms[matrix_product(g, h)] += a * b
    return {g: a % MODULUS for g, a in terms.items() if a % MODULUS}


def phi_minus(x):
    return PHI | ({IDENTITY: MODULUS - x} if x else {})


def projector(eigenvalue):
    terms = {}
    matrix = IDENTITY
    for exponent in range(4):
        terms[matrix] = pow(eigenvalue, -exponent, MODULUS)
        matrix = matrix_product(matrix, SCALED_SWAP)
    assert matrix == IDENTITY and len(terms) == 4
    return terms


def verify(eigenvalue, roots):
    ring_element = projector(eigenvalue)
    support_sizes = [len(ring_element)]
    for root in roots:
        ring_element = product(phi_minus(root), ring_element)
        support_sizes.append(len(ring_element))
    assert not ring_element
    print(f"scaled-swap eigenvalue {eigenvalue}: supports {support_sizes}")


if __name__ == "__main__":
    verify(3, (0, 1, 1, 1, 2, 2))
    verify(2, (0, 1, 1, 3, 3, 3))
