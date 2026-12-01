"""Exact arithmetic for the wider density range and the exceptional-coset theorem."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from verify_dense_ladder import EDGES, bounds

RATIO = Fraction(21, 50)
BETA = RATIO / (1 + RATIO)
ROW_NORM = {p: Fraction(b, 1000) for p, b in ((4, 751), (6, 819), (8, 860), (10, 886))}


def wider_cost(candidate):
    p, power, multipliers, rank = candidate
    return RATIO ** power * ROW_NORM[p] ** multipliers * (2 * BETA) ** rank


def check_wider_budget():
    for p, b in ROW_NORM.items():
        assert b**p >= (RATIO**p + RATIO) / (1 + RATIO)
    selection_point = Fraction(41, 50) * RATIO**2
    terms = Counter()
    for mask in range(1 << len(EDGES)):
        candidates = tuple(bounds(mask))
        if not candidates:
            continue
        selected = min(candidates, key=lambda b: (
            wider_cost(b) * selection_point ** ((b[0] - 4) // 2), b))
        terms[selected] += 1
    assert sum(terms.values()) == 421
    totals = {p: sum(n * wider_cost(b) for b, n in terms.items() if b[0] == p) for p in ROW_NORM}
    assert totals[4] <= Fraction(4407, 1000)
    assert totals[6] <= Fraction(22327, 1000)
    assert totals[8] == totals[10] == 0
    assert 4 * 25 * Fraction(593, 1000) > Fraction(7327, 1000)**2
    print('Nonnegative moment polynomial at all nonnegative spectral arguments')
    return terms


def check_exceptional_cosets():
    expected = {
        2: (2, 0, 0, 20, 40, 80, 160, 210, 210, 160, 80, 40, 20, 0, 0, 2),
        3: (306, 930, 3300, 7590, 11430, 12960, 10860, 6750, 3060, 1350, 330, 120, 60, 0, 0, 3),
    }
    floors = {2: 43, 3: 36_000}
    for q in (2, 3):
        counts = Counter(sum(c[u] == c[v] for u, v in EDGES) for c in product(range(q), repeat=10))
        assert tuple(counts[i] for i in range(16)) == expected[q]
        assert counts[15] == q
        cutoff = Fraction(100 * q, 139) - q + 1
        # The q constant colourings are discarded, so omit their degree-15 term.
        monomial = [((q**5 * counts[i] if i < 15 else 0) - comb(15, i) * (q - 1)**(15-i))
                    * cutoff**i for i in range(16)]
        bernstein = [sum(monomial[i] * Fraction(comb(j, i), comb(15, i)) for i in range(j + 1))
                     for j in range(16)]
        assert min(bernstein) > floors[q]
        print(f'All index-{q} Bernstein coefficients exceed {floors[q]}')


if __name__ == '__main__':
    check_wider_budget()
    check_exceptional_cosets()
