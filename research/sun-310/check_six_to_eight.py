"""Verify the six- through eight-point cases of Sun's Conjecture 3.10(i)."""

from itertools import combinations, permutations
from math import factorial
import z3


def matching(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def cycle_edges(order):
    return sorted(tuple(sorted(edge)) for edge in zip(order, order[1:] + order[:1]))


def reflect(pattern):
    return tuple((kind, tuple(5 - i for i in indices)) for kind, indices in pattern)


# The written argument excludes these patterns for admissible real inputs.
PATTERN_I = (
    ('sum', (0, 4, 1, 3)), ('sum', (0, 5, 2, 3)),
    ('product', (0, 3, 2, 5)), ('product', (0, 4, 1, 5)),
)
PATTERN_II = (
    ('sum', (0, 4, 1, 3)), ('sum', (1, 4, 2, 3)),
    ('sum', (0, 5, 2, 3)), ('sum', (0, 3, 1, 2)),
    ('product', (0, 1, 3, 5)), ('product', (0, 2, 3, 4)),
)


def verify(n, negative, largest_pair=False):
    v = tuple(range(n))
    x = tuple(z3.Real(f'x{i}') for i in v)
    # Every genuine counterexample instantiates these with log absolute values.
    log_abs = tuple(z3.Real(f'l{i}') for i in v)
    magnitude = tuple(-x[i] if i < negative else x[i] for i in v)
    s = z3.SolverFor('QF_LRA')
    s.add(*(x[i] < x[i + 1] for i in range(n - 1)))
    s.add(x[-1] == 1)
    s.add(*(p > 0 for p in magnitude))
    if largest_pair:
        assert n >= 7 and negative <= n - 2
        s.add(magnitude[0] < x[-2])
    for i, j in combinations(v, 2):
        s.add((magnitude[i] < magnitude[j]) == (log_abs[i] < log_abs[j]))
        s.add((magnitude[i] == magnitude[j]) == (log_abs[i] == log_abs[j]))

    # In every four points a<b<c<d only a+d=b+c can repeat a pair sum.
    # Products of different signs cannot repeat. For products of equal sign,
    # an equality is equivalent to equality of the sums of the logarithms.
    atoms = {}
    for a, b, c, d in combinations(v, 4):
        for f, g, h, j in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
            eqs = {}
            if (f, g) == (a, d):
                eqs['sum'] = x[f] + x[g] == x[h] + x[j]
            if ((f < negative) ^ (g < negative)) == ((h < negative) ^ (j < negative)):
                eqs['product'] = log_abs[f] + log_abs[g] == log_abs[h] + log_abs[j]
            if len(eqs) == 2:
                # Distinct unordered pairs cannot have the same sum and product.
                s.add(z3.Not(z3.And(*eqs.values())))
            atoms[matching(f, g, h, j)] = eqs

    if n == 6 and negative == 3:
        s.add(z3.Or(*(x[i] != -x[5 - i] for i in range(3))))
        for pattern in (PATTERN_I, PATTERN_II, reflect(PATTERN_II)):
            s.add(z3.Not(z3.And(*(atoms[matching(*indices)][kind] for kind, indices in pattern))))

    count = 0
    for order in permutations(v[1:]):
        if order[0] > order[-1]:
            continue
        edges = cycle_edges((0, *order))
        if largest_pair and (n - 2, n - 1) not in edges:
            continue
        collisions = [eq for a, b in combinations(edges, 2) if len(set(a + b)) == 4
                      for eq in atoms[a, b].values()]
        s.add(z3.Or(*collisions))
        count += 1
    expected_cycles = factorial(n - 2) if largest_pair else factorial(n - 1) // 2
    assert count == expected_cycles
    result = s.check()
    assert result == z3.unsat, (n, negative, largest_pair, result)
    label = ' including largest pair' if largest_pair else ''
    print(f'{negative} negative and {n-negative} positive points{label}: UNSAT, {count} cycles')


if __name__ == '__main__':
    print(f'Z3 {z3.get_version_string()}')
    for n in range(6, 9):
        for negative in range(2, n // 2 + 1):
            verify(n, negative)
    for n in (7, 8):
        for negative in range(2, n - 1):
            verify(n, negative, largest_pair=True)
