"""Replay fixed cycle families for the nine-point case of Sun's Conjecture 3.10(i)."""

from itertools import combinations
import json
from pathlib import Path
from time import monotonic

import z3


def check(n, negative, templates, insertable=False):
    start = monotonic()
    vertices = tuple(range(n))
    x = [z3.Real(f'x{i}') for i in vertices]
    log_abs = [z3.Real(f'l{i}') for i in vertices]
    abs_value = [-x[i] if i < negative else x[i] for i in vertices]
    solver = z3.SolverFor('QF_LRA')
    solver.add(x[-1] == 1)
    solver.add(*(v > 0 for v in abs_value))
    solver.add(*(a < b for a, b in zip(x, x[1:])))
    for i, j in combinations(vertices, 2):
        solver.add((abs_value[i] < abs_value[j]) == (log_abs[i] < log_abs[j]))
        solver.add((abs_value[i] == abs_value[j]) == (log_abs[i] == log_abs[j]))

    edges = tuple(combinations(vertices, 2))
    atoms = {}
    for edge, other in combinations(edges, 2):
        i, j = edge
        k, l = other
        if len({i, j, k, l}) != 4:
            continue
        sum_eq = x[i] + x[j] == x[k] + x[l]
        if ((i < negative) ^ (j < negative)) == ((k < negative) ^ (l < negative)):
            prod_eq = log_abs[i] + log_abs[j] == log_abs[k] + log_abs[l]
            solver.add(z3.Not(z3.And(sum_eq, prod_eq)))
            atoms[edge, other] = (sum_eq, prod_eq)
        else:
            atoms[edge, other] = (sum_eq,)

    assert len(templates) == len(set(templates)) and templates
    for encoded in templates:
        cycle = tuple(map(int, encoded))
        assert tuple(sorted(cycle)) == vertices
        arc_set = sorted(tuple(sorted((a, b))) for a, b in zip(cycle, (*cycle[1:], cycle[0])))
        if insertable:
            assert all(b >= negative for a, b in arc_set)
            assert (n - 2, n - 1) in arc_set or (n - 3, n - 1) in arc_set
        solver.add(z3.Or(*(eq for pair in combinations(arc_set, 2) for eq in atoms.get(pair, ()))))
    verdict = solver.check()
    assert verdict == z3.unsat, (negative, verdict)
    print(f'{negative}+{n-negative}: {verdict}, {len(templates)} cycles, {monotonic()-start:.3f}s')


if __name__ == '__main__':
    print(f'Z3 {z3.get_version_string()}')
    data = json.loads(Path(__file__).with_name('nine_templates.json').read_text())
    assert set(data) == {'2', '3', '4'}
    for count, cycles in sorted(data.items()):
        check(9, int(count), cycles)
