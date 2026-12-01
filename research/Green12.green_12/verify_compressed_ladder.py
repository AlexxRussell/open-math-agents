"""Exact certificates for degree-two suppression around a chordless cycle."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

from verify_dense_ladder import CYCLES, EDGES, EDGE_BITS, bounds, component, forest_rank

RATIO = Fraction(4, 9)
H_MEAN = 2 * RATIO / (1 + RATIO)
CORR_MEAN = Fraction(297, 1000)
H_NORM = {p: Fraction(v, 1000) for p, v in ((4, 761), (6, 825), (8, 864), (10, 889))}
CORR_NORM = {p: Fraction(v, 1000) for p, v in ((4, 363), (6, 389), (8, 402), (10, 410))}


def support_trials(mask):
    edges = tuple(edge for i, edge in enumerate(EDGES) if mask & (1 << i))
    degree = Counter(v for edge in edges for v in edge)
    adjacency = {v: set() for v in degree}
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    branches = [v for v, d in degree.items() if d == 3]
    if len(branches) == 2:
        first, second = branches
        theta = component(first, edges)
        theta_size = sum(u in theta for u, _ in edges)
        direct = second in adjacency[first]
        exterior_rank = forest_rank((u, v) for u, v in edges if u not in theta)
        for p in (4, 6):
            yield (p, theta_size - p - 1, 0, 0, exterior_rank, 0), 2 * (theta_size - (5 if direct else 6))

    for vertices, cycle in CYCLES:
        if cycle & mask != cycle:
            continue
        if any(u in vertices and v in vertices and not (cycle & EDGE_BITS[frozenset((u, v))])
               for u, v in edges):
            continue
        external_degree_two = [v for v, d in degree.items() if d == 2 and v not in vertices
                               and len(adjacency[v] & vertices) <= 1]
        attachments = sum((u in vertices) != (v in vertices) for u, v in edges)
        for size in range(len(external_degree_two) + 1):
            for selection in combinations(external_degree_two, size):
                chosen = set(selection)
                if any(adjacency[v] & chosen for v in chosen):
                    continue
                corr_attachments = 0
                corr_edges = []
                for v in chosen:
                    if adjacency[v] & vertices:
                        corr_attachments += 1
                    else:
                        corr_edges.append(tuple(sorted(adjacency[v])))
                remaining = [(u, v) for u, v in edges if u not in vertices and v not in vertices
                             and u not in chosen and v not in chosen]
                corr_rank = forest_rank(corr_edges)
                ordinary_rank = forest_rank(corr_edges + remaining) - corr_rank
                ordinary_attachments = attachments - corr_attachments
                low_bias_exponent = 2 * (len(vertices) - 4) + min(corr_attachments, 4) + 2 * corr_rank
                for p in range(4, len(vertices) + 1, 2):
                    for use_corr_lp in range(min(corr_attachments, p) + 1):
                        use_ordinary_lp = min(ordinary_attachments, p - use_corr_lp)
                        power = len(vertices) - p + corr_attachments - use_corr_lp
                        yield (p, power, use_ordinary_lp, use_corr_lp, ordinary_rank, corr_rank), low_bias_exponent


def coefficient(trial):
    p, power, h_factors, corr_factors, h_forest, corr_forest = trial
    assert min(power, h_factors, corr_factors, h_forest, corr_forest) >= 0
    return (RATIO**power * H_NORM[p]**h_factors * CORR_NORM[p]**corr_factors
            * H_MEAN**h_forest * CORR_MEAN**corr_forest)


def verify():
    for p in H_NORM:
        assert H_NORM[p]**p >= (RATIO**p + RATIO) / (1 + RATIO)
        assert CORR_NORM[p]**p >= RATIO**(p+1)
    assert CORR_MEAN**2 >= RATIO**3
    moment_terms = Counter()
    low_bias = Counter()
    selection_point = Fraction(17, 20) * RATIO**2
    for mask in range(1 << len(EDGES)):
        if not tuple(bounds(mask)):
            continue
        trials = tuple(support_trials(mask))
        selected = min((trial for trial, _ in trials), key=lambda t: (
            coefficient(t) * selection_point ** ((t[0] - 4) // 2), t))
        moment_terms[selected] += 1
        low_bias[max(exponent for _, exponent in trials)] += 1
    totals = {p: sum(n * coefficient(b) for b, n in moment_terms.items() if b[0] == p) for p in H_NORM}
    assert totals[4] <= Fraction(4445, 1000)
    assert totals[6] <= Fraction(21079, 1000)
    assert totals[8] == totals[10] == 0
    assert 4 * Fraction(555, 1000) * 25 > Fraction(6079, 1000) ** 2
    assert low_bias == {2: 5, 3: 5, 4: 11, 5: 40, 6: 80, 7: 20, 8: 150, 9: 50, 10: 20, 12: 40}
    assert sum(low_bias.values()) == 421
    assert sum(n * Fraction(12, 25)**e for e, n in low_bias.items()) < 5
    print('Dense cutoff 9/13 and low-bias cutoff 144/625 verified')
    return moment_terms, low_bias


if __name__ == '__main__':
    verify()
