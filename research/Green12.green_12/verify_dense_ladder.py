"""Exact finite checks for the dense Cayley Möbius ladder estimate."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product

VERTICES = tuple(range(10))
EDGES = tuple((i, 5 + (i + step) % 5) for i in range(5) for step in (-1, 0, 1))
EDGE_BITS = {frozenset(e): 1 << i for i, e in enumerate(EDGES)}
MAX_RATIO = Fraction(39, 100)
MAX_COMPLEMENT_DENSITY = MAX_RATIO / (1 + MAX_RATIO)
ROW_NORM = {p: Fraction(b, 1000) for p, b in ((4, 739), (6, 811), (8, 854), (10, 881))}
WEIGHTS = {4: 1000, 6: 140, 8: 15, 10: 48}


def cycles():
    """Enumerate unoriented simple cycles, with rotation and reversal removed."""
    for length in (4, 6, 8, 10):
        for vertices in combinations(VERTICES, length):
            start, *others = vertices
            for rest in permutations(others):
                if rest[0] >= rest[-1]:
                    continue
                path = (start,) + rest
                path_edges = tuple(EDGE_BITS.get(frozenset(e), 0)
                                   for e in zip(path, path[1:] + path[:1]))
                if all(path_edges):
                    yield frozenset(vertices), sum(path_edges)


CYCLES = tuple(cycles())


def component(vertex, edges):
    result = {vertex}
    while True:
        before = len(result)
        for u, v in edges:
            if u in result or v in result:
                result.update((u, v))
        if len(result) == before:
            return result


def forest_rank(edges):
    representatives = list(VERTICES)
    result = 0
    for u, v in edges:
        source, target = representatives[u], representatives[v]
        if source != target:
            representatives = [target if label == source else label for label in representatives]
            result += 1
    return result


def bounds(mask):
    edges = tuple(e for i, e in enumerate(EDGES) if mask & (1 << i))
    degree = Counter(v for edge in edges for v in edge)
    branches = [v for v in degree if degree[v] == 3]
    if not branches:
        return
    contained = [(v, c) for v, c in CYCLES if (c & mask) == c]
    union = 0
    for _, c in contained:
        union |= c
    if union != mask:
        return

    if len(branches) == 2:
        first, second = branches
        if (first < 5) == (second < 5):
            return
        theta = component(first, edges)
        e = sum(u in theta for u, _ in edges)
        exterior = tuple((u, v) for u, v in edges if u not in theta)
        for p in (4, 6):
            yield p, e - p - 1, 0, forest_rank(exterior)

    for vertices, cycle in contained:
        if any(u in vertices and v in vertices and not (EDGE_BITS[frozenset((u,v))] & cycle)
               for u,v in edges):
            continue
        attachments = sum((u in vertices) != (v in vertices) for u,v in edges)
        exterior = tuple((u,v) for u,v in edges if u not in vertices and v not in vertices)
        for p in range(4, len(vertices) + 1, 2):
            yield p, len(vertices) - p, min(attachments, p), forest_rank(exterior)


def cost(candidate):
    p, convolution_power, multipliers, rank = candidate
    assert min(convolution_power, multipliers, rank) >= 0
    return MAX_RATIO ** convolution_power * ROW_NORM[p] ** multipliers * (2 * MAX_COMPLEMENT_DENSITY) ** rank


def check_dense_bound():
    cycle_counts = Counter(len(vertices) for vertices, _ in CYCLES)
    assert cycle_counts == {4: 5, 6: 15, 8: 25, 10: 8}
    for p, b in ROW_NORM.items():
        assert b**p >= (MAX_RATIO**p + MAX_RATIO) / (1 + MAX_RATIO)
    terms = Counter()
    for mask in range(1 << len(EDGES)):
        candidates = tuple(bounds(mask))
        if candidates:
            selected = min(candidates, key=lambda b: (cost(b) * WEIGHTS[b[0]], b))
            terms[selected] += 1
    assert sum(terms.values()) == 421
    totals = {p: sum(n * cost(b) for b,n in terms.items() if b[0] == p) for p in cycle_counts}
    upper = {4: Fraction(3611, 1000), 6: Fraction(14927, 1000), 8: Fraction(17507, 1000), 10: 0}
    for p in cycle_counts:
        assert totals[p] <= upper[p] < cycle_counts[p]
        print(f'{p}-cycle budget: at most {upper[p]}, less than {cycle_counts[p]}')
    return terms


def check_odd_character_obstruction():
    a = (0, 1, 2, 4, 5)
    transfers = {(u,v): tuple((b-u) % 7 for b in a if (u+v-b) % 7 in a) for u,v in product(a, repeat=2)}
    coefficients = [0] * 7
    for path in product(a, repeat=5):
        partial = (1,0,0,0,0,0,0)
        for u,v in zip(path, path[1:] + path[:1]):
            next_partial = [0] * 7
            for residue, count in enumerate(partial):
                for difference in transfers[u,v]:
                    next_partial[(residue+difference) % 7] += count
            partial = next_partial
        for residue,count in enumerate(partial):
            coefficients[residue] += count
    assert coefficients == [335175,314638,307151,327892,327892,307151,314638]
    c0,c1,c2,c3,*_ = coefficients
    x = Fraction(12469,10000)
    assert 1 < x and x**3 + x**2 - 2*x - 1 < 0
    assert (c0 - 2*c2 + c3) + (c1-c3)*x + (c2-c3)*x**2 < 0
    print('Z/7 odd-character obstruction verified exactly')


if __name__ == '__main__':
    check_dense_bound()
    check_odd_character_obstruction()
