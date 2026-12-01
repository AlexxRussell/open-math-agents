"""Verify the six-point bound by rational simplex vertices."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import lcm


def reduce_rows(matrix, width):
    rows = [list(map(Fraction, row)) for row in matrix]
    pivot_cols = []
    for col in range(width):
        rank = len(pivot_cols)
        pivot = next((k for k in range(rank, len(rows)) if rows[k][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][col]
        rows[rank] = [c / scale for c in rows[rank]]
        for k in range(len(rows)):
            if k != rank and rows[k][col]:
                scale = rows[k][col]
                rows[k] = [a - scale * b for a, b in zip(rows[k], rows[rank])]
        pivot_cols.append(col)
    return tuple(map(tuple, rows)), tuple(pivot_cols)


def in_span(equation, basis):
    residual = list(equation)
    for row in basis:
        p = next(i for i, x in enumerate(row) if x)
        c = residual[p]
        if c:
            residual = [a - c * b for a, b in zip(residual, row)]
    return not any(residual)


@cache
def meets_positive_simplex(d, basis):
    """A convex combination of vertices is positive iff their supports cover all d coordinates."""
    covered = set()
    for size in range(1, min(d, len(basis) + 1) + 1):
        for support in combinations(range(d), size):
            augmented = [[row[i] for i in support] + [0] for row in basis]
            augmented.append([1] * (size + 1))
            reduced, pivots = reduce_rows(augmented, size)
            if len(pivots) != size or any(row[-1] for row in reduced[size:]):
                continue
            x = tuple(row[-1] for row in reduced[:size])
            if min(x) >= 0:
                covered.update(i for i, v in zip(support, x) if v > 0)
                if len(covered) == d:
                    return True
    return False


def proof_tree(n, collect=False):
    d = n - 1
    edges = {}
    for i, j in combinations(range(n), 2):
        edges[i, j] = tuple(int(i <= k < j) for k in range(d))

    def cycle_rows(cycle):
        pairs = [tuple(sorted((i, j))) for i, j in zip(cycle, cycle[1:] + cycle[:1])]
        eqs = {}
        for p, q in combinations(sorted(pairs), 2):
            row = tuple(a - b for a, b in zip(edges[p], edges[q]))
            if next(c for c in row if c) < 0:
                row = tuple(-c for c in row)
                pair = (q, p)
            else:
                pair = (p, q)
            eqs[row] = pair
        return eqs

    cycles = {p: cycle_rows(p) for p in ((0, *s) for s in permutations(range(1, n)) if s[0] < s[-1])}
    anchors = {p: rows for p, rows in cycles.items() if p[-1] == n - 1}
    exceptions = set()

    @cache
    def visit(basis):
        if not meets_positive_simplex(d, basis):
            return 'empty', ()
        if all(any(in_span(r, basis) for r in eqs) for eqs in cycles.values()):
            forced = tuple(sorted({min(pair, pair[::-1]) for eqs in cycles.values()
                                   for r, pair in eqs.items() if in_span(r, basis)}))
            return 'bad', forced

        candidates = []
        for cycle, eqs in anchors.items():
            if any(in_span(r, basis) for r in eqs):
                continue
            branches = {}
            for r, pair in sorted(eqs.items()):
                matrix, pivots = reduce_rows([*basis, r], d)
                branches[matrix[:len(pivots)]] = pair
            count = sum(meets_positive_simplex(d, child) for child in branches)
            candidates.append((count, cycle, branches))
        if not candidates:
            if not collect:
                raise AssertionError(f"Counterexample subspace for {n} points: {basis}")
            augmented = [list(row) + [0] for row in basis] + [[1] * (d + 1)]
            reduced, pivots = reduce_rows(augmented, d)
            assert len(pivots) == d == len(reduced), (d, basis)
            gaps = [row[-1] for row in reduced]
            assert all(gap > 0 for gap in gaps)
            denominator = lcm(*(gap.denominator for gap in gaps))
            points = [0]
            for gap in gaps:
                points.append(points[-1] + int(denominator * gap))
            exceptions.add(tuple(points))
            return 'exception', tuple(points)
        _, cycle, branches = min(candidates, key=lambda candidate: candidate[:2])
        # Keep every actual collision pair in the kernel certificate, including
        # those with the same row or equivalent extensions of the current span.
        witnesses = []
        for r, pair in sorted(anchors[cycle].items()):
            matrix, pivots = reduce_rows([*basis, r], d)
            child = visit(matrix[:len(pivots)])
            witnesses.append((pair, child))
        return 'branch', (cycle, tuple(witnesses))

    tree = visit(())
    if collect:
        print(f"n={n}: {len(exceptions)} exceptional rays ({visit.cache_info().currsize} visited subspaces)")
        for points in sorted(exceptions):
            def rainbow(cycle):
                return len({abs(points[i] - points[j]) for i, j in zip(cycle, cycle[1:] + cycle[:1])}) == n

            witness = next(cycle for cycle in cycles if rainbow(cycle))
            assert not any(rainbow(cycle) for cycle in anchors)
            print(points, 'has rainbow cycle', tuple(points[i] for i in witness))
    else:
        print(f"n={n}: valid for all positive real gaps ({visit.cache_info().currsize} visited subspaces)")
    return tree


if __name__ == '__main__':
    for n in range(3, 7):
        proof_tree(n)
    proof_tree(7, collect=True)
