"""Exact classification by real positive gap variables. Python 3.9+."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache, reduce
from itertools import accumulate, combinations, permutations
from math import gcd, lcm


def primitive(row, orient=False):
    divisor = reduce(gcd, row, 0)
    if not divisor:
        return tuple(row)
    if orient and next(x for x in row if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in row)


def pivot(row):
    return next(i for i, x in enumerate(row) if x)


def eliminate(vector, row):
    p = pivot(row)
    if vector[p] == 0:
        return vector
    return tuple(row[p] * x - vector[p] * y for x, y in zip(vector, row))


@cache
def remainder(form, basis):
    for row in basis:
        form = primitive(eliminate(form, row), orient=True)
    return form


@cache
def extend(basis, form):
    row = remainder(form, basis)
    if not any(row):
        return basis
    other = [primitive(eliminate(r, row), orient=True) for r in basis]
    return tuple(sorted([*other, row], key=pivot))


@cache
def strictly_feasible(d, basis):
    # Substitute pivot gaps into all gap_i > 0. Pivots are positive.
    inequalities = set()
    for i in range(d):
        row = tuple(int(i == j) for j in range(d))
        for equation in basis:
            row = primitive(eliminate(row, equation))
        inequalities.add(row)
    # Fourier--Motzkin. Strict lower and upper bounds are compatible
    # precisely when every one of the former is smaller than every latter.
    while inequalities:
        if any(not any(row) for row in inequalities):
            return False
        cols = [j for j in range(d) if any(row[j] for row in inequalities)]
        def cost(j):
            return sum(r[j] > 0 for r in inequalities) * sum(r[j] < 0 for r in inequalities)
        j = min(cols, key=cost)
        lower = [r for r in inequalities if r[j] > 0]
        upper = [r for r in inequalities if r[j] < 0]
        keep = {r for r in inequalities if r[j] == 0}
        for u in lower:
            for v in upper:
                keep.add(primitive(tuple(u[j]*b - v[j]*a for a,b in zip(u,v))))
        inequalities = keep
    return True


def oriented_cycles(n, anchored=False):
    interior = range(1, n-1) if anchored else range(1, n)
    for tail in permutations(interior):
        if anchored:
            yield (0, *tail, n-1)
        elif tail[0] < tail[-1]:
            yield (0, *tail)


def lengths(points, cycle):
    return tuple(abs(points[a] - points[b]) for a,b in zip(cycle, cycle[1:] + cycle[:1]))


def representative(d, basis):
    if len(basis) != d-1:
        raise ValueError('The surviving family requires more than one parameter')
    fixed = {pivot(row) for row in basis}
    free, = set(range(d)) - fixed
    gaps = [Fraction(1)] * d
    for row in basis:
        j = pivot(row)
        gaps[j] = Fraction(-row[free], row[j])
    scale = lcm(*(g.denominator for g in gaps))
    return tuple(accumulate([0] + [int(g*scale) for g in gaps]))


def classify(n):
    d = n-1
    edges = {(i,j): tuple(int(i <= k < j) for k in range(d))
             for i,j in combinations(range(n), 2)}
    # Intern equality forms shared by different cycles.
    indices, forms = {}, []
    def intern(row):
        norm = primitive(row, orient=True)
        if norm not in indices:
            indices[norm] = len(forms)
            forms.append(norm)
        return indices[norm]
    pair_form = {}
    for (p,u),(q,v) in combinations(edges.items(),2):
        pair_form[p,q] = pair_form[q,p] = intern(tuple(a-b for a,b in zip(u,v)))
    def forms_in(cycle):
        es = [tuple(sorted((a,b))) for a,b in zip(cycle,cycle[1:] + cycle[:1])]
        return tuple(sorted({pair_form[p,q] for p,q in combinations(es,2)}))
    anchors = [forms_in(c) for c in oriented_cycles(n, anchored=True)]
    # Every distinct distance attached to an edge is linear on this cone.
    # An anchored cycle without a forced collision must collide on one of
    # its finitely many equality hyperplanes if a counterexample is to exist.
    @cache
    def visit(basis):
        residuals = [remainder(f,basis) for f in forms]
        forced = {i for i,r in enumerate(residuals) if not any(r)}
        chosen = None
        for cycle in anchors:
            if any(i in forced for i in cycle):
                continue
            children = {extend(basis,residuals[i]) for i in cycle}
            possible = {b for b in children if strictly_feasible(d,b)}
            if not possible:
                return frozenset()
            if chosen is None or len(possible) < len(chosen):
                chosen = possible
        if chosen is not None:
            return frozenset().union(*(visit(b) for b in sorted(chosen)))
        # All anchored cycles fail identically. A nonempty open part of a
        # real linear subspace cannot be covered by finitely many proper
        # hyperplanes. An unrestricted cycle is generically rainbow exactly
        # when none of its equality forms vanishes throughout the subspace.
        good = any(not any(i in forced for i in forms_in(c)) for c in oriented_cycles(n))
        if not good:
            return frozenset()
        return frozenset({representative(d, basis)})
    points = sorted(visit(()))
    for p in points:
        assert any(len(set(lengths(p,c))) == n for c in oriented_cycles(n))
        assert all(len(set(lengths(p,c))) < n for c in oriented_cycles(n, True))
    normalized = sorted({min(p, tuple(p[-1]-v for v in reversed(p))) for p in points})
    print(f'n={n}: {len(points)} oriented positive-gap rays; {len(normalized)} up to reflection')
    for p in normalized:
        print(' ', *p)
    for f in (strictly_feasible, extend, remainder):
        f.cache_clear()
    return normalized


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('sizes', nargs='*', type=int, default=list(range(3,11)))
    args = parser.parse_args()
    for size in args.sizes:
        if size < 3:
            parser.error('Use at least three points.')
        classify(size)
