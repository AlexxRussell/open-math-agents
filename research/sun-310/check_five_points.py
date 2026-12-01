"""Verify the five-point sum/product classification using exact rational polynomials."""
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
import json
from operator import or_
from pathlib import Path

N = 5
VERTICES = tuple(range(N))
ZERO_POWER = (0,) * N
ONE = {ZERO_POWER: Fraction(1)}
X = [{tuple(int(j == i) for j in VERTICES): Fraction(1)} for i in VERTICES]

def add(f, g, sign=1):
    out = f.copy()
    for p, c in g.items():
        out[p] = out.get(p, 0) + sign * c
        if not out[p]:
            del out[p]
    return out

def multiply(f, g):
    out = {}
    for p, c in f.items():
        for q, d in g.items():
            power = tuple(a + b for a, b in zip(p, q))
            out[power] = out.get(power, 0) + c * d
    return {p: c for p, c in out.items() if c}

def decode(terms):
    out = {}
    for coefficient, exponents in terms:
        assert len(exponents) == N and all(type(e) is int and e >= 0 for e in exponents)
        p = tuple(exponents)
        assert p not in out
        out[p] = Fraction(coefficient)
        assert out[p]
    return out

def identity(target, witnesses, hypotheses):
    assert len(witnesses) == len(hypotheses)
    value = {}
    for witness, hypothesis in zip(witnesses, hypotheses):
        value = add(value, multiply(decode(witness), hypothesis))
    assert value == target

def check_tree(node, hypotheses):
    kind = node['type']
    if kind == 'unit':
        identity(ONE, node['witness'], hypotheses)
    elif kind == 'forbidden':
        indices = node['indices']
        assert len(indices) in (1, 2) and len(set(indices)) == len(indices)
        target = X[indices[0]] if len(indices) == 1 else add(X[indices[0]], X[indices[1]], -1)
        identity(target, node['witness'], hypotheses)
    elif kind == 'pairs':
        a,b,c,d = node['indices']
        assert len({a,b,c,d}) == 4
        for i, j, witness in zip((a,c), (b,d), node['witness'], strict=True):
            identity(add(X[i],X[j]), witness, hypotheses)
    else:
        assert kind == 'factor' and node['terms']
        target = ONE
        factors = []
        for polynomial, exponent in node['terms']:
            assert type(exponent) is int and exponent >= 1
            factor = decode(polynomial)
            factors.append(factor)
            for _ in range(exponent):
                target = multiply(target, factor)
        identity(target, node['witness'], hypotheses)
        for child, factor in zip(node['next'], factors, strict=True):
            check_tree(child, hypotheses + [factor])

def matching(a, b):
    return tuple(sorted((tuple(sorted(a)),tuple(sorted(b)))))

def main():
    edges = list(combinations(VERTICES,2))
    matchings = sorted(matching(a,b) for a,b in combinations(edges,2) if set(a).isdisjoint(b))
    assert len(matchings) == 15
    masks = []
    cycles = []
    for other in permutations(VERTICES[1:]):
        if other[0] > other[-1]:
            continue
        order = (0,) + other
        cycle = {tuple(sorted(pair)) for pair in zip(order, order[1:]+order[:1])}
        cycles.append(cycle)
    assert len(cycles) == 12
    for pair in matchings:
        masks.append(sum(1 << i for i, cycle in enumerate(cycles) if set(pair) <= cycle))
    everything = (1 << len(cycles))-1
    def covers(s):
        return reduce(or_, (masks[i] for i in s), 0) == everything
    minimal = []
    for k in range(1,16):
        for s in combinations(range(15),k):
            if covers(s) and all(not covers(s[:j]+s[j+1:]) for j in range(k)):
                minimal.append(s)
    transports = []
    for p in permutations(VERTICES):
        transports.append([matchings.index(matching([p[i] for i in a],[p[i] for i in b])) for a,b in matchings])
    certificates = json.loads(Path(__file__).with_name('FivePointCertificates.json').read_text())
    certified = set()
    for record in certificates:
        cover, colors = record['matching'], record['color']
        assert tuple(cover) in minimal and len(cover)==len(colors)
        hypotheses = []
        for i, color in zip(cover, colors):
            (a,b),(c,d) = matchings[i]
            assert color in (0,1)
            operation = (add,multiply)[color]
            hypotheses.append(add(operation(X[a],X[b]),operation(X[c],X[d]),-1))
        check_tree(record['proof'], hypotheses)
        for transport in transports:
            certified.add(tuple(sorted((transport[i],color) for i,color in zip(cover,colors))))
    required = {tuple(zip(s, colors)) for s in minimal for colors in product((0,1),repeat=len(s))}
    assert required == certified
    print(f"Verified {len(cycles)} cycles, {len(minimal)} minimal covers and {len(required)} colored covers "
          f"using {len(certificates)} exact polynomial certificates.")

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without Python optimization so all assertions are active.")
    main()
