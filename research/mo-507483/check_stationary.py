"""Exact Mellin-transform and interior root-count checks for Jatpil's sums."""
from fractions import Fraction as Q
from math import comb, lcm, prod
from itertools import pairwise


def coeff(n, j):
    return (-1)**(n+j+1)*comb(n,j)*comb(n+j,j)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def derivative(p):
    return trim([i*p[i] for i in range(1,len(p))])


def rem(p, q):
    r = p.copy()
    while len(r)>=len(q):
        scale = Q(r[-1],q[-1])
        off = len(r)-len(q)
        for i,x in enumerate(q):
            r[off+i] -= scale*x
        r = trim(r)
    return r


def sturm_open_unit(poly):
    p=trim(poly)
    while p and p[0]==0:
        p=p[1:]
    if len(p)<=1: return 0
    seq=[p,derivative(p)]
    while (r:=rem(*seq[-2:])):
        # Positive rescaling preserves all variations.
        d=lcm(*(x.denominator for x in r))
        from math import gcd
        vals=[int(-x*d) for x in r]
        g=gcd(*vals)
        seq.append([x//g for x in vals])
    def variations(values):
        signs=[x>0 for x in values if x]
        return sum(a!=b for a,b in pairwise(signs))
    assert p[0] and sum(p)
    return variations([s[0] for s in seq])-variations([sum(s) for s in seq])


if __name__=='__main__':
    moment_count=0
    for n in range(1,51):
        coeffs=[(j,coeff(n,j)) for j in range(1,n+1)]
        for s in [Q(1,j) for j in range(1,n+1)]+[Q(7,5)]:
            left=1/s+sum(c/(s+Q(1,j)) for j,c in coeffs)
            right=prod((1-j*s)/(1+j*s) for j,c in coeffs)/s
            assert left==right
            moment_count+=1
        if n <= 6:
            L=lcm(*range(1,n+1))
            p=[0]*(L+1);p[0]=1
            for j,c in coeffs:p[L//j]=c
            roots=sturm_open_unit(p)
            stationary=sturm_open_unit(derivative(p))
            assert (roots,stationary)==(n,n-1)
            print(f'degree {n}: {roots} interior zeros and {stationary} interior stationary points')
    print(f'{moment_count} exact rational Mellin identities checked')
