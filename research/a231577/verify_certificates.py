"""Verify either A231577 ECPP certificate with Python 3 and its standard library.

Run `python3 verify_certificates.py 25291` or `python3 verify_certificates.py 61943`
in the directory containing the corresponding cert-<n>.txt. The elliptic order
bound used here is the elementary #E(F_p) <= 2*p+1. The scalar multiplication
checks invertibility of all its nonzero branch denominators modulo the subject.
"""
from ast import literal_eval
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
from sys import argv

PRATT = {
    12671: (14, [(2, 1), (5, 1), (7, 1), (181, 1)]),
    25343: (5, [(2, 1), (12671, 1)]),
    29033: (3, [(2, 3), (19, 1), (191, 1)]),
    46649: (15, [(2, 3), (7, 3), (17, 1)]),
    373193: (3, [(2, 3), (46649, 1)]),
    52840061: (2, [(2, 2), (5, 1), (7, 1), (13, 1), (29033, 1)]),
    5718809533: (5, [(2, 2), (3, 1), (1277, 1), (373193, 1)]),
    57188095331: (2, [(2, 1), (5, 1), (5718809533, 1)]),
    2167531440889: (7, [(2, 3), (3, 1), (11, 1), (17, 2), (19, 1), (59, 1), (25343, 1)]),
    18130934674583131147: (2, [(2, 1), (3, 1), (52840061, 1), (57188095331, 1)]),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(None)
def prime_leaf(p):
    if p < 10000:
        return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    a, factors = PRATT[p]
    return (prod(q ** e for q, e in factors) == p - 1 and pow(a, p-1, p) == 1
            and all(prime_leaf(q) and pow(a, (p-1)//q, p) != 1 for q, _ in factors))


def multiply(n, a, x, y, scalar):
    """Binary multiplication in Jacobian coordinates; None represents infinity."""
    X, Y, Z = 0, 1, 0
    denominator_product = 1
    for bit in bin(scalar)[2:]:
        if Z == 0 or Y == 0:
            X, Y, Z = 0, 1, 0
        else:
            z2, y2 = Z*Z % n, Y*Y % n
            d, e = 4*X*y2 % n, (3*X*X + a*z2*z2) % n
            u = (e*e - 2*d) % n
            denominator_product = denominator_product*(2*Y) % n
            X, Y, Z = u, (e*(d-u) - 8*y2*y2) % n, 2*Y*Z % n
        if bit == '0':
            continue
        if Z == 0:
            X, Y, Z = x, y, 1
            continue
        z2 = Z*Z % n
        z3 = z2*Z % n
        dx, dy = (x*z2-X) % n, (y*z3-Y) % n
        if dx == 0:
            require((y*z3+Y) % n == 0, 'unsupported equal-point addition')
            X, Y, Z = 0, 1, 0
            continue
        dx2 = dx*dx % n
        dx3, v = dx2*dx % n, X*dx2 % n
        u = (dy*dy-dx3-2*v) % n
        denominator_product = denominator_product*dx % n
        X, Y, Z = u, (dy*(v-u)-Y*dx3) % n, Z*dx % n
    require(gcd(denominator_product, n) == 1, 'noninvertible branch denominator')
    if Z == 0:
        return None
    iz = pow(Z, -1, n)
    return X*iz*iz % n, Y*iz*iz*iz % n


def verify(original_n):
    exponent = {25291: 5106, 61943: 7149}[original_n]
    y = original_n - exponent
    target = 2**exponent + y*(y+1)//2
    nodes = literal_eval(Path(f'cert-{original_n}.txt').read_text())
    require(0 < exponent < original_n and nodes[0][0] == target, 'wrong initial subject')
    child = None
    for n, trace, cofactor, a, point in reversed(nodes):
        require(n > 3 and gcd(n, 6) == 1 and cofactor > 0, 'invalid curve parameters')
        q, rem = divmod(n+1-trace, cofactor)
        require(rem == 0 and q > 2*isqrt(n)+1, 'insufficient prime order')
        require(q == child if child is not None else prime_leaf(q), 'unproved child prime')
        x, y = point
        a = a % n
        b = (y*y-x*x*x-a*x) % n
        require(gcd(4*a*a*a+27*b*b, n) == 1, 'singular curve at a prime divisor')
        Q = multiply(n, a, x % n, y % n, cofactor)
        require(Q is not None and multiply(n, a, *Q, q) is None, 'failed point-order check')
        child = n
    print(f'Verified n={original_n}, exponent={exponent}, {target.bit_length()} bits, {len(nodes)} elliptic steps')


if __name__ == '__main__':
    verify(int(argv[1]))
