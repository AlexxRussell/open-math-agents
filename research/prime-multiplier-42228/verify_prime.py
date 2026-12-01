"""Verify a Lucas-chain certificate using integer arithmetic only."""
import argparse
from math import isqrt
from time import monotonic

def lucas_trace(n, seed, k):
    # V(k), V(k+1) for V(0)=2, V(1)=seed, V(j+2)=seed*V(j+1)-V(j).
    a, b = 2, seed
    for bit in bin(k)[2:]:
        c = (a*b - seed) % n
        if bit == '0':
            a, b = (a*a-2) % n, c
        else:
            a, b = c, (b*b-2) % n
    return a

def verify(p, e, seed):
    if p <= 2 or any(p % j == 0 for j in range(2, isqrt(p) + 1)):
        raise ValueError("The multiplier must be an odd prime")
    if e < 2:
        raise ValueError("The exponent must be at least two")
    n = (p << e)-1
    if n >= ((1 << e) - 1) ** 2:
        raise ValueError("The Lucas prime-divisor bound does not apply")
    u = lucas_trace(n, seed, p)
    for _ in range(e-2):
        u = (u*u-2) % n
    return u

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("multiplier",type=int)
    parser.add_argument("exponent",type=int)
    parser.add_argument("lucas_seed",type=int)
    a=parser.parse_args()
    t=monotonic()
    r=verify(a.multiplier, a.exponent, a.lucas_seed)
    if r:
        raise SystemExit("Nonzero final residue")
    print(f"Certified {a.multiplier} * 2^{a.exponent} - 1 prime in {monotonic()-t:.1f} seconds")
