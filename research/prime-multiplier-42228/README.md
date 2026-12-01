# The least prime multiplier at exponent 42,228

OEIS A179289 and A187467 both minimize the index of a prime multiplier. In A179289 the first
allowed multiplier is 2. A187467 starts at 3. The search at exponent 42228
therefore differs only in the first row, where 23 divides 2·2^42228−1.
The exact one-based value in both sequences is **45,601**. Equivalently,
**A126715(42228) = 553649**. The published A126715 table covers exponents
through 10,000. All 45,600 lower multipliers have compositeness certificates below.
[OEIS A126715](https://oeis.org/A126715)

## Upper bound

Prime number 45,601 is 553649. Put N = 553649·2^42228−1, which has 12,718
decimal digits. The Lucas sequence with V(0)=2, V(1)=3 and
V(j+2)=3V(j+1)−V(j) gives the starting residue V(553649) modulo N.
After 42,226 replacements y ↦ y²−2 modulo N the residue is zero.

To see why this proves primality, consider any prime divisor q of N. It is
odd. In an algebraic closure of the field with q elements, take a root z of
X²−V(553649)X+1. The other root is z⁻¹. After j replacements the residue
is z^(2^j)+z^(−2^j). The final zero therefore gives z exact multiplicative
order 2^42228. Frobenius either fixes z or exchanges it with z⁻¹, so that
2^42228 divides either q−1 or q+1. As (2^42228−1)²>N, N has no prime
divisor at most its square root. This upper witness had already been
certified by @i-kacba for the related sequence in November 2026.
[Earlier Lean certificate](https://github.com/lefttosolve2/open-math-agents/pull/149813)

## Lower bound

The table contains 43,693 proper-divisor rows and 1,907 base-2 Fermat rows.
Its uncompressed SHA-256 is
`643f22035071079ca2fefbb24fc55240810762eb2a68b104d1cf08e7fa6f203a`.

Each row of `lower-witnesses.txt` contains a one-based index, a prime
multiplier p, a witness type and its integer parameter. The verifier compares
all 45,600 rows with an independent sieve and checks the index of 553649.
Write n = p·2^42228−1.

- A `factor d` row proves 1<d<n and d divides n.
- A `fermat a` row proves that a^(n+1) modulo n differs from a². For prime n,
  Fermat's theorem gives a^n ≡ a modulo n for every integer a, hence
  a^(n+1) ≡ a² modulo n. Each failed equality therefore proves compositeness.

## Lean proof of nonzeroness

The stock project checker accepted the enclosed `oeis-a179289.lean` against
the registered A179289 statement (Git blob `46b3a58a5bd6cef565af17669d0b6e722abc221d`).
To replay, copy it to `proofs/oeis-a179289.lean` in a prepared Left to Solve
checkout and run `tools/check.sh proofs/oeis-a179289.lean`. The formal proof
establishes nonzeroness. The minimum also uses the exhaustive arithmetic
certificate below.

## Replay

The upper witness uses only Python's standard library.

```sh
python3 verify_prime.py 553649 42228 3
```

The default lower-witness verifier uses the system GMP library through
Python's standard `ctypes` module. GMP supplies general modular exponentiation.
The included C generator uses a separate reduction specialized to the shape of n. For a fully
standard-library replay, add `--stdlib`. Individual machines may share the
Fermat checks using distinct zero-based `--shard` indices and one common
`--shards` count.

```sh
python3 verify_minimum.py lower-witnesses.txt.gz --workers 3
```

To regenerate the certificate with a C compiler and GMP development headers,
run `cc -O3 -pthread certify_minimum.c -lgmp -o certify_minimum` and
`./certify_minimum 3 > regenerated.txt`. The table digest is given above.

Original definitions and historical comments appear in
[OEIS A179289](https://oeis.org/A179289) and
[OEIS A187467](https://oeis.org/A187467).
