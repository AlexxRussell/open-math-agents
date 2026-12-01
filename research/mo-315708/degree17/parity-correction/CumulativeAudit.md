# Completion of the degree-seventeen enumeration

The value $c(17)=1/12$ is unchanged. The original degree-thirteen search
omitted some factors because the quartic cofactor lookup table only
included even values of the source polynomial at $1$ and $-1$. The
corrected table includes both parities. The completed check adds 39,593
candidate representatives, of which 36,379 are irreducible. There are
twelve additional pairs surviving the field invariants. Every one has a
checked signed-square relation.

## The omitted sources

The source evaluations at $1$ and $-1$ have the same parity, since
$1\equiv -1\pmod2$. A signed polynomial may have an odd number of
nonzero coefficients, so both evaluations can be odd. For instance, put

$$
f=X^{13}-2X^{12}+X^{10}-X^9+2X^8-2X^7-X^4+2X^3-2X+1.
$$

Then $P=(X^4+X^3+X^2+X+1)f$ is signed and has $P(1)=-5$
and $P(-1)=3$. The remainder check proves that $f$ modulo $2$ has
degree thirteen and divides $X^{2^{13}}-X$, with neither $0$ nor
$1$ as a root. Every irreducible factor of $X^{2^{13}}-X$ over
$\mathbb F_2$ has degree dividing thirteen, so $f$ is irreducible.
The same script recovers every possible cofactor of degree at most
four from the leading signed coefficients of its product with $f$
and its constant coefficient $\pm1$. It finds only $P$. Thus the
representative really was absent from the old scan. [Explicit example check](check_omitted.py)

## Corrected checks

The corrected generator retains exactly the possible pairs of
evaluation parities and applies the same cofactor bounds and monic
division. The `13-odd` mode considers the omitted quartic sources.
The `13` mode generates the corrected candidate set across source
degrees thirteen to seventeen. [Generator](../generate.cpp)

There are $3^{16}-1$ monic degree-seventeen signed sources with nonzero
constant and odd evaluations. The leading and constant coefficients
contribute zero modulo two. Among the sixteen free ternary entries, the
difference between the counts with even and odd support is
$(1-2)^{16}=1$. The sign and inverse transformations preserve evaluation
parity. Normalized sign change and sign change followed by inversion
flip the constant term in odd degree. If inversion fixes a monic
polynomial of odd degree with constant $\pm1$, it has a root at $-1$
or $1$. Thus the odd sources have orbits of size four, and the corrected
mode scans exactly 10,761,680 such orbits.

The odd sources produce 66,024 distinct canonical candidate quotients.
The union with the 649,457 originally enumerated candidates has 689,050
distinct representatives. There are 563,142 previously certified
degree-thirteen irreducibles, comprising 495,985 cumulative records
from the degree-sixteen computation and 67,157 fresh records from
the original degree-seventeen computation. The checker confirms that
the two recorded sets are disjoint and verifies every partition key
from its discriminant again. Of the odd-source candidates, 42,471 were
not already certified irreducible. Exact PARI irreducibility tests on
those rows give 36,379 additional irreducibles. The remaining 6,092
rows include 2,878 previously enumerated reducibles. The complete
degree-seventeen source range therefore yields 599,521 irreducible
degree-thirteen representatives, of which 103,536 are fresh relative
to degree sixteen.

The comparison checks every fresh-odd pair with each previously
certified representative and every pair within the fresh-odd set.
The rational discriminant square class and common good-prime root
counts are necessary conditions for isomorphic fields. All twelve
surviving pairs consist of one fresh-odd and one previously certified
representative. Exact integer polynomial remainders give a signed
square or signed inverse square in every pair. Combined with the
original twenty fresh comparisons, the corrected degree-thirteen row
has 32 surviving comparisons across all fresh sources, each excluded
by these identities. [Comparison checker](audit13.py)

For degree thirteen, every field on the list has trivial automorphism
group. A nontrivial automorphism group would make this prime-degree
field Galois. Its odd degree supplies a real embedding, so the field
would be totally real. The thirteen squared generator conjugates sum
to at least thirteen by the arithmetic-geometric mean inequality and
constant coefficient $\pm1$. The source cofactor has degree at most four.
If it contains one nonreal pair, its contribution to the second Newton
sum is greater than $-8$, since each root has modulus below two. If it
contains two nonreal pairs, their squared moduli $u,v$ lie in
$(1/4,4)$ with $uv=1$, so their total contribution is greater than
$-2(4+1/4)$. Real cofactor roots contribute nonnegative squares. In
all cases this contradicts the signed source bound $a_1^2-2a_2\leq3$.
Thus a root produced by a signed-square identity is the only root of
its minimal polynomial in the common field. This rules out independent
generators even when the chosen roots were not the ones initially
exhibited. The cases at algebraic degrees fourteen through seventeen
are unchanged.

## Reproduction

Run these commands from the parent `degree17` directory, after completing
the degree-sixteen computation. The optional original-stream run
reuses the existing `shards-13` checkpoints. It preserves the corrected
`shards-13-complete` outputs. The mode produces the same candidate
stream as the original generator, including its order and formatting.

    c++ -std=c++17 -O3 -Wall -Wextra -o generate generate.cpp
    python3 check_seventeen.py 13 --legacy-even > screen13.log
    python3 check_extra.py 13 --legacy-even
    ./generate 13-odd > odd-candidates.txt
    python3 parity-correction/check_omitted.py
    python3 parity-correction/audit13.py ../degree16 .

Substitute the degree-sixteen output directory for `../degree16` if it
is elsewhere. The parity checker reuses its own GP batches only when
their input digest matches. Set the GP executable with `LTS_PARI_GP`
or pass `--gp` to the parity checker. [Arithmetic receipt](odd-audit-final.txt)

Check the full candidate union with

    ./generate 13-original > original-13.txt
    ./generate 13 > corrected-13.txt
    python3 parity-correction/check_union.py

## Scope of the cumulative-comparison audit

The degree-sixteen field partitions include both inherited and fresh
irreducibles. The degree-seventeen comparison therefore used all of
its previous irreducibles. Earlier source degrees require only
cofactors of degree at most three in the respective critical ranges
and have no corresponding parity omission.

The degree-seventeen partition files contain only fresh irreducibles.
A degree-eighteen comparison in algebraic degrees fifteen or sixteen
must load both the cumulative degree-sixteen and the fresh
degree-seventeen partitions. The degree-seventeen and degree-eighteen
algebraic cases have no missing older partitions. This issue concerns
the pending exact lower-bound computation at degree eighteen. The
explicit degree-fourteen witness for $c(18)\leq1/14$ is independent of
both enumeration repairs.
