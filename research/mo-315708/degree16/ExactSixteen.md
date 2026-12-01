# The exact minimum in degree sixteen

The minimum in Vesselin Dimitrov’s question is **$c(16)=1/12$**. The degree-thirteen witness gives the upper bound after multiplying its signed polynomial by $X^3$. If the smaller individual field degree is at most twelve, the ratio is at least $1/12$. Unequal individual degrees in $\{13,14,15,16\}$ have gcd at most two, so their ratio is at least $1/2$ by the tower law. Equal degrees $r$ with different generated fields give a ratio at least $2/r\ge1/8$. It remains to exclude independent generators of a common field of degree thirteen through sixteen. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Degree-thirteen witness](../ExactThirteen.md)

## Candidate polynomials

Normalize a signed source to be monic and remove its factors of $X$. A minimal polynomial of degree at least thirteen divides the resulting source with a monic integer cofactor of degree at most three. Both factors have constant term $\pm1$. Each root of the source has modulus less than two by the leading-term estimate. Thus a linear cofactor is $X\pm1$, and quadratic and cubic cofactors respectively have the forms
$$
X^2+tX+c,\quad |t|<4,\qquad
X^3+tX^2+sX+c,\quad |t|<6,\quad |s|<12,
$$
where $c=\pm1$. These bounds follow from the first and second elementary symmetric sums of the cofactor roots.

The generator enumerates signed sources of degrees thirteen through sixteen up to negation and inversion, then obtains the allowable quotients by exact monic division. Normalizing the source before division preserves the set of possible normalized quotients because both operations transform the full factorization. Quotients with a linear factor at $1$ or $-1$ are discarded. When an irreducible quotient is possible, its cofactor must vanish at $1$ or $-1$ whenever the source vanishes there. Otherwise the cofactor’s value must divide the source’s nonzero value. These necessary conditions, and divisibility of the evaluations at $\pm2$ for the cubic case, prune the divisions. [Degree-fifteen enumeration](../ExactFifteen.md#candidate-polynomials)

The degree-fifteen computation already excludes any pair of old representatives in a common field. The certificate checks the degree-fifteen candidate batches against their saved digests and reuses their verified irreducibility and discriminant records. It checks all other candidates with exact PARI arithmetic.

| Field degree | Candidate representatives | Irreducible representatives | Fresh irreducible representatives | Fresh pairs surviving the field invariants |
| ---: | ---: | ---: | ---: | ---: |
| 13 | 565,981 | 495,985 | 80,970 | 26 |
| 14 | 1,421,450 | 1,263,754 | 352,940 | 63 |
| 15 | 3,040,607 | 2,760,075 | 1,001,952 | 44 |
| 16 | 5,728,867 | 5,344,377 | 5,344,377 | 29 |

The degree-sixteen candidate count is independently obtained by Burnside’s lemma. For the identity and the three sign and reciprocal transformations, the respective fixed counts after the linear-factor test are $22,898,043$, $3,715$, $5,961$, and $7,749$. Their sum divided by four is $5,728,867$.

## Automorphisms

A degree-thirteen field on the list has trivial automorphism group. A nontrivial group would have order thirteen and make the field Galois. Its odd degree supplies a real embedding, so the thirteen conjugates of a generator would all be real. Their sum of squares would be at least thirteen by AM–GM and their product of modulus one. The signed source has at most three other roots, at most two of which are nonreal. The real roots contribute nonnegative squares and the nonreal pair contributes more than $-8$, since both roots have modulus less than two. This contradicts Newton’s upper bound $3$ on the source’s sum of squares.

For the fresh degree-fourteen and degree-fifteen representatives, the gcd of the degree and the root counts at primes good for the polynomial bounds the automorphism group order by the number of sign and reciprocal symmetries. This uses the free action of field automorphisms on its complex and $p$-adic embeddings. Hensel’s lemma identifies a good-prime root count with the number of $p$-adic embeddings. The symmetries already give dependent images.

In degree sixteen, the same bound can use any prime at which all residue roots of the polynomial are simple, since Hensel’s lemma then gives the same bijection, even if a repeated factor of higher degree occurs modulo the prime. The independent C++ sieve uses primes up to $137$ and leaves $623$ polynomials whose upper bound exceeds the number of sign and reciprocal symmetries. Exactly nine are irreducible. Five of those have roots of unity, as checked by division into $X^m-1$. Three ordinary cases have bounds equal to their symmetry counts after also using the primes $2$, $157$, and $163$. The remaining polynomial is
$$
f(X)=X^{16}-X^{15}+X^{14}+X^8+X^7+1.
$$
Modulo $19$ it has two simple roots and automorphism bound two. The certificate checks that its nontrivial automorphism maps a generator to $g(a)$, where
$$
g(X)=\frac{X^{15}+X^{13}+X^{12}+X^{11}+X^{10}-X^9+X^8+X^6+
  X^5+X^4+X^3+X^2-X-1}{2}.
$$
It verifies $f(g(X))\equiv0$ and $g(X)^3\equiv X^3$ modulo $f$. This leaves no independent roots from a single representative.

## Comparing distinct representatives

The discriminant square classes and root counts at primes below $170$ good for both polynomials give necessary conditions for isomorphic fields. They leave only the pairs in the table. Exact signed-square or signed inverse-square identities account for all $26$ degree-thirteen pairs, $43$ degree-fourteen pairs, all $44$ degree-fifteen pairs and $28$ degree-sixteen pairs. The other degree-sixteen pair consists of $X^{16}-X^8+1$ and $X^{16}+1$, whose roots are torsion. The remaining twenty degree-fourteen pairs have explicit rational polynomial images in the arithmetic data. The independent Python verifier checks the root identities and a multiplicative power relation for each image.

If two normalized roots of distinct representatives belong to the same field, the exhibited root can be sent to the chosen root of its polynomial by an automorphism of that field. The automorphism checks show that applying it preserves the multiplicative dependence. This excludes every remaining case and proves $c(16)=1/12$.

## Reproduction

The computation uses a C++17 compiler, Python 3 and PARI/GP. First run the [degree-fifteen computation](../ExactFifteen.md#reproduction) in the parent directory. Its executable and checkpoint directories supply the previous candidate records, and its Python modules are shared with this computation. Run the commands below from this degree-sixteen directory. Set `LTS_PREVIOUS_FIFTEEN` to override the parent checkpoint location and `LTS_PARI_GP` to select the GP executable if needed.

    export PYTHONPATH=".."
    c++ -std=c++17 -O3 -o generate generate.cpp
    c++ -std=c++17 -O3 -o automorphism_sieve automorphism_sieve.cpp
    ./generate 16 | ./automorphism_sieve > own16-replay.txt
    nice -n 15 python3 check_sixteen.py 13 > screen13.log
    nice -n 15 python3 check_sixteen.py 14 > screen14.log
    nice -n 15 python3 check_sixteen.py 15 > screen15.log
    nice -n 15 python3 check_sixteen.py 16 > screen16.log
    python3 check_sixteen_relations.py

Completed irreducibility batches are saved so the same command can resume an interrupted stage. For an independent run use a fresh directory for this stage.

[Source enumerator](generate.cpp) · [Automorphism sieve](automorphism_sieve.cpp) · [Exact field screen](check_sixteen.py) · [Independent identity checks](check_sixteen_relations.py) · [Arithmetic data](extra-relations.json)
