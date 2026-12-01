# Field degrees for pairs of Littlewood roots

Alexander Russell · [@AlexxRussell](https://github.com/AlexxRussell)

A signed polynomial of degree eighteen has two multiplicatively independent roots generating one degree-fourteen field. This gives **$c(d)\le 1/14$ for every $d\ge 18$**. The exact minima through degree eighteen include $c(12)=1/10$ and $c(13)=c(14)=c(15)=c(16)=c(17)=1/12$, followed by $c(18)=1/14$. The question of a positive uniform lower bound remains open. [Original question by Vesselin Dimitrov](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

For each $d$, let $\mathcal R_d$ be the roots of degree-$d$ integer polynomials with coefficients in $\{-1,0,1\}$. The quantity $c(d)$ is the minimum of

$$
\frac{[\mathbb Q(a,b):\mathbb Q]}{[\mathbb Q(a):\mathbb Q][\mathbb Q(b):\mathbb Q]}
$$

over nonzero, multiplicatively independent $a,b\in\mathcal R_d$.

| Polynomial degree $d$ | Exact minimum $c(d)$ | Construction and lower bound |
|---:|---:|---|
| 3 | $2/3$ | [Cubic construction and lower bound](SmallDegrees.md#degree-three) |
| 4, 5 | $1/2$ | [Quartic construction and lower bound](SmallDegrees.md#degrees-four-and-five) |
| 6 | $1/5$ | [Quintic units and the sextic classification](ExactSix.md) |
| 7 | $1/6$ | [Sextic units and the septic classification](ExactDegreeSeven.md) |
| 8 | $1/8$ | [Two conjugate octic generators](ExactEight.md) |
| 9 | $1/8$ | [Classification of degree-nine fields](ExactNine.md) |
| 10 | $1/8$ | [Classification of degree-nine and degree-ten fields](ExactTen.md) |
| 11 | $1/8$ | [Classification of degree-nine through degree-eleven fields](ExactEleven.md) |
| 12 | $1/10$ | [Decic pair and classification of degree-eleven and degree-twelve fields](ExactTwelve.md) |
| 13 | $1/12$ | [Degree-twelve pair and classification of degree-thirteen fields](ExactThirteen.md) |
| 14 | $1/12$ | [Classification of degree-thirteen and degree-fourteen fields](ExactFourteen.md) |
| 15 | $1/12$ | [Classification of degree-thirteen through degree-fifteen fields](ExactFifteen.md) |
| 16 | $1/12$ | [Classification of degree-thirteen through degree-sixteen fields](degree16/ExactSixteen.md) |
| 17 | $1/12$ | [Corrected classification, including both source parities](degree17/ExactSeventeen.md) |
| 18 | $1/14$ | [Exhaustive field comparison](degree18/ExactEighteen.md) |

For $d=1,2$ the admissible set is empty. Linear nonzero roots are $\pm1$. A signed quadratic with nonzero constant term has either roots of unity or roots in $\mathbb Q(\sqrt5)$, whose unit rank is one.

If both individual degrees are at most $d$, a ratio strictly below $2/d$ forces both fields to coincide with their compositum, and their common degree exceeds $d/2$. The equivalence follows from the tower law and is checked in Lean. [Field-degree criterion](DegreeGap.lean)

For the degree-eight example, take a real root $a$ of $X^8-X^7-X^6+X^5+X^3+X^2-1$ in $(0.74,0.75)$. The rational polynomial $g(X)=(-X^6+2X^4-X^3-X^2-X-1)/2$ exchanges $a$ with a second real root. The two roots have different absolute values, and their product has absolute value strictly between 0 and 1. Applying the field involution to a proposed multiplicative relation forces both exponents to vanish. [Exact arithmetic certificate](check_octic.py)

The exact minimum in degree eight is also formalized in Lean. The [general lower bound](GeneralLowerBound.lean) and the [octic construction](LittlewoodBoundEight.lean) together prove that $1/8$ is the least member of the ratio set. The Lean definition allows each root its own signed polynomial. [Formal proof of the minimum](SharpDegreeEight.lean)

The same ratio occurs for independent roots of an irreducible signed polynomial in **every degree divisible by eight**. For every positive integer $n$, the octic $F$ above gives an irreducible $F(X^n)$ of degree $8n$. Two roots have individual degrees $8n$ and joint degree $8n^2$. More generally, the proof computes the joint degree for any two positive exponents. [All exponents for the octic](RadicalLifts.md) · [Sufficiently large prime exponents for a general pair of units](PrimeRadicals.md)

For any fixed pair of independent algebraic numbers, taking arbitrary positive roots in each coordinate produces only finitely many field-degree ratios. The same conclusion holds for signed bases of bounded algebraic degree, even when the two exponents grow independently. [Proof from the bounded Kummer index theorem](FixedRadicalRatios.md)

With Lean 4.33.1 and the project's pinned Mathlib on `LEAN_PATH`, run these commands from this directory to check the combined theorem.

```sh
export LEAN_PATH="$(pwd):$LEAN_PATH"
lean -o GeneralLowerBound.olean GeneralLowerBound.lean
lean -o LittlewoodBoundEight.olean LittlewoodBoundEight.lean
lean SharpDegreeEight.lean
```

## Other checked witnesses

| Common field degree | Polynomial degree | Mathematical proof | Verification |
|---:|---|---|---|
| 4 | $d\geq6$ | [Quartic construction](Quartic.md) | [LittlewoodBound.lean](LittlewoodBound.lean) |
| 5 | $d\geq7$ | [Quintic construction](Quintic.md) | [LittlewoodBoundFive.lean](LittlewoodBoundFive.lean) |
| 6 | $d\geq7$ | [Sextic construction](SexticSeptic.md#a-sextic-pair-in-degree-seven) | [LittlewoodBoundSix.lean](LittlewoodBoundSix.lean) |
| 7 | $d\geq12$ | [Septic construction](SexticSeptic.md#a-septic-pair-in-degree-twelve) | [LittlewoodBoundSeven.lean](LittlewoodBoundSeven.lean) |
| 9 | $d\geq17$ | [Nonic construction](NonicPair.md) | [Exact arithmetic](check_nonic_pair.py) |
| 10 | $d\geq12$ | [Decic construction](ExactTwelve.md) | [LittlewoodBoundTen.lean](LittlewoodBoundTen.lean) |
| 12 | $d\geq13$ | [Conjugate degree-twelve units](ExactThirteen.md) | [LittlewoodBoundTwelve.lean](LittlewoodBoundTwelve.lean) |
| 12 | $d\geq17$ | [Units with different minimal polynomials](DegreeTwelvePair.md) | [Exact arithmetic](check_degree_twelve_pair.py) |
| 14 | $d\geq18$ | [Degree-fourteen pair in degree eighteen](EighteenWitness.md) | [Lean witness and bound](LittlewoodBoundAtEighteen.lean) |
| 14 | $d\geq19$ | [Degree-fourteen pair](DegreeFourteenPair.md) | [Lean witness](LittlewoodBoundFourteen.lean) |

The linked arithmetic certificates run with the Python 3 standard library. The Lean witnesses were checked with Lean 4.33.1 and the project's pinned Mathlib.

## Restrictions on possible examples in unbounded degree

Jensen's formula limits how many roots of a signed polynomial can have modulus larger than a fixed $R>1$, regardless of its degree. Two consequences rule out unbounded orders for root-of-unity twists of a fixed non-torsion unit and bound the field-degree ratio away from zero for a family of common radicals constructed from two fixed independent units. [Proofs of the two obstructions](Twists.md)

An estimate for the height of a signed root depends only on its algebraic degree. Combined with the Amoroso–David product-height theorem, it proves there are only finitely many independent signed-root pairs generating the same field. It also gives finiteness when the two relative degrees in the joint field are both bounded. [Height inequality and finiteness proof](SignedFactorHeight.md)

When the Galois group of the larger-degree generator acts doubly transitively, unequal degrees give ratio one. With equal degrees and a triply transitive action, the only possibilities are $1/r$, $1-1/r$ and $1$. Only finitely many independent signed-root pairs can give the first value. This proves a uniform positive bound for the triply transitive class. [Galois action and incidence proof](GaloisActions.md) · [Lean subset-counting lemma](SubsetOrbit.lean)

A bounded-index intermediate field with a triply transitive action on its embeddings also gives a uniform positive lower bound. For reciprocal generators of degree $2t$ with the full signed permutation action on inverse pairs, the ratio is at least $1-1/t$ outside a finite set. [Intermediate fields and inverse pairs](TowerActions.md)
