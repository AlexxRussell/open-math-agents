# Field degrees for pairs of Littlewood roots

**The exact minimum at degree seven is $c(7)=1/6$.** The lower bound follows from an exhaustive integer-arithmetic classification of the 229 irreducible signed septics up to sign substitution and reciprocation. The upper bound is attained by two independent roots of the same polynomial $X^7+X^5-X+1$. [Proof of the exact value](ExactDegreeSeven.md) · [Reproduce the classification](check_degree_seven.py)

For every $d\ge 12$, two multiplicatively independent roots of signed polynomials of degree $d$ can generate the same number field of degree seven. This gives $c(d)\le 1/7$ in Vesselin Dimitrov’s question. Whether a positive lower bound holds uniformly in $d$ remains open. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

| Degree of the signed polynomials | Degree of the common field | Upper bound on $c(d)$ | Proof |
|---|---:|---:|---|
| $d\ge 6$ | 4 | $1/4$ | [Derivation](Quartic.md) · [Lean](LittlewoodBound.lean) |
| $d\ge 7$ | 5 | $1/5$ | [Derivation](Quintic.md) · [Lean](LittlewoodBoundFive.lean) |
| $d\ge 7$ | 6 | $1/6$ | [Derivation](SexticSeptic.md#a-sextic-pair-in-degree-seven) · [Lean](LittlewoodBoundSix.lean) |
| $d\ge 12$ | 7 | $1/7$ | [Derivation](SexticSeptic.md#a-septic-pair-in-degree-twelve) · [Lean](LittlewoodBoundSeven.lean) |

In the degree-seven field, take a real root $a$ of $X^7-X^6+2X^4-2X^3+2X-1$ and put $b=a^3+1$. Signed polynomials of degrees 9 and 12 vanish at $a$ and $b$, respectively. Two evaluations modulo 29 certify multiplicative independence. Padding the signed polynomials by monomials gives witnesses at every larger degree. The ratio is $7/(7\cdot7)$. The field and its units appear in LMFDB. [LMFDB field 7.1.193327.1](https://www.lmfdb.org/NumberField/7.1.193327.1)

The arithmetic certificates run with Python 3 and its standard library. [Quintic certificate](check_quintic.py) · [Sextic and septic certificate](check_sextic_septic.py)
