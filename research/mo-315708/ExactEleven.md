# The exact minimum in degree eleven

The degree-ratio minimum in Vesselin Dimitrov’s question is **$c(11)=1/8$**. The signed octic supplies the upper bound after multiplication by $X^3$. If either individual field degree is at most eight, the ratio is at least $1/8$. The remaining individual degrees $9,10,11$ are pairwise coprime, so two different degrees give ratio one. Equal degrees $r$ with different fields give ratio at least $2/r>1/8$. The finite check therefore only needs to exclude two independent generators of a common field of degree nine, ten, or eleven. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Octic construction](ExactEight.md)

## The finite enumeration

Normalize the signed polynomial to be monic and remove its factors of $X$. The degree-eleven minimal polynomials are the irreducible signed polynomials of degree eleven with constant term $\pm1$. Degree-ten minimal polynomials either come from signed polynomials of degree ten or are quotients of signed degree-eleven polynomials by $X\pm1$. For degree nine, include the degree-nine and degree-ten sources from the previous check and the quotients of signed degree-eleven polynomials by monic quadratics $X^2+tX+c$ with $|t|<4$ and $c=\pm1$. The constant terms follow from Gauss’s lemma. The bound on $t$ follows because all roots of the original signed polynomial have modulus less than two, and $-t$ is a sum of two roots.

As before, keep one representative for negation and inversion, and test reducibility using integer polynomial division. The inverse of a root is a root of the monic reciprocal of the signed source polynomial, whose nonzero constant term is $\pm1$. Thus all conjugates of each chosen representative also have modulus less than two. A proper factor of degree at most five exists whenever a polynomial of degree at most eleven is reducible. Thus the same degree-five factor enumeration suffices, including the bounds from evaluating at $1$, $-1$, and $2$. [Factor tests](ExactTen.md#the-finite-enumeration)

| Field degree | Representatives | Irreducible representatives | Pairs with square relations | Pairs with cube relations |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 7,727 | 4,512 | 21 | 0 |
| 10 | 16,316 | 10,411 | 11 | 3 |
| 11 | 29,646 | 20,396 | 3 | 0 |

For each representative, count its roots modulo the primes below $170$ that do not divide its discriminant. These count embeddings of the corresponding field into $\mathbb Q_p$ by Hensel’s lemma. As in degree ten, equality of the counts at common good primes and equality of the rational square classes of the discriminants are necessary for two polynomials to give isomorphic fields. The certificate groups discriminants using the parity of their valuations and the square classes of their unit parts at small primes before checking the full integer square condition. These preliminary invariants agree whenever the ratio of the discriminants is a rational square. [Field invariant checks](ExactTen.md#comparing-generators)

## Comparing roots in a common field

The automorphism group of each field acts freely on its complex and $p$-adic embeddings, so its order divides the gcd of the degree and the good-prime root counts. The certificate finds trivial automorphism groups in degrees nine and eleven. For degree ten, the sign and reciprocal transformations exhaust the automorphisms except for the two cases from the degree-ten check and one new case. In the two previous cases, the roots are roots of unity or the nontrivial automorphism preserves the cube of a generator.

For the new case the bound on the automorphism group order is two. The polynomial and the image of its root under the nontrivial automorphism are given by
$$
\begin{aligned}
F(X)&=X^{10}-X^9-X^7+2X^6-X^5+2X^4-2X^3+X^2-X+1,\\
G(X)&=-X^9+X^8+X^6-X^5+X^4-2X^3+X^2-X+1.
\end{aligned}
$$
The certificate verifies $F(G(X))\equiv0\pmod F$ and $G(X)^3\equiv \pm X^3\pmod F$. The distinct roots $a$ and $G(a)$ thus satisfy a multiplicative relation.

For distinct representatives $f,g$ that survive the field-invariant checks, the numbers in the last two columns describe the exact modular identities verified by the certificate. Up to exchanging the polynomials, it finds a root $v$ of $f$ in $\mathbb Q[b]$, where $b$ is a root of $g$, with either $v=\pm b^{\pm2}$ or $v^3=\pm b^{\pm3}$. Any other root of $f$ in this same field is obtained from $v$ by a field automorphism. The automorphism classification ensures that every admissible image of $b$ is multiplicatively dependent with $b$, so applying the automorphism to the square or cube relation still gives a multiplicative dependence with $b$. This excludes independent generators in all the remaining cases and proves $c(11)=1/8$.

Run the certificate with the Python standard library from the directory containing the three checks.

    python3 check_exact_eleven.py

[Degree-eleven certificate](check_exact_eleven.py) · [Degree-nine routines](check_exact_nine.py) · [Degree-ten routines](check_exact_ten.py)
