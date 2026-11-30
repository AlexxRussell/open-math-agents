# The exact minimum in degree seven

For the pairs in Dimitrov’s question, **$c(7)=1/6$**. The upper bound comes from two independent sextic units satisfying the same signed polynomial $X^7+X^5-X+1$. The lower bound follows from a finite classification of the possible degree-seven fields. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Sextic construction](SexticSeptic.md#a-sextic-pair-in-degree-seven)

## What a smaller ratio would require

Let $r=[\mathbb Q(\alpha):\mathbb Q]$, $s=[\mathbb Q(\beta):\mathbb Q]$, and $t=[\mathbb Q(\alpha,\beta):\mathbb Q]$. We have $r,s\le7$, and the tower law makes $t$ a multiple of both $r$ and $s$. In particular $t/(rs)\ge 1/\min(r,s)$. A ratio below $1/6$ would require $r=s=7$ and $t<49/6$. The only possible multiple of seven is $t=7$, so both elements would generate the very same field $K$.

A root of algebraic degree seven appearing in a signed polynomial of degree seven has that polynomial as its minimal polynomial after normalizing the leading sign. Its constant term must be $1$ or $-1$. Replacing a root $z$ by $-z$, $z^{-1}$ or $-z^{-1}$ preserves its generated field. On the polynomials these operations give sign substitution and reciprocation, followed by monic normalization.

## An exhaustive calculation

There are $2\cdot3^6=1458$ monic signed septics with nonzero constant term. The two operations above partition them into 378 orbits, of which 229 are irreducible. Their 229 polynomial discriminants are all nonsquares and are pairwise distinct modulo rational squares. The accompanying script verifies these facts with integer arithmetic. Run it with Python 3 in its default mode. [Reproducible calculation](check_degree_seven.py)

Here is why the factor test in the script is exhaustive. All roots of a monic signed polynomial have modulus less than 2, by comparison of the leading term with the geometric sum of the smaller powers. A reducible monic integral septic has a monic integral factor of degree $k\le3$ by Gauss’s lemma, with constant term $\pm1$. The absolute value of the coefficient of $X^{k-j}$ in that factor is at most $\binom{k}{j}2^j$, by the elementary symmetric polynomial formula. The script tests all factors within these bounds by exact division. It then computes each discriminant as a signed Sylvester determinant. A pair of nonzero integer discriminants $D,E$ has the same rational square class exactly when $DE$ is a nonnegative integer square. The script tests all 26,106 distinct pairs.

## Why discriminants settle the field question

Two power bases of the same number field have discriminants differing by the square of a nonzero rational change-of-basis determinant. If two of the degree-seven roots generate the same field, their normalized polynomials therefore have representatives with the same discriminant square class. The calculation forces those representatives to be the same polynomial.

Finally, $K$ has no nonidentity automorphism. For a degree-seven number field, the order of its automorphism group divides seven by the fixed-field theorem. If the group had order seven, $K/\mathbb Q$ would be cyclic Galois. Its Galois group would act by even permutations on the seven roots, making their Vandermonde product rational and its square, the polynomial discriminant, a rational square. The computation rules this out.

Thus the two roots, after applying the listed sign and inversion operations, would be roots of the same irreducible polynomial in $K$. The isomorphism sending one generator to the other would be an automorphism of $K$, so the normalized roots must coincide. This makes the original roots multiplicatively dependent, including when a minus sign requires squaring the relation. Hence every admissible ratio is at least $1/6$, and the sextic example attains it.
