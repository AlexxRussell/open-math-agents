# The exact value $c(6)=1/5$

Let $c(d)$ be the minimum in Vesselin Dimitrov’s question, over pairs of multiplicatively independent roots of degree-$d$ polynomials with coefficients in $\{-1,0,1\}$. The proof of $c(6)=1/5$ uses a quintic pair for the upper bound and a finite enumeration of degree-six polynomials for the lower bound. The [Python certificate](check_exact_six.py) uses only the standard library and exact integer arithmetic. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Upper bound

Set
$$
 f(X)=X^5-X^4+X^3-2X^2+X-1,\qquad
 h(X)=X^5-2X^4+2X^3-3X^2+2X-1.
$$
Take a real root $a\in(1,2)$ of $f$, which exists because $f(1)<0<f(2)$, and let $b=a^4-a$. Polynomial division gives $h(X^4-X)\equiv0\pmod{f(X)}$. Neither $f$ nor $h$ has a factor of degree one or two modulo 2, so both are irreducible by Gauss’s lemma. Consequently $\mathbb Q(a)=\mathbb Q(b)$ has degree five. The products
$$
 (X+1)f(X)=X^6-X^3-X^2-1,\qquad
 (X+1)h(X)=X^6-X^5-X^3-X^2+X-1
$$
are both signed polynomials of degree six.

The monic relations with constant term $-1$ make $a,b$ units in $\mathbb Z[a]$. The two ring maps $\mathbb Z[a]\to\mathbb F_{17}$ given by $a\mapsto 2,11$ send $(a,b)$ to $(2,14)$ and $(11,10)$, with quadratic characters $(+1,-1)$ and $(-1,-1)$. Since $-1$ is a square in $\mathbb F_{17}$, a relation $a^k b^\ell=\pm1$ forces $\ell$, then $k$, to be even. The square of $a^{k/2}b^{\ell/2}$ is positive because this unit is real and nonzero, hence the halved exponents satisfy another relation with right side $\pm1$. Iterating proves $k=\ell=0$. The pair therefore gives $c(6)\le5/(5\cdot5)=1/5$. The underlying field is the quintic field of discriminant 1777. [LMFDB field 5.1.1777.1](https://www.lmfdb.org/NumberField/5.1.1777.1)

## Lower bound

Write $K=\mathbb Q(a)$ and $L=\mathbb Q(b)$ for any admissible pair. The compositum degree is at least the larger of the two individual degrees, so the ratio is at least the reciprocal of the smaller one. The only case requiring a check is when both degrees are six and $K=L$. If both degrees are six and the fields differ, the compositum has degree a multiple of six and at least twelve.

A degree-six root has a monic irreducible signed polynomial of degree six with constant term $1$ or $-1$. Normalize under the transformations $a\mapsto-a$, $a\mapsto a^{-1}$, and their composition. These preserve the generated field and multiplicative independence. The certificate enumerates all $3^5\cdot2$ possible monic polynomials and keeps one representative per equivalence class. It tests reducibility by division by all possible monic factors of degrees one, two and three. To bound the factor coefficients, every root of a monic signed polynomial satisfies $|a|<2$: at modulus at least 2 the leading term exceeds the sum of the absolute values of all lower terms. Thus the coefficient of $X^{k-j}$ in a monic factor of degree $k\le3$ has absolute value less than $\binom{k}{j}2^j$ by the elementary symmetric formula, and the factor’s constant term is $1$ or $-1$. This leaves exactly 84 irreducible sextic classes.

For an irreducible monic polynomial $F$, let $N_p(F)$ be the number of roots of $F$ in $\mathbb F_p$ when $p$ does not divide its discriminant. Hensel’s lemma gives a bijection between these roots and the roots of $F$ in $\mathbb Q_p$. Indeed, each residue root is simple, and every $\mathbb Q_p$-root of a monic integral polynomial is $p$-adically integral. The same number therefore counts the embeddings of the generated field into $\mathbb Q_p$.

If two polynomials generate isomorphic fields, their discriminants differ by a rational square, since each polynomial discriminant is the field discriminant times the square of an index. The certificate verifies that every pair of distinct representatives whose discriminants have the same square class gives different $N_p$ for some $p<100$ not dividing either discriminant. Thus distinct representatives give nonisomorphic fields.

For a fixed representative, the automorphism group acts freely on the embeddings into $\mathbb Q_p$, by precomposition, so its order divides every positive $N_p(F)$. Of the 84 classes, two are cyclotomic and therefore cannot give a multiplicatively independent pair. For the other 82 the certificate computes the gcd of $N_p(F)$ over good primes $p<150$. In 62 cases it is one. In the remaining 20 cases it is two, and the certificate verifies that the representative is fixed by a sign, reciprocal or negative-reciprocal transformation. Each such symmetry induces a nonidentity automorphism of the degree-six field, since a sextic generator cannot satisfy $a=-a$, $a=a^{-1}$, or $a=-a^{-1}$. It follows that every automorphism sends a generator to one of $a,-a,a^{-1},-a^{-1}$.

If two degree-six roots generate the same field, normalize their polynomials to the common representative. Sending the first normalized root to the second gives an automorphism of that field. The preceding list makes the two roots multiplicatively dependent, which excludes this case. This proves the lower bound and hence $c(6)=1/5$.
