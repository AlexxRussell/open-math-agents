# The exact minimum in degree thirteen

The minimum in Vesselin Dimitrov’s question is **$c(13)=1/12$**. Two independent roots of a signed degree-thirteen polynomial generate the same degree-twelve field. The lower bound excludes independent generators of a common degree-thirteen field. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## A pair in a degree-twelve field

Set
$$
\begin{aligned}
f(X)&=X^{12}-2X^{11}+3X^{10}-3X^9+2X^8-2X^7+2X^6-3X^5+2X^4-X^3+X^2+1,\\
g(X)&=X^{11}-2X^{10}+2X^9-X^8+X^5-2X^4+X^3 .
\end{aligned}
$$
The reduction of $f$ modulo $3$ is irreducible. The certificate checks that the gcd with $X^{3^j}-X$ is one for $j=1,\ldots,6$, excluding all irreducible factors of degree at most six. It also verifies
$$
f(g(X))\equiv0\pmod f,\qquad g(g(X))\equiv X\pmod f .
$$
For a root $a$ of $f$, put $b=g(a)$. Both generate the same field $K$ of degree twelve, and the identities give an involution exchanging the two. Their common signed polynomial is
$$
(X+1)f(X)=X^{13}-X^{12}+X^{11}-X^9-X^6-X^5+X^4+X^2+X+1 .
$$

Modulo $17$ the root $2$ of $f$ is simple, with $f'(2)\equiv16$ and $g(2)\equiv11$. Hensel’s lemma gives an embedding $K\hookrightarrow\mathbb Q_{17}$ in which $a,b$ reduce to $2,11$. Their quadratic characters are $1,-1$, respectively. Every root of unity in $K$ has order whose power-of-two part divides eight, since $\mathbb Q(\zeta_{16})$ has degree eight and cannot be a subfield of a degree-twelve field. Its reduction in $\mathbb F_{17}^\times$ therefore has order dividing eight, so has quadratic character $1$. The images of both $ab$ and $a/b$ have quadratic character $-1$, proving that both are nontorsion.

If $a^k=b^\ell$, the involution gives $b^k=a^\ell$ and hence $(ab)^{k-\ell}=1$. It follows that $k=\ell$, and then $(a/b)^k=1$ forces $k=\ell=0$. The ratio is $12/(12\cdot12)=1/12$. Multiplying the signed polynomial by $X^{d-13}$ gives the same upper bound in every degree $d\ge13$.

## Excluding a common degree-thirteen field

The joint field degree is at least the larger individual degree, so the ratio is at least $1/12$ when the smaller individual degree is at most twelve. If both degrees are thirteen and the fields are distinct, the joint degree is at least twenty-six, giving ratio at least $2/13$. Only a common degree-thirteen field can give a smaller ratio.

A root of degree thirteen in this problem has a signed monic irreducible minimal polynomial of degree thirteen and constant term $\pm1$. Its automorphism group has order dividing thirteen, by the free action on its complex embeddings, and the field has a real embedding because its degree is odd. If the automorphism group had order thirteen, the field would be Galois and all the roots would be real. However, for any signed monic polynomial with roots $a_1,\ldots,a_{13}$, the sum of their squares is $c_1^2-2c_2\le3$, where $c_1,c_2$ are the leading two coefficients after the monic term. If all the roots were real, AM–GM and $\left|\prod_i a_i\right|=1$ would give $\sum_i a_i^2\ge13$. Thus every automorphism group is trivial.

The certificate enumerates the signed degree-thirteen polynomials up to negating and inverting a root. Every reducible polynomial has a factor of degree at most six, so the same exact integer factor test from degree twelve applies. The certificate finds 266,085 representatives, of which 189,719 are irreducible. [Exact factor tests](ExactTwelve.md#exact-factor-enumeration)

If two representatives give isomorphic fields, their polynomial discriminants have the same rational square class and they have equal root counts modulo each prime good for both. These counts equal the numbers of embeddings into $\mathbb Q_p$ by Hensel’s lemma. The certificate tests the discriminants and uses primes below $170$. To compute the discriminants, it uses the resultant of a polynomial and its derivative. At each Euclidean step for polynomials $F,G$ of degrees $m,n$ with leading coefficient $b$ for $G$, write the integer pseudo-remainder $b^{m-n+1}(F\bmod G)$ as $cH$ with $\deg H=k$. Evaluating on the roots of $G$ gives
$$
\operatorname{Res}(F,G)=(-1)^{mn}c^n b^{m-k-n(m-n+1)}\operatorname{Res}(G,H).
$$
This computes the same resultant as the Sylvester determinant.

Six distinct pairs survive these field invariants. For each, exact polynomial division gives an identity $f(\pm X^{\pm2})\equiv0\pmod g$ in one of the two directions. A degree-thirteen field contains at most one root of an irreducible polynomial of degree thirteen, since two different roots would give a nontrivial automorphism. Thus for each surviving pair the roots in a common field are signed squares or inverse squares of each other. For a single representative the roots in a common field coincide. The normalization by sign and inversion preserves multiplicative dependence, so all common degree-thirteen cases are excluded.

Run the exact checks from the directory containing the earlier certificates.

    python3 check_exact_thirteen.py

[Degree-thirteen certificate](check_exact_thirteen.py) · [Degree-twelve routines](check_exact_twelve.py)

## Lifts of every positive exponent

The unconditional PARI/GP unit-group certificate shows that the two coordinate vectors in the free part of the unit group have two-by-two minors with greatest common divisor one. Hence their reductions are independent modulo every prime. Any element of the field whose power is a unit is itself a unit by the valuations at finite primes. In particular, no nontrivial squarefree product of the pair, or its negative, is a square, since passing to the free unit group removes the sign. Szechtman’s Theorem C therefore gives $[K(A,B):K]=mn$ for any choices $A^m=a$, $B^n=b$, with $m,n\geq1$. Each individual extension over $K$ has its full degree by the tower law. Substitution in the displayed signed source polynomial produces signed polynomials for all these lifts; their degree ratio equals the ratio of the original pair. [Unconditional unit computation](check_conjugate_units.gp) · [Szechtman’s Theorem C](https://arxiv.org/pdf/2006.07951#page=3)
