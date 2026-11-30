# The exact minimum in degree twelve

The minimum in Vesselin Dimitrov’s question is **$c(12)=1/10$**. Two independent roots of a signed degree-twelve polynomial generate the same degree-ten field. The lower bound excludes independent generators of a common field of degree eleven or twelve. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## A pair in a degree-ten field

Set
$$
\begin{aligned}
f(X)&=X^{10}-3X^9+5X^8-6X^7+7X^6-7X^5+6X^4-5X^3+4X^2-2X+1,\\
g(X)&=-X^9+2X^8-2X^7+X^6-2X^5+2X^4-X^3+X^2-X.
\end{aligned}
$$
The reduction of $f$ modulo $5$ is irreducible. The certificate checks that the gcd with $X^{5^j}-X$ is one for $j=1,\ldots,5$, excluding every possible irreducible factor of degree at most five. Exact polynomial division gives
$$
f(g(X))\equiv0\pmod f,\qquad g(g(X))\equiv X\pmod f.
$$
Thus for a root $a$ of $f$, the map $a\mapsto b=g(a)$ is an automorphism of $K=\mathbb Q(a)=\mathbb Q(b)$ and exchanges $a$ and $b$. Both are roots of the signed polynomial
$$
(X+1)^2f(X)=X^{12}-X^{11}+X^9+X^7-X^6+X^3+X^2+1.
$$

Modulo $97$, the root $54$ of $f$ is simple and $g(54)=77$. Hensel’s lemma gives an embedding $K\hookrightarrow\mathbb Q_{97}$ where $a,b$ reduce to $54,77$, respectively. Their quadratic characters are opposite, since $54^{48}\equiv1$ and $77^{48}\equiv-1$. A root of unity in $K$ cannot have order divisible by eight, since a primitive eighth root would give a degree-four subfield of the degree-ten field $K$. Its reduction modulo $97$ therefore has order dividing $12$, so has quadratic character $1$. This proves that both $ab$ and $a/b$ are nontorsion.

If $a^k=b^\ell$, applying the involution and multiplying the relations gives $(ab)^{k-\ell}=1$, hence $k=\ell$. The original relation then gives $(a/b)^k=1$, so $k=\ell=0$. Thus the ratio for this pair is $10/(10\cdot10)=1/10$. Multiplying the signed polynomial by a power of $X$ yields the same upper bound in every degree $d\ge12$.

## Reducing the lower bound to degrees eleven and twelve

If the smaller individual degree is at most ten, the joint degree is at least the larger individual degree, giving a ratio at least $1/10$. The two distinct remaining degrees, eleven and twelve, are coprime, so the tower law makes the ratio one in that case. For equal degrees $r=11,12$ with different fields, the joint degree is at least $2r$, giving $2/r>1/10$. It suffices to rule out independent generators in the same field of degree eleven or twelve.

Normalize each signed polynomial to be monic. A degree-twelve minimal polynomial must itself be signed, with constant term $\pm1$. A degree-eleven minimal polynomial is either a signed degree-eleven polynomial after removing a factor of $X$, or a quotient of a signed degree-twelve polynomial by $X-1$ or $X+1$. These are all the possible linear cofactor types by Gauss’s lemma. Negating or inverting a root preserves the generated field and multiplicative independence, and the normalized polynomials from either transformation still belong to the corresponding list. The certificate keeps one representative per orbit.

### Exact factor enumeration

The factor tests through degree five are as in the degree-ten and degree-eleven checks. For degree twelve a reducible polynomial can also have a monic sextic factor $q$ with constant term $c=\pm1$. When $f$ has no linear factor, the values $u=q(1)$ and $v=q(-1)$ are nonzero signed divisors of $f(1)$ and $f(-1)$. Use $E=(u+v)/2$ and $O=(u-v)/2$ for the possible sums of the even and odd coefficients of $q$. Write
$$
q(X)=X^6+tX^5+sX^4+wX^3+(E-1-s-c)X^2+(O-t-w)X+c .
$$
The bounds $|t|<12$, $|s|<60$, and $|w|<160$ follow from the elementary symmetric functions, since every root of a monic signed polynomial has modulus less than $2$. The values at $2$, $-2$, and $3$ give
$$
\begin{aligned}
q(2)+q(-2)&=120+24s+8E-6c,\\
q(2)-q(-2)&=60t+12w+4O,\\
q(3)&=720+240t+72s+24w+9E+3O-8c .
\end{aligned}
$$
Once the five signed divisor values and $c$ are fixed, these equations determine $s$, then $5t+w$, then $t$ and $w$. Test each candidate by exact monic division. The code also skips a factor degree when it is absent from the possible divisor degrees modulo $2$. Those degrees are the subset sums, with multiplicity, of the degrees of the irreducible binary factors. Binary factors of degree greater than six can be omitted in this calculation, since they contribute no divisor of degree at most six. [Earlier factor tests](ExactTen.md#the-finite-enumeration)

### Comparing fields and generators

The discriminant square classes and root counts at common good primes below $170$ filter the candidate pairs, as in degree eleven. A good-prime root count is the number of field embeddings into $\mathbb Q_p$ by Hensel’s lemma. The order of a field’s automorphism group divides each of these counts and the degree, since the automorphisms act freely by precomposition. [Discriminant and root-count checks](ExactEleven.md#the-finite-enumeration)

| Field degree | Candidate representatives | Irreducible representatives | Remaining distinct pairs |
| ---: | ---: | ---: | ---: |
| 11 | 48,435 | 31,853 | 19 |
| 12 | 89,181 | 62,457 | 4 |

The automorphism bound is one for every degree-eleven class. In degree twelve, the gcd bound agrees with the number of sign and reciprocal symmetries except in seven cases. Four of those seven are cyclotomic. The certificate checks that they divide $X^m-1$ for $m=21,26,28,36$, respectively. Two exceptions have automorphism bound two and a nontrivial image $v$ whose cube equals the cube of the generator up to sign. The last exception is
$$
X^{12}-X^9-X^6+X^3+1 .
$$
The certificate checks that $a\mapsto a^{10}-a^7$ has order three and preserves $a^3$ up to sign. The map $a\mapsto-a^{-1}$ has order two. The subgroup they generate therefore has order divisible by six, which meets the gcd bound. Every composition of these two maps sends $a^3$ to $\pm a^{\pm3}$. Consequently no two roots of a single representative in the same field are independent.

For each of the $19+4$ surviving pairs of distinct representatives $f,g$, the certificate verifies $f(\pm X^{\pm2})\equiv0\pmod g$ in one direction or the other. Thus a root of one is a signed square or inverse square of a root of the other in the same field. Any other root of that representative in the field is obtained by an automorphism. The automorphism checks above ensure that applying it preserves the resulting multiplicative dependence. This excludes every remaining common-field case and proves $c(12)=1/10$.

Run the exact checks with the Python standard library from the directory containing the earlier certificates.

    python3 check_exact_twelve.py

[Degree-twelve certificate](check_exact_twelve.py) · [Degree-nine routines](check_exact_nine.py) · [Degree-ten routines](check_exact_ten.py) · [Degree-eleven routines](check_exact_eleven.py)

## Lifts of every positive exponent

The unconditional PARI/GP unit-group certificate shows that the two coordinate vectors in the free part of the unit group have two-by-two minors with greatest common divisor one. Hence their reductions are independent modulo every prime. Any element of the field whose power is a unit is itself a unit by the valuations at finite primes. In particular, no nontrivial squarefree product of the pair, or its negative, is a square, since passing to the free unit group removes the sign. Szechtman’s Theorem C therefore gives $[K(A,B):K]=mn$ for any choices $A^m=a$, $B^n=b$, with $m,n\geq1$. Each individual extension over $K$ has its full degree by the tower law. Substitution in the displayed signed source polynomial produces signed polynomials for all these lifts; their degree ratio equals the ratio of the original pair. [Unconditional unit computation](check_conjugate_units.gp) · [Szechtman’s Theorem C](https://arxiv.org/pdf/2006.07951#page=3)
