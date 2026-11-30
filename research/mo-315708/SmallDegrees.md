# The exact values in degrees three, four and five

For Dimitrov’s degree-ratio minimum, $c(3)=2/3$ and $c(4)=c(5)=1/2$. [Original MathOverflow question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Every nonzero root of a signed polynomial is an algebraic unit. Divide out the largest power of $X$ and normalize the leading coefficient to obtain a monic polynomial with constant term $\pm1$. If the individual field degrees are $m,n$, the joint degree $D$ is a multiple of $\operatorname{lcm}(m,n)$ by the tower law. Thus the degree ratio is at least $1/\gcd(m,n)$.

## Degree three

An irreducible signed cubic $X^3+AX^2+BX+C$ with $C=\pm1$ has discriminant

$$
A^2B^2-4B^3-4A^3C-27C^2+18ABC\leq 1+4+4-27+18=0.
$$

The discriminant is nonzero, so the cubic field has one real embedding and unit rank one by Dirichlet’s unit theorem. Quadratic fields also have unit rank at most one. Two units in any such field are multiplicatively dependent, since an integral relation modulo torsion can be raised to the order of the torsion element. A pair with ratio below $2/3$ would have both degrees two in a common quadratic field or both degrees three in a common cubic field. The tower law gives these as the only possibilities, since individual degrees one give torsion.

For equality, take the real root $a>1$ and one nonreal root $b$ of $X^3-X-1$. This polynomial is irreducible modulo 2, has discriminant $-23$, and has splitting group $S_3$. The third root is $-a-b$, so the joint degree is six. The product of all three roots is 1, giving $|b|=a^{-1/2}$. The Galois automorphism interchanging $a,b$ sends a relation $a^k=b^\ell$ to $b^k=a^\ell$. Multiplying gives $(ab)^k=(ab)^\ell$, and $|ab|=\sqrt a>1$ implies $k=\ell$. The unequal absolute values of $a,b$ then force both exponents to be zero.

## Degrees four and five

For the upper bound, take $a>1$ and a unit-circle root $b$ of $F=X^4-X^3-X^2-X+1$. Indeed, the substitution $t=X+X^{-1}$ gives $X^{-2}F=t^2-t-3$. Its two roots are respectively greater than 2 and strictly between $-2$ and 2, so $F$ has two positive reciprocal real roots and a nonreal pair on the unit circle. The reduction of $F$ modulo 2 is $X^4+X^3+X^2+X+1$, which has neither a linear factor nor the unique monic irreducible quadratic factor over $\mathbb F_2$. Thus $F$ is irreducible. In particular $b$ is not a root of unity, since it has a conjugate $a>1$. Taking absolute values in $a^k=b^\ell$ gives $k=0$, then $\ell=0$. As $b+b^{-1}=1-a-a^{-1}$ belongs to $\mathbb Q(a)$, the joint degree is at most eight. The polynomial $XF$ gives the same pair in degree five.

To prove the matching lower bound, it suffices to examine degree-five signed polynomials, since padding by $X$ includes every root from degree four. A ratio below $1/2$ requires equal individual degrees $3,4$, or $5$. For degrees three or four the fields must coincide. For degree five the joint degree can only be five or ten.

The [exact arithmetic certificate](check_small_degrees.py) enumerates the factors of degrees three through five of all monic signed degree-five polynomials, up to changing the sign of a root or replacing it by its inverse. Roots related by these transformations generate the same field and give equivalent multiplicative dependence tests. The enumeration removes all linear and quadratic factors, then retains the remaining factor if its degree is at least three. This remaining factor is irreducible because any reducible polynomial of degree at most five has a factor of degree at most two. The factors removed are exhaustive. Their constant terms are $\pm1$, after removing factors of $X$, and the linear coefficient of any quadratic factor has absolute value less than 4. This follows from the bound $|z|<2$ on all nonzero roots of a signed polynomial, obtained directly by comparing the leading term with the sum of the others.

All four cubic representatives have negative discriminant, so coincident cubic fields supply no independent pair. Among the sixteen quartic representatives, the only repeated discriminant square classes occur between polynomials with no real roots. In the corresponding fields the unit rank is one. Thus a coincident quartic field with a real embedding must come from the same representative, because a polynomial discriminant differs from its field discriminant by a rational square. For the representatives with a real embedding, the certificate either finds an $S_4$ splitting group or checks that there are two real roots and they are interchanged by inversion or negation. In the $S_4$ case the stabilizer of one root acts transitively on the other three, so its root field contains just one root. In the two-real-root case, apply a real embedding of the common field to both generators. Their images are equal or related by inversion or negation, and injectivity transfers this relation back to the original generators. This also covers pairs originally chosen among nonreal conjugates. Both cases give multiplicative dependence.

All twenty-six quintic representatives have splitting group $S_5$. Suppose the compositum of their root fields $K,L$ had degree ten. Let $M$ be the splitting field of the generator of $L$. If $K\cap M=\mathbb Q$, restriction identifies $\operatorname{Gal}(KM/K)$ with $\operatorname{Gal}(M/\mathbb Q)$, so the generator of $L$ has degree five over $K$. Otherwise $K\subset M$ by primality of the degree of $K$. The subgroup fixing $K$ has order 24, so it cannot have an orbit of size two on the five roots. Such an orbit would put it in a subgroup of order $2!3!=12$. The compositum degree therefore cannot be ten.

If the quintic fields coincide, distinct representatives can only be the two with discriminant 1649,

$$
p=X^5-X^4-X^3+X+1,\qquad q=X^5-X^4+X^2-X+1.
$$

In an $S_5$ root field, the stabilizer of one root is transitive on the other four, so the field contains a unique root of the defining polynomial. For any root $a$ of $p$, the certificate verifies that $b=a^3-a^2$ satisfies $q(b)=0$ and $ab^2=-1$. This identifies the unique root of $q$ in $\mathbb Q(a)$ and shows dependence. Two roots of the same representative in the same field coincide.

The Galois group checks in the certificate use squarefree reductions modulo primes. For a real quartic outside the inversion and negation cases, a factorization of type $(1,3)$ gives an element of order three. Transitivity gives divisibility of the group order by four, and a nonsquare discriminant rules out $A_4$, leaving $S_4$. For each quintic, the corresponding checks find elements of orders divisible by three and by four. Transitivity gives divisibility by five, so the order is divisible by 60. The nonsquare discriminant rules out $A_5$, leaving $S_5$.
