# The octic ratio occurs in irreducible signed polynomials of unbounded degree

Let $F(X)=X^8-X^7-X^6+X^5+X^3+X^2-1$. For every sufficiently large prime $p$, the signed polynomial $F(X^p)$ is irreducible of degree $8p$. Two of its multiplicatively independent roots have individual degrees $8p$ and joint degree $8p^2$. Their field-degree ratio is exactly $1/8$. Thus the same bound is attained along an infinite sequence on which the degrees of **both algebraic numbers** grow. [Octic generators and their independence](ExactEight.md)

For this particular octic, the conclusion extends to every positive integer exponent. The argument below applies to any fixed pair of independent algebraic units. [All exponents for the octic](RadicalLifts.md)

## Prime radicals preserve the ratio of a fixed pair

Let $a,b$ be multiplicatively independent algebraic units and $E=\mathbb Q(a,b)$. For all sufficiently large primes $p$ and any choices of $A^p=a$ and $B^p=b$, we have

$$
[\mathbb Q(A,B):\mathbb Q]=p^2[E:\mathbb Q],\qquad
[\mathbb Q(A):\mathbb Q]=p[\mathbb Q(a):\mathbb Q],\qquad
[\mathbb Q(B):\mathbb Q]=p[\mathbb Q(b):\mathbb Q].
$$

To see this, choose a basis for the free abelian group of units of $E$ modulo roots of unity. The coordinate vectors of $a,b$ have rank two over $\mathbb Q$, since an integral relation modulo torsion would give a multiplicative relation after raising to the torsion order. Choose a nonzero two-by-two minor $D$ of these vectors. For $p\nmid D$ they are linearly independent modulo $p$. If $a^i b^j$ is a $p$th power in $E^\times$, its $p$th root is a unit, as is seen by taking valuations at all nonzero prime ideals. Reduction of the unit vectors modulo $p$ therefore gives $p\mid i,j$. [Dirichlet's unit theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf)

Put $L=E(\zeta_p)$ and $m=[L:E]$. Since $m\mid p-1$, taking norms shows that the map $E^\times/E^{\times p}\to L^\times/L^{\times p}$ is injective. Indeed, if $x$ becomes a $p$th power in $L$, then $x^m$ is a $p$th power in $E$, and multiplication by $m$ is invertible modulo $p$. The classes of $a,b$ consequently generate a subgroup of order $p^2$ over $L$. By Kummer theory, $[L(A,B):L]=p^2$ and $[L(A):L]=[L(B):L]=p$. [Kummer correspondence and the degree formula](https://math.ucla.edu/~sharifi/notes/algebra-ch10.html)

Extending the base field can only decrease the degree of adjoining elements. Thus $[E(A,B):E]\geq p^2$. The equations for $A,B$ give the reverse inequality. Likewise $[\mathbb Q(a,A):\mathbb Q(a)]=p$ and the corresponding degree for $B$ is $p$. Now $E\subseteq\mathbb Q(A,B)$ and $\mathbb Q(a)\subseteq\mathbb Q(A)$, so the tower law gives all three formulas. Any multiplicative relation between $A,B$ gives one between $a,b$ on raising to the $p$th power. In particular, independence and the field-degree ratio are both preserved.

Apply this result to the two roots $a,b$ of $F$ in the common octic field. The polynomial $F(X^p)$ is monic, signed, and annihilates $A,B$. Its degree equals the individual field degree $8p$, so it is irreducible, and the ratio is $(8p^2)/(8p)^2=1/8$. This gives witnesses of unbounded individual degree. The minimum in degree $8p$ could be smaller.
