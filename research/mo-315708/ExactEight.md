# The exact minimum in degree eight

The answer at degree eight is **$c(8)=1/8$**. In addition, $c(d)\leq1/8$ for every $d\geq8$. The lower bound at $d=8$ is immediate. If two roots have individual degrees $r,s\leq8$, their joint field has degree at least $\max(r,s)$, so their ratio is at least $1/\min(r,s)\geq1/8$. To attain it, we exhibit two independent roots of the same signed octic that generate the same field. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Let
$$
F(X)=X^8-X^7-X^6+X^5+X^3+X^2-1,\qquad
g(X)=(-X^6+2X^4-X^3-X^2-X-1)/2.
$$

The reduction of $F$ modulo 11 is irreducible. Indeed, for each $k=1,2,3,4$, the gcd of $F$ and $X^{11^k}-X$ modulo 11 is one. These checks exclude every irreducible factor of degree at most four, and any reducible octic would have such a factor. Over the rationals, exact polynomial division gives
$$
F(g(X))\equiv0\pmod F,\qquad g(g(X))\equiv X\pmod F.
$$
The accompanying Python script checks the gcds and the two identities exactly. [Arithmetic certificate](check_octic.py)

Choose a real root $a$ between $37/50$ and $3/4$ and put $b=g(a)$. The signs of $F$ at the endpoints are negative and positive. Bounding each term of $g$ on that interval gives $-6/5<b<-1$. Hence $0<|ab|<1$ and $0<|a/b|<1$. The two identities imply $F(b)=0$ and $g(b)=a$. Since $F$ is irreducible, $a\mapsto b$ defines an involution of $\mathbb Q(a)$ which exchanges the two roots.

Suppose $a^k=b^\ell$ for integers $k,\ell$. Applying the involution gives $b^k=a^\ell$; multiplying the equalities gives $(ab)^k=(ab)^\ell$. Since $0<|ab|<1$, this forces $k=\ell$. The original equality then yields $(a/b)^k=1$, forcing $k=\ell=0$. Thus the roots are multiplicatively independent.

Both individual fields and their joint field have degree eight, so the ratio is $8/(8\cdot8)=1/8$. Multiplying $F$ by $X^{d-8}$ preserves the two roots and the allowed coefficients for every $d\ge8$.
