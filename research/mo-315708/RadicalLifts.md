# The one-eighth ratio in every degree divisible by eight

Let $F(X)=X^8-X^7-X^6+X^5+X^3+X^2-1$. For **every positive integer $n$**, $F(X^n)$ is irreducible and has two multiplicatively independent roots of individual degree $8n$ and joint degree $8n^2$. Their ratio is exactly $1/8$. In particular, every positive multiple of eight admits an example in which both algebraic degrees equal the degree of the signed polynomial. This proves an upper bound for the minimum in those degrees. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Take the real octic field $K=\mathbb Q(a)=\mathbb Q(b)$ of the degree-eight construction. There $a>0$, $b<0$, and a field automorphism interchanges the two independent units. We will prove the more general identity

$$
[K(A,B):K]=mn\quad\text{whenever}\quad A^m=a,\ B^n=b,\qquad m,n\geq1.
$$

[Construction of the units and the involution](ExactEight.md)

## Independence modulo $p$th powers for odd primes

Fix an odd prime $p$. The kernel of the map $(\mathbb Z/p)^2\to K^\times/K^{\times p}$ taking $(i,j)$ to the class of $a^i b^j$ is stable under coordinate exchange. A nonzero swap-stable subspace contains $(1,1)$ or $(1,-1)$. Indeed, the sum and difference of a vector and its swap cannot both vanish for a nonzero vector in odd characteristic. Thus it suffices to exclude $ab$ and $a/b$ from $K^{\times p}$.

All conjugates of $a$ and $b$ have moduli strictly between $1/2$ and $2$. For the upper bound, at modulus at least two the leading monomial of a monic signed polynomial dominates all the others. Applying the same bound to the monic reciprocal gives the lower bound. If $\gamma^p=ab$ or $\gamma^p=a/b$ in $K$, then $\gamma$ is an algebraic unit of degree $r\leq8$. Independence makes it non-torsion. Hence its house $H(\gamma)$, the largest modulus of its conjugates, satisfies $H(\gamma)^p<4$. Dimitrov's theorem gives $H(\gamma)\geq 2^{1/(4r)}$ by applying the small-root form to the reciprocal of its monic minimal polynomial. Consequently $p<8r\leq64$. [Dimitrov, *The Schinzel–Zassenhaus conjecture*](https://annals.math.princeton.edu/articles/22975)

For each of the seventeen remaining odd primes, the certificate supplies a prime $q\equiv1\pmod p$ and a simple root $r$ of $F$ modulo $q$. By Hensel's lemma this gives an embedding $K\hookrightarrow\mathbb Q_q$ that reduces $a$ to $r$ and $b$ to $g(r)$, where $g$ is the rational polynomial in the octic construction. The certificate verifies that both $r\,g(r)$ and $r/g(r)$ raised to $(q-1)/p$ differ from one modulo $q$. Either would give one if the corresponding unit in $K$ were a $p$th power. This excludes both directions for every remaining $p$. [Finite residue certificate](check_radical_lifts.py)

## The square classes and the joint degree

Each of $a,-a,b,-b$ has a negative real conjugate, and $ab<0$ in the chosen embedding. Thus none of those five numbers is a square in $K$. For $-ab$, take $q=31$ and the simple root $r=4$. Here $g(4)=10\pmod{31}$ and $-ab$ reduces to $22$, whose fifteenth power is $-1\pmod{31}$. This excludes the sixth possible square. In particular the classes of $a,b$ are independent modulo squares, and none of $a,b,ab$ is the negative of a square. [Arithmetic verification](check_radical_lifts.py)

Apply Szechtman's Theorem C over the characteristic-zero field $K$, with his coefficient domain also equal to $K$, the radicands $a,b$, and indices $m,n$. For each prime dividing an index, independence modulo $p$th powers gives the non-power condition for every required monomial. If an index is even, the possible products in the theorem's remaining condition belong to $\{a,b,ab\}$. None is the negative of a square, which rules out the exceptional case called *2-defective* in the theorem. This gives $[K(A,B):K]=mn$ for arbitrary choices of the radicals. [Szechtman, *On the degree of repeated radical extensions*, Theorem C](https://arxiv.org/pdf/2006.07951#page=3)

Since adjoining $A$ has degree at most $m$ and adjoining $B$ has degree at most $n$, equality for the pair forces the two individual degrees over $K$ to be $m,n$. Now $\mathbb Q(A)$ contains $a=A^m$ and $\mathbb Q(B)$ contains $b=B^n$, so both contain $K$. The rational degrees are $8m$, $8n$ and $8mn$, respectively. A relation $A^i=B^j$ implies $a^{in}=b^{jm}$ on raising to $mn$, forcing $i=j=0$. Taking $m=n$ puts the two roots in the same signed polynomial $F(X^n)$, which is irreducible because its degree equals the degree of either root.
