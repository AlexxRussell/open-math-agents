# Two independent roots generating a degree-fourteen field

The signed polynomial
$$
P(X)=X^{19}-X^{18}+X^{17}+X^{15}+X^{14}+X^{11}-X^9+X^6-X^5-X^4-X^3-1
$$
has two multiplicatively independent roots that generate the same degree-fourteen field. Their degree ratio is $1/14$, so $c(d)\le 1/14$ for every $d\ge19$ by multiplication by $X^{d-19}$. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## A shared field and independence

Set
$$
\begin{aligned}
f(X)&=X^{14}+2X^{12}+X^{11}+3X^{10}+4X^9+4X^8+6X^7+5X^6
       +6X^5+4X^4+3X^3+2X^2+X+1,\\
g(X)&=X^{13}+2X^{11}+4X^9+2X^8+4X^7+4X^6+4X^5+4X^4+2X^3+X^2+1.
\end{aligned}
$$
Modulo $2$, each gcd of $f$ with $X^{2^j}-X$ for $1\le j\le7$ is one. Every reducible degree-fourteen polynomial has an irreducible factor of degree at most seven, so this proves irreducibility. Exact division also gives $f(g(X))\equiv0$ and $g(g(X))\equiv X$ modulo $f$. For a root $a$ of $f$ put $b=g(a)$. Both generate the same field $K$ of degree fourteen, and the identities give an involution interchanging them.

Modulo $71$, the simple root $44$ of $f$ gives an embedding $K\hookrightarrow\mathbb Q_{71}$. A root of unity in $K$ has order prime to $71$ because $\varphi(71)=70$ does not divide $14$. Its order is then preserved by reduction in $\mathbb F_{71}^\times$, so it divides $70$. Orders divisible by $5$ or $7$ would give cyclotomic subfields of degrees $4$ or $6$, respectively. Thus the roots of unity in $K$ are $1$ and $-1$.

Modulo $137$, the simple root $78$ gives an embedding in which $(a,b)$ reduces to $(78,92)$. Their quadratic characters are $1,-1$, while $-1$ has quadratic character $1$. Thus both $ab$ and $a/b$ are nontorsion. If $a^k=b^\ell$, the involution gives $b^k=a^\ell$, so $(ab)^{k-\ell}=1$ and $k=\ell$. Then $(a/b)^k=1$ gives $k=\ell=0$. The signed polynomial identity
$$
P(X)=(X^5-X^4-X^3+X^2+X-1)f(X)
$$
puts both generators among the roots of $P$.

## The shortest signed multiple

Every monic signed multiple of $f$ has a monic integer cofactor by monic polynomial division. Write the cofactor as $X^k+q_1X^{k-1}+\cdots+q_k$. Once the first $k$ coefficients below the leading term of the signed product are specified, coefficient comparison determines $q_1,\ldots,q_k$ successively, since $f$ is monic. The certificate tries all $3^k$ assignments of signed coefficients for each $0\le k\le5$ and checks the entire product. There are no matches for $k<5$, and $P$ is the unique monic signed multiple at $k=5$.

## Saturation in the unit group

Both generators are units because $f$ is monic with constant term $1$. The classes of $a,b$ generate a saturated subgroup of $\mathcal O_K^\times/\{\pm1\}$, meaning that the quotient by their classes has no torsion.

For $p=2$, the two simple roots $78,92$ modulo $137$ interchange the reductions of $a,b$. Their two quadratic character rows are $(1,-1)$ and $(-1,1)$. As $-1$ has quadratic character $1$, these exclude all nonzero relations modulo squares and torsion.

For odd $p$, the kernel of $(i,j)\mapsto[a^ib^j]$ in $K^\times/(K^\times)^p$ is stable under swapping the two coordinates. A nonzero such kernel contains $(1,1)$ or $(1,-1)$, by the two eigenspace projections for the swap in characteristic $p$. The finite certificate supplies a simple residue root at a prime $q\equiv1\bmod p$ for each odd prime $p<112$. In each residue field, both $ab$ and $a/b$ fail the $p$-th power test.

For the other primes, suppose $\gamma^p$ is $ab$ or $a/b$ for some $\gamma\in K$. Then $\gamma$ is a nontorsion algebraic unit of degree $r\le14$. Every conjugate of either generator has modulus strictly between $1/2$ and $2$, by the leading-term bound for monic signed polynomials and their reciprocals, applied to $P$. Hence the house of $\gamma$ has $p$-th power strictly less than $4$. Dimitrov’s bound on the house gives $2^{p/(4r)}<4$, forcing $p<8r\le112$. This excludes every remaining prime. Since odd powers already contain both torsion signs, the prime-power tests prove saturation. [Dimitrov’s theorem](https://annals.math.princeton.edu/articles/22975)

The Python certificate checks the finite polynomial and residue arithmetic. An independent PARI/GP check certifies the unit group unconditionally and obtains free-unit Smith invariants $1,1$. It also checks the field and polynomial discriminant $-22607712590683$.

    python3 check_fourteen_witness.py
    gp -fq check_fourteen_units.gp

[Python certificate](check_fourteen_witness.py) · [PARI/GP verification](check_fourteen_units.gp)

## Radical lifts in every positive exponent

For positive integers $m,n$, choose any $A^m=a$ and $B^n=b$. Then
$$
[\mathbb Q(A):\mathbb Q]=14m,\qquad
[\mathbb Q(B):\mathbb Q]=14n,\qquad
[\mathbb Q(A,B):\mathbb Q]=14mn .
$$
Indeed, saturation of the two free-unit classes rules out every nontrivial product of those classes being a $p$th power modulo torsion, for each prime $p$. A $p$th root in $K$ of a unit would itself be a unit by the finite valuations. For $p=2$ this also excludes every negative square among $a,b,ab$. Szechtman’s Theorem C therefore gives $[K(A,B):K]=mn$. Each separate degree over $K$ must attain its upper bound, and $K=\mathbb Q(a)=\mathbb Q(b)$ is contained in both simple fields. Raising a relation between $A,B$ to the power $mn$ yields a relation between $a,b$, so the lifts are independent. The signed polynomials $P(X^m)$ and $P(X^n)$ contain them and can be padded to a common degree. Their ratio stays $1/14$ as both algebraic degrees grow. [Szechtman, Theorem C](https://arxiv.org/pdf/2006.07951#page=3)

The Lean theorem verifies the original pair and the upper bound in all signed-polynomial degrees at least nineteen. Its parity proof uses the roots $26,70$ modulo $101$ and the root $16$ modulo $31$. The all-exponent calculation above uses the separate saturation certificate. [Lean proof](LittlewoodBoundFourteen.lean)
