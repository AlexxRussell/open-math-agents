# A degree-eighteen signed polynomial with two independent roots in a degree-fourteen field

Let
$$
\begin{aligned}
f(X)&=X^{14}+X^{13}+X^{12}+3X^{11}+5X^{10}+4X^9+4X^8+6X^7\\
 &\quad+6X^6+4X^5+3X^4+3X^3+3X^2+2X+1,\\
g(X)&=-X^{13}-3X^{10}-2X^9-2X^7-4X^6-X^5-X^3-X^2-X.
\end{aligned}
$$
The polynomial $f$ is irreducible modulo $11$. The verifier checks that $\gcd(f,X^{11^j}-X)=1$ over $\mathbb F_{11}$ for $1\le j\le7$. Any proper factorization of this monic degree-fourteen polynomial would include an irreducible factor of degree at most seven. Exact division also gives $f(g(X))\equiv0$ and $g(g(X))\equiv X$ modulo $f$. For a root $a$ of $f$, put $b=g(a)$. They generate the same degree-fourteen field, with an involution interchanging them.

Both are units in $\mathbb Z[a]$ because $f$ is monic with constant term $1$. The root $32$ of $f$ modulo $37$ induces a ring map from $\mathbb Z[a]$ to $\mathbb F_{37}$ under which $(a,b)$ maps to $(32,12)$. The respective quadratic characters are $-1,+1$, so each of $ab$ and $a/b$ maps to a nonsquare. In $\mathbb F_{37}^\times$ every nonsquare has order divisible by four, since this cyclic group has order $36$. If $ab$ or $a/b$ had finite order, the order would therefore be divisible by four, and one of its powers would square to $-1$. But the root $33$ of $f$ modulo $43$ gives a ring map to $\mathbb F_{43}$, where $-1$ is a nonsquare. This excludes torsion for both $ab$ and $a/b$.

If $a^k=b^\ell$ for integers $k,\ell$, applying the involution gives $b^k=a^\ell$. Multiplying yields $(ab)^{k-\ell}=1$, so $k=\ell$. Then $(a/b)^k=1$ gives $k=\ell=0$.

The signed polynomial
$$
P(X)=X^{18}-X^{17}+X^{16}+X^{15}-X^{13}+X^{12}-X^{11}-X^{10}
-X^8-X^7+X^6-X^3+X^2+1
$$
equals $(X^4-2X^3+2X^2-2X+1)f(X)$ and contains both $a$ and $b$ among its roots. Their degree ratio is $1/14$, proving **$c(d)\le1/14$ for every $d\ge18$** by multiplication by $X^{d-18}$. The verifier also checks that this particular minimal polynomial has no signed multiple of lower degree. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials) · [Exact arithmetic verifier](check_eighteen_witness.py) · [Lean verification of the witness and bound](LittlewoodBoundAtEighteen.lean)
