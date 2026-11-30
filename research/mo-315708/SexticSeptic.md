# Sextic and septic bounds for the Littlewood field-degree problem

For Dimitrov’s function $c(d)$, one has $c(d)\leq 1/6$ for $d\geq7$ and $c(d)\leq1/7$ for $d\geq12$. In each case, two multiplicatively independent units generate the same field and are roots of polynomials with coefficients in $\{-1,0,1\}$. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## A sextic pair in degree seven

Let
$$
 f(X)=X^6-X^5+2X^4-2X^3+2X^2-2X+1,
 \qquad g(X)=X^5+2X^3-X^2+X-1.
$$
Take a root $a$ of $f$ and set $b=g(a)$. These are the two fundamental units listed for the sextic field. Direct arithmetic gives $f(g(X))\equiv0\pmod{f(X)}$ and
$$
 (X+1)f(X)=X^7+X^5-X+1.
$$
The reduction of $f$ modulo 2 is irreducible. Both units thus generate the same sextic field and satisfy the same signed polynomial of degree seven. [LMFDB field 6.0.10051.1](https://www.lmfdb.org/NumberField/6.0.10051.1)

The reductions $a\mapsto7,8$ in $\mathbb F_{17}$ send $(a,b)$ to $(7,8)$ and $(8,7)$. Their quadratic characters are $(-1,+1)$ and $(+1,-1)$. The reduction $a\mapsto5$ in $\mathbb F_{11}$ shows that $-1$ has no square root in $\mathbb Z[a]$, since $-1$ is a nonsquare there.

## A septic pair in degree twelve

Let
$$
 f(X)=X^7-X^6+2X^4-2X^3+2X-1,
 \qquad h(X)=X^7-2X^6+3X^5-3X^4+3X^3-3X^2+X-1.
$$
Take a real root $a$ of $f$ in $(0,1)$, which exists since $f(0)=-1$ and $f(1)=1$, and set $b=a^3+1$. The database lists $b$ and $ab$ among the fundamental units. The reduction of $f$ modulo 2 is irreducible. Hence $a$ has degree seven, and $b$ generates the same field because it belongs to $\mathbb Q(a)$, is nonrational, and seven is prime. Indeed, a rational $b$ would give a cubic polynomial for $a$. [LMFDB field 7.1.193327.1](https://www.lmfdb.org/NumberField/7.1.193327.1)

Direct arithmetic gives $h(X^3+1)\equiv0\pmod{f(X)}$ and
$$
\begin{aligned}
 (X^2+X+1)f(X)&=X^9+X^6+X^2+X-1,\\
 (X^5+X^4-X^3-X^2+X+1)h(X)&=X^{12}-X^{11}+X^9-X^7-X^6+X^4-X^2-1.
\end{aligned}
$$
The reductions $a\mapsto6,18$ in $\mathbb F_{29}$ send $(a,b)$ to $(6,14)$ and $(18,4)$. Their quadratic characters are $(+1,-1)$ and $(-1,+1)$. The order $\mathbb Z[a]$ is a subring of $\mathbb R$, so $-1$ has no square root in it.

## Verification and conclusion

The defining polynomials reduce modulo 2 to $X^6+X^5+1$ and $X^7+X^6+1$. Neither has a factor of degree at most three, as can be checked by dividing by every monic polynomial of those degrees over $\mathbb F_2$. This proves irreducibility over $\mathbb Q$ by Gauss’s lemma. The [exact arithmetic verifier](check_sextic_septic.py) checks the polynomial arithmetic, irreducibility tests and finite-field calculations using the Python standard library.

In both examples, the monic relations with constant term $\pm1$ make $a$ and $b$ units in $\mathbb Z[a]$. The two evaluations modulo 17 or 29 are well-defined on this ring, since it is $\mathbb Z[X]/(f)$. If $a^k b^\ell=\pm1$ for integers $k,\ell$, the two quadratic characters force both exponents to be even because $-1$ is a square in the respective residue field. Now $(a^{k/2}b^{\ell/2})^2$ must equal 1, since $-1$ has no square root in $\mathbb Z[a]$. Thus the halved exponents give another relation with right side $\pm1$. Iterating forces both original exponents to vanish.

Multiplying each signed polynomial by a suitable monomial puts both roots in $\mathcal R_d$ for every larger $d$. The ratio is $1/6$ in the first example and $1/7$ in the second. These bounds leave the question of a positive lower bound uniform in $d$ open.
