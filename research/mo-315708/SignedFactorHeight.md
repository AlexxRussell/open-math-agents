# Height bounds controlled by the degree of a signed factor

Let $P$ be a monic polynomial with coefficients in $\{-1,0,1\}$, and let $f$ be a monic factor of degree $r\geq1$. Then its Mahler measure satisfies

$$
M(f)\leq \sqrt{e(r+1)}.
$$

The degree of the signed multiple $P$ is unrestricted. For an algebraic signed root $\alpha$ of degree $r$, taking $f$ to be its minimal polynomial gives the absolute logarithmic Weil height bound

$$
h(\alpha)=\frac{\log M(f)}r\leq\frac{1+\log(r+1)}{2r}.
$$

## Proof of the factor bound

Define the reciprocal polynomial $Q(z)=z^{\deg P}P(1/z)=\sum_j c_jz^j$, so $Q(0)=1$ and $|c_j|\leq1$. Fix $0<\rho<1$. For each root $\alpha$ of $f$, counting multiplicities,

$$
\max(1,|\alpha|)\leq \rho^{-1}\max(1,\rho|\alpha|).
$$

Multiplication over the roots of $f$ gives at most $\rho^{-r}$ times the product of $\max(1,\rho|\alpha|)$ over all roots of $P$, since the additional factors are at least 1. Jensen’s formula identifies the logarithm of this latter product with the mean of $\log|Q(\rho e^{it})|$. Thus, with $d\mu=dt/(2\pi)$, concavity of the logarithm and Parseval give

$$
\begin{aligned}
\log M(f)
&\leq r\log(1/\rho)+\int_0^{2\pi}\log|Q(\rho e^{it})|\,d\mu\\
&\leq r\log(1/\rho)+\tfrac12\log\int_0^{2\pi}|Q(\rho e^{it})|^2\,d\mu\\
&=r\log(1/\rho)+\tfrac12\log\sum_j|c_j|^2\rho^{2j}\\
&\leq r\log(1/\rho)+\tfrac12\log\frac{1}{1-\rho^2}.
\end{aligned}
$$

Taking $\rho^2=r/(r+1)$ gives $r\log(1/\rho)=\tfrac r2\log(1+1/r)\leq\tfrac12$, proving the claim.

## Consequence for pairs generating a common field

Amoroso and David’s Theorem 1.6 gives a constant $C>0$ such that for any two multiplicatively independent algebraic numbers $\alpha,\beta$, with $D=[\mathbb Q(\alpha,\beta):\mathbb Q]$,

$$
h(\alpha)h(\beta)\geq\frac{C}{D(\log(3D))^{212}}.
$$

Here the general exponent in their theorem is $n\kappa(n)$ with $\kappa(n)=(n+1)((n+1)!)^n-n$, evaluated at $n=2$. [Amoroso and David, *Le problème de Lehmer en dimension supérieure*, Theorem 1.6](https://doi.org/10.1515/crll.1999.058)

If $\alpha,\beta$ are signed roots generating the same degree-$r$ field, then $D=r$. Combining the bounds gives

$$
C r\leq \tfrac14(1+\log(r+1))^2(\log(3r))^{212}.
$$

The right side grows only polylogarithmically, so an absolute bound on $r$ exists. The argument supplies no practical cutoff. In particular, a family of independent signed roots sharing fields of unbounded degree cannot drive the ratio in Dimitrov’s question to zero. The general question includes pairs whose joint field grows beyond either individual field and remains open. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Finiteness with bounded relative degrees

More generally, fix a positive integer $m$. Only finitely many ordered pairs of multiplicatively independent signed roots $a,b$ can satisfy both $[\mathbb Q(a,b):\mathbb Q(a)]\leq m$ and $[\mathbb Q(a,b):\mathbb Q(b)]\leq m$. To see this, put $r=[\mathbb Q(a):\mathbb Q]$, $s=[\mathbb Q(b):\mathbb Q]$, and $D=[\mathbb Q(a,b):\mathbb Q]$. The assumptions give $D/m\leq r,s\leq D$. Combining the height bounds yields

$$
4 C D\leq m^2(1+\log(D+1))^2(\log(3D))^{212}.
$$

For fixed $m$ this bounds $D$, and hence $r,s$. Every conjugate of a signed root has modulus less than two by dominance of the leading term outside that disc. The elementary symmetric functions thus bound the integer coefficients of every possible monic minimal polynomial in these bounded degrees. There are finitely many such polynomials, hence finitely many pairs. In particular, taking $m=1$ proves global finiteness for pairs generating the same field, even when the signed polynomials containing them have unrestricted degree.
