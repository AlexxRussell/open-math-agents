# Height bounds controlled by the degree of a signed factor

Let $P$ be a monic polynomial with coefficients in $\{-1,0,1\}$, and let $f$ be a monic factor in $\mathbb Z[X]$ of degree $r\geq1$. Let $s_+,s_-$ count its nonzero roots of modulus greater and less than one, respectively, with multiplicity, and put $s=\min(s_+,s_-)$. Then its Mahler measure satisfies

$$
M(f)\leq \sqrt{e(s+1)}\leq\sqrt{e(\lfloor r/2\rfloor+1)}.
$$

The degree of the signed multiple $P$ is unrestricted. For an algebraic signed root $\alpha$ of degree $r$, taking $f$ to be its minimal polynomial gives the absolute logarithmic Weil height bound

$$
h(\alpha)=\frac{\log M(f)}r\leq\frac{1+\log(\lfloor r/2\rfloor+1)}{2r}.
$$

## Proof of the factor bound

Remove powers of $X$ from $P$ and $f$ so that each has constant coefficient $\pm1$. This preserves their Mahler measures and their counts $s_+,s_-$. Define the reciprocal polynomial $Q(z)=z^{\deg P}P(1/z)=\sum_j c_jz^j$, so $Q(0)=1$ and $|c_j|\leq1$. Fix $0<\rho<1$. For each root $\alpha$ of $f$ with $|\alpha|>1$,

$$
\max(1,|\alpha|)\leq \rho^{-1}\max(1,\rho|\alpha|).
$$

When $|\alpha|\leq1$, both maxima are already 1. Multiplication over the roots of $f$ gives at most $\rho^{-s_+}$ times the product of $\max(1,\rho|\alpha|)$ over all roots of $P$, since the additional factors are at least 1. Jensen’s formula identifies the logarithm of this latter product with the mean of $\log|Q(\rho e^{it})|$. Thus, with $d\mu=dt/(2\pi)$, concavity of the logarithm and Parseval give

$$
\begin{aligned}
\log M(f)
&\leq s_+\log(1/\rho)+\int_0^{2\pi}\log|Q(\rho e^{it})|\,d\mu\\
&\leq s_+\log(1/\rho)+\tfrac12\log\int_0^{2\pi}|Q(\rho e^{it})|^2\,d\mu\\
&=s_+\log(1/\rho)+\tfrac12\log\sum_j|c_j|^2\rho^{2j}\\
&\leq s_+\log(1/\rho)+\tfrac12\log\frac{1}{1-\rho^2}.
\end{aligned}
$$

The monic reciprocals of $f$ and $P$ satisfy the same hypotheses, preserve Mahler measure, and exchange $s_+$ and $s_-$. We may therefore use $s$ in the bound. If $s=0$, the factor or its monic reciprocal has all roots of modulus at most one, so $M(f)=1$. Otherwise take $\rho^2=s/(s+1)$ to obtain $s\log(1/\rho)=\tfrac s2\log(1+1/s)\leq\tfrac12$.

## Consequence for pairs generating a common field

Amoroso and David’s Theorem 1.6 gives a constant $C>0$ such that for any two multiplicatively independent algebraic numbers $\alpha,\beta$, with $D=[\mathbb Q(\alpha,\beta):\mathbb Q]$,

$$
h(\alpha)h(\beta)\geq\frac{C}{D(\log(3D))^{212}}.
$$

Here the general exponent in their theorem is $n\kappa(n)$ with $\kappa(n)=(n+1)((n+1)!)^n-n$, evaluated at $n=2$. [Amoroso and David, *Le problème de Lehmer en dimension supérieure*, Theorem 1.6](https://doi.org/10.1515/crll.1999.058)

If $\alpha,\beta$ are signed roots generating the same degree-$r$ field, then $D=r$. Combining the bounds gives

$$
C r\leq \tfrac14(1+\log(\lfloor r/2\rfloor+1))^2(\log(3r))^{212}.
$$

The right side grows only polylogarithmically, so an absolute bound on $r$ exists. The argument supplies no practical cutoff. In particular, a family of independent signed roots sharing fields of unbounded degree cannot drive the ratio in Dimitrov’s question to zero. The general question includes pairs whose joint field grows beyond either individual field and remains open. [Original question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

## Finiteness with bounded relative degrees

More generally, fix a positive integer $m$. Only finitely many ordered pairs of multiplicatively independent signed roots $a,b$ can satisfy both $[\mathbb Q(a,b):\mathbb Q(a)]\leq m$ and $[\mathbb Q(a,b):\mathbb Q(b)]\leq m$. To see this, put $r=[\mathbb Q(a):\mathbb Q]$, $s=[\mathbb Q(b):\mathbb Q]$, and $D=[\mathbb Q(a,b):\mathbb Q]$. The assumptions give $D/m\leq r,s\leq D$. Combining the height bounds yields

$$
4 C D\leq m^2(1+\log(D+1))^2(\log(3D))^{212}.
$$

For fixed $m$ this bounds $D$, and hence $r,s$. Every conjugate of a signed root has modulus less than two by dominance of the leading term outside that disc. The elementary symmetric functions thus bound the integer coefficients of every possible monic minimal polynomial in these bounded degrees. There are finitely many such polynomials, hence finitely many pairs. In particular, taking $m=1$ proves global finiteness for pairs generating the same field, even when the signed polynomials containing them have unrestricted degree.
