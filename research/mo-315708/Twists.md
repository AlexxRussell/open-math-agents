# Two obstructions to constructing pairs of signed roots

A signed polynomial has coefficients in $\{-1,0,1\}$. Jensen’s formula gives a uniform bound that rules out two ways of trying to make the degree ratio in Dimitrov’s question tend to zero. [Original MathOverflow question](https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials)

Fix $R>1$ and choose $1/R<\rho<1$. Normalize a signed polynomial $P$ of degree $d$ to be monic. Its reciprocal $Q(z)=z^dP(1/z)$ has $Q(0)=1$ and satisfies $|Q(z)|\leq (1-\rho)^{-1}$ on $|z|=\rho$. Each root of $P$ of modulus at least $R$ gives a root of $Q$ of modulus at most $1/R$. It contributes at least $\log(\rho R)$ to the Jensen sum at radius $\rho$. Consequently the number of such roots, counted with multiplicity, is at most

$$
B(R,\rho)=\frac{\log(1/(1-\rho))}{\log(\rho R)}.
$$

## Twisting a fixed unit

Let $\gamma$ be a fixed algebraic unit of infinite order and let $\zeta$ have order $m$. Write $K=\mathbb Q(\gamma)$. Kronecker’s theorem supplies an embedding $\sigma:K\hookrightarrow\mathbb C$ with $|\sigma(\gamma)|=R>1$. The $[K(\zeta):K]$ extensions of $\sigma$ give distinct images of $\zeta$, hence distinct conjugates of $\gamma\zeta$ on $|z|=R$. If $\gamma\zeta$ is a signed root, the preceding bound gives

$$
\frac{\varphi(m)}{[K:\mathbb Q]}\leq [K(\zeta):K]\leq B(R,\rho).
$$

Since $\varphi(m)$ tends to infinity with $m$, the permissible orders of the twists are bounded.

## Multiplying powers of a common radical by a fixed unit

Let $a,b$ be fixed multiplicatively independent algebraic units, and put $E=\mathbb Q(a,b)$. For each positive integer $n$, take any $\alpha_n$ with $\alpha_n^n=a$, and set $\beta_n=b\alpha_n^{k_n}$ for any integer $k_n$. We claim that $[\mathbb Q(\beta_n):\mathbb Q]$ is uniformly bounded whenever $\beta_n$ is a signed root.

Index the logarithmic vectors $A_\sigma=\log|\sigma(a)|$ and $B_\sigma=\log|\sigma(b)|$ by all embeddings of $E$ into $\mathbb C$. Each vector has coordinate sum zero because $a,b$ are units. Dirichlet’s unit theorem identifies these logarithmic images modulo torsion with a lattice, with duplicate coordinates at conjugate complex embeddings. The vectors $A,B$ are linearly independent over $\mathbb R$. Indeed, real collinearity of two lattice vectors would give rational collinearity, hence an integral multiplicative relation modulo torsion and then a relation after raising to the order of the torsion element.

It follows that $M(t)=\max_\sigma(B_\sigma+tA_\sigma)$ is strictly positive for every real $t$. A zero maximum, together with the zero coordinate sum, would give $B+tA=0$. The nonzero vector $A$ has both positive and negative coordinates, so $M(t)$ tends to infinity as $t$ tends to either end of the real line. By continuity $M(t)\geq\delta>0$ for a fixed $\delta$.

Choose an embedding attaining $M(k_n/n)$. Since $\beta_n^n=b^n a^{k_n}\in E$, its $[E(\beta_n):E]$ images under extensions of that embedding are distinct and all have modulus $\exp(M(k_n/n))\geq e^\delta$. Setting $R=e^\delta$ in the Jensen bound gives

$$
[\mathbb Q(\beta_n):\mathbb Q]\leq [E(\beta_n):\mathbb Q]
\leq [E:\mathbb Q]B(R,\rho).
$$

The compositum degree is at least $[\mathbb Q(\alpha_n):\mathbb Q]$, so the degree ratio for any admissible pair of this form is bounded below by the reciprocal of this last constant.

These arguments cover twists and common radicals built from fixed units. The question of a uniform positive lower bound over all signed roots remains open.
