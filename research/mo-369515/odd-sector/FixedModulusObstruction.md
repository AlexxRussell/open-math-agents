# A fixed-modulus obstruction for eigenvalue 3

Let $V_k^+$ be the symmetric homogeneous polynomials of odd degree $k$ in $x,y$, with the integral monomial-pair basis. Set

$$
A f(x,y)=f(x+y,y)+f(x,x+y).
$$

For every fixed odd prime $p$, the operator $A-3I$ on $V_k^+$ has a nonzero kernel modulo $p$ for all sufficiently large $k\equiv1\pmod4$. More generally, for every fixed positive modulus $m$ there are arbitrarily large $k\equiv1\pmod4$ for which its determinant is divisible by $m$. The proof constructs a kernel vector modulo each prime power dividing $m$ whose reduction modulo that prime is nonzero.

## Invariant polynomials

We use two classical Dickson polynomials in two variables. [Leonard Eugene Dickson, Transactions of the American Mathematical Society 12 (1911), pp. 75–98](https://www.jstor.org/stable/1988736)

For a prime $p$, consider the integer polynomials

$$
\Delta_p=x^p y-xy^p,\qquad
D_p=\sum_{i=0}^{p}x^{(p-1)(p-i)}y^{(p-1)i}.
$$

The geometric-sum identity gives the exact relation

$$
\Delta_p D_p=x^{p^2}y-xy^{p^2}.
$$

Over $\mathbb F_p$, Frobenius shows that both $\Delta_p$ and $x^{p^2}y-xy^{p^2}$ transform by the determinant under any invertible linear substitution over $\mathbb F_p$. Indeed, for $u=ax+by$ and $v=cx+dy$, one has $u^{p^j}v-uv^{p^j}=(ad-bc)(x^{p^j}y-xy^{p^j})$ for $j=1,2$. Cancelling the nonzero factor $(ad-bc)\Delta_p$ gives invariance of $D_p$.

The two shears have determinant $1$, while the swap has determinant $-1$. For odd $p$, both $\Delta_p^2$ and $D_p$ are therefore invariant under the three substitutions modulo $p$. For $p=2$ one can use $\Delta_2$ itself and $D_2$, since the swap sign is $1$ in characteristic two. Write $H_p=\Delta_p^2$ when $p$ is odd and $H_2=\Delta_2$. Both $H_p$ and $D_p$ have highest $x$-degree coefficient $1$.

For $e\ge1$, put $h=p^{e-1}$. The two powers $H_p^h$ and $D_p^h$ are invariant modulo $p^e$. The lifting step uses the binomial expansion: two integer polynomials congruent modulo $p^a$ have $p$th powers congruent modulo $p^{a+1}$ for $a\ge1$.

## Kernel vectors and admissible degrees

Since $A(x+y)=3(x+y)$, the polynomial

$$
f=(x+y)H_p^{ha}D_p^{hb}\qquad(a,b\ge0)
$$

gives a symmetric eigenvector modulo $p^e$ of degree

$$
k=1+h(s_pa+t_pb),\qquad
(s_p,t_p)=\begin{cases}(2(p+1),p(p-1))&p\text{ odd},\$3,2)&p=2.\end{cases}
$$

It has highest $x$-degree coefficient $1$, so its reduction modulo $p$ is nonzero. Invariance under the swap modulo $p^e$ puts it in the reduction of the integral symmetric lattice, since the coefficients of each paired monomial agree modulo $p^e$. Multiplying the kernel equation by the adjugate of $A-3I$ now shows that its determinant vanishes modulo $p^e$: the resulting scalar equation on the indicated unit coefficient gives the asserted divisibility.

Let $g_p=\gcd(s_p,t_p)$, equal to $\gcd(4,p-1)$ for odd $p$ and to $1$ for $p=2$. Put $S_p=s_p/g_p$ and $T_p=t_p/g_p$. Every integer $N\ge(S_p-1)(T_p-1)$ has the form $aS_p+bT_p$ with $a,b\ge0$. Choose $0\le b<S_p$ with $bT_p\equiv N\pmod{S_p}$. Then $N-bT_p$ is a multiple of $S_p$ at least $-(S_p-1)$, so it is nonnegative.

Thus the kernel vector exists for every degree satisfying

$$
k\equiv1\pmod{g_pp^{e-1}},\qquad k\ge1+g_pp^{e-1}(S_p-1)(T_p-1).
$$

For an odd prime with $e=1$, this includes all sufficiently large $k\equiv1\pmod4$. For a fixed modulus $m$, impose the single progression

$$
k\equiv1\pmod{\operatorname{lcm}(4,\{g_pp^{e-1}:p^e\parallel m\})}
$$

and take $k$ beyond the finitely many thresholds. Each prime power dividing $m$ divides the same integer determinant. In particular, a fixed finite list of odd-prime rank tests cannot resolve eigenvalue 3 in any sufficiently large degree of the remaining class. Fixed prime-power tests also have a common infinite progression where they cannot resolve it.

For a fixed prime, the modular kernels can grow even though the characteristic-zero kernel is conjectured to vanish for all $k>1$ here. Each representation of the displayed degree by $(a,b)$ gives an independent vector over $\mathbb F_p$, since its least $y$-exponent is $2a$ for odd $p$ and $a$ for $p=2$. Indeed, distinct representations have distinct values of $a$, and the coefficient in that least $y$-degree is $1$. Along the residue class $k\equiv1\pmod{g_p}$, the count of representations is $\frac{(k-1)g_p}{s_p t_p}+O(1)$ for fixed $p$.
