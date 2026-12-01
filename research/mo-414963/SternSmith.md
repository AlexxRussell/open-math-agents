# Smith normal form of Amdeberhan’s Stern matrix

Let $M(r)$ be the $(r+1)$-by-$(r+1)$ integer matrix from Tewodros Amdeberhan’s question about Stern’s diatomic sequence. Its Smith normal form for every $r\ge0$ is
$$
\operatorname{diag}\left(
\underbrace{1,\ldots,1}_{r-\lfloor r/3\rfloor},
\underbrace{2,\ldots,2}_{1+\lfloor r/3\rfloor}
\right).
$$
In particular, the integer cokernel is an elementary abelian $2$-group of rank $1+\lfloor r/3\rfloor$. The original question asks for the determinant. [Amdeberhan’s question](https://mathoverflow.net/questions/414963/determinants-associated-with-sterns-diatomic-sequence)

## Cyclic substitutions and the folded matrix

Take the free $\mathbb Z$-module $V$ of binary forms of degree $2r$, and let $Jf(x,y)=f(y,x)$. Set $U=V/(J-I)V$. The classes of $x^{2r-i}y^i$ for $0\le i\le r$ form a basis of $U$, since taking the quotient identifies complementary monomials. This does not require division by 2.

Define
$$
\begin{aligned}
(\Phi f)(x,y)&=f(x,x+y)+f(x+y,y),\\
(Sf)(x,y)&=f(-y,x),\\
(Cf)(x,y)&=f(x+y,-x).
\end{aligned}
$$
The operator $\Phi$ commutes with $J$, and its action on $U$ has matrix $M(r)^{\mathsf T}$. To see the latter, the coefficient of $x^{2r-j}y^j$ in $\Phi(x^{2r-i}y^i)$ is $\binom{i}{j}+\binom{2r-i}{2r-j}$. Folding adds $\binom{2r-i}{j}$ for $j<r$ and does not add a second term for $j=r$. The signed swap $S$ acts on $U$ by the diagonal entries $(-1)^i$.

On $V$ we have $\Phi S=C+C^2$. Indeed, the two substitutions are $(x+y,-x)$ and $(y,-(x+y))$. Also $C^3 f(x,y)=f(-x,-y)=f(x,y)$. Thus $\Phi S$ satisfies
$$
(C+C^2)^2=C+C^2+2I.
$$
It preserves the relation space $(J-I)V$ because $JCJ=C^{-1}$ on $V$. Consequently its matrix $D=M(r)^{\mathsf T}\operatorname{diag}((-1)^i)$ also satisfies
$$
D(D-I)=2I.
$$
It follows that the image of $D$ contains twice every integer vector. Every Smith invariant of $D$ therefore divides 2. Transposing a matrix and multiplying by the integral signed diagonal preserve its Smith invariants, so the same holds for $M(r)$.

## Multiplicity of the even invariant

For completeness, the cyclic substitutions also give the multiplicity directly. In the complexified space, let $u$ be a linear form on which $C$ acts by a primitive sixth root $\lambda$, and choose $v=Ju$. The identity $JCJ=C^{-1}$ holds on linear forms as well, so $v$ has eigenvalue $\lambda^{-1}$. On the monomial $u^{2r-i}v^i$ the action of $C$ is multiplication by $\lambda^{2r-2i}$. Hence $C+C^2$ acts by 2 exactly for $i\equiv r\bmod 3$, and by $-1$ for the other monomials.

In these coordinates $J$ swaps $u^{2r-i}v^i$ with $u^iv^{2r-i}$. The indices $i=r+3k$ with $|k|\le\lfloor r/3\rfloor$ have $1+\lfloor r/3\rfloor$ orbits under this swap. Each orbit gives one eigenvector of the quotient operator with eigenvalue 2. All other quotient eigenvalues are $-1$. Thus $|\det D|=2^{1+\lfloor r/3\rfloor}$, yielding the stated number of invariant factors equal to 2.

Equivalently, one can perform the orbit count in characteristic two. Over $\mathbb F_4$, the two linear eigenvalues become primitive third roots and the condition on $i$ is still $i\equiv r\bmod 3$. Quotienting by the swap identifies each orbit as before. Exactly those orbits then contribute to the kernel, so
$$
\operatorname{rank}_{\mathbb F_2}(M(r)\bmod 2)=r-\lfloor r/3\rfloor.
$$

The two shears and finite-order substitutions are those studied by Stanley and Speyer for the Stern sequence. [Stanley](https://arxiv.org/abs/1901.04647) · [Speyer](https://arxiv.org/abs/1901.06301)

## Reproducing the finite checks

Run the accompanying Python 3 script without external dependencies. It uses exact integer arithmetic to check the signed quadratic identity, the determinant formula, and the mod-two ranks. Together the determinant and mod-two rank check every Smith invariant in the tested exact range.

The integral matrix identity and the image inclusion are kernel-checked in the same source as the determinant. [Lean proof](AmdeberhanDeterminant.lean) · [Verification script](check_stern_smith.py)
