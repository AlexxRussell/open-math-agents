# Rotation and dilation in the Stern blocks

The sum of the two shears on binary forms admits an explicit factorization as the product of a rotation sum and a positive dilation. This gives the inertia of each symmetric-power reversal sector. It also expresses the remaining eigenvalue-3 problem as a difference of two simple self-adjoint operators. The symmetric-power shears occur in the work of Stanley and Speyer. [Stanley, arXiv:1901.04647](https://arxiv.org/abs/1901.04647), [Speyer, JIS 25 (2022), Article 22.6.6](https://cs.uwaterloo.ca/journals/JIS/VOL25/Speyer/speyer5.html)

Use binary coordinates $u=x+y$ and $w=(x-y)/\sqrt3$. The matrices of the two substitutions $(x,y)\mapsto(x+y,y)$ and $(x,y)\mapsto(x,x+y)$ in these coordinates are, respectively,

$$
\begin{pmatrix}3/2&-\sqrt3/2\\1/(2\sqrt3)&1/2\end{pmatrix}
  =D R_{\pi/6},\qquad
\begin{pmatrix}3/2&\sqrt3/2\\-1/(2\sqrt3)&1/2\end{pmatrix}
  =D R_{-\pi/6},\qquad
D=\operatorname{diag}(\sqrt3,1/\sqrt3),
$$

where $R_\theta$ is the real rotation by $\theta$. On homogeneous polynomials of degree $k$, let $A f(x,y)=f(x+y,y)+f(x,x+y)$. In $(u,w)$ coordinates the reversal $x\leftrightarrow y$ is $w\mapsto-w$. Rotation is orthogonal for the symmetric-tensor inner product, and the positive diagonal substitution by $D$ is self-adjoint in that inner product. Both the sum of the rotations and the diagonal substitution preserve the reversal sectors. With $D_0$ the substitution operator for $D$, the operator $A$ is $BD_0$, where $B$ is the sum of the two rotation substitutions. It is similar to $D_0^{1/2}BD_0^{1/2}$, so the inertia on each sector is that of $B$. For each positive frequency $m\in\{k,k-2,\ldots\}$ the basis forms

$$
(u^2+w^2)^{(k-m)/2}\Re (u+iw)^m,\qquad
(u^2+w^2)^{(k-m)/2}\Im (u+iw)^m
$$

have reversal signs $+1,-1$, respectively, and both have rotation-sum eigenvalue $2\cos(m\pi/6)$. In even degree, the zero-frequency form $(u^2+w^2)^{k/2}$ adds one positive eigenvalue to the symmetric sector. In odd degree the two sectors have equal inertia.

For the outstanding degree class $k=4r+1$, restrict to the symmetric sector. Let $K$ be the sum of rotations on this sector divided by $\sqrt3$, with eigenvalues $+1,0,-1$ as above. Let $D_0$ be the substitution operator for the diagonal matrix $D$. In the monomial basis $u^{k-2j}w^{2j}$, $0\le j\le2r$, it has diagonal entries $3^{(k-4j)/2}$. The polynomial substitution by $D R_\theta$ acts by first applying the operator for $D$ and then the one for $R_\theta$; thus $A=\sqrt3 K D_0$ in these coordinates. The eigenvalue equation $Af=3f$, after the invertible change $g=D_0f$, is exactly

$$
\left(K-\operatorname{diag}(9^{j-r})_{j=0}^{2r}\right)g=0.
$$

Both terms of this difference are self-adjoint for the same symmetric-tensor inner product. Nonsingularity of the difference for $r\ge1$ would give the remaining part of the eigenvalue-3 multiplicity conjecture.


For $r\ge1$, at most $r$ eigenvalues of the symmetric block can lie in $[3,\infty)$, counting multiplicities. In the symmetric-tensor inner product, the quadratic form of $K-\operatorname{diag}(9^{j-r})$ is nonpositive on the $(r+1)$-dimensional span of the monomials with $j\ge r$, since $K\le I$ and the indicated diagonal entries are at least $1$. Equality there would require a multiple of the single monomial $u^{2r+1}w^{2r}$ in the $+1$ eigenspace of $K$. This monomial vanishes at $(1,0)$, but its image under $K$ is positive there, by evaluating both rotations. Hence the quadratic form is strictly negative on that span except at zero. The difference is congruent, up to a positive scalar, to the symmetric representative of $A-3I$. The inertia bound follows because the whole symmetric sector has dimension $2r+1$.
