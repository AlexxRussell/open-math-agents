# A modulo-four restriction on odd-degree Stern eigenvalues

Use $A=T+T^{\mathsf T}$ for the sum of the two shears on binary forms of degree $k$, and $J$ for exchange of the variables. If $k$ is odd and an odd integer $\lambda$ is an eigenvalue on the sector $J=\epsilon$, where $\epsilon\in\{1,-1\}$, then

$$
\lambda\equiv -\epsilon\pmod4.
$$

Consequently $3$ is absent from the antisymmetric sector in every odd degree. The modulo-five certificate in [OddSectorModFive.md](OddSectorModFive.md) excludes $3$ from the symmetric sector when $k\equiv3\pmod4$. Together these give complete exclusion for every $k\equiv3\pmod4$.

## Reduction to a square-zero operator

Work on the homogeneous polynomial lattice over $\mathbb Z_{(2)}$, the rationals with odd denominator. Let $C=T^{-1}T^{\mathsf T}$, so $C^3=-I$ as a two-by-two matrix. We use the action $g f(u)=f(g^{\mathsf T}u)$ throughout. Thus $C^3$ acts by $-1$ in odd degree. Define

$$
P=(I-C+C^2)/3,\qquad Q=I-P,\qquad R=Q(A+J)Q.
$$

The relation $CP=-P$ gives $P^2=P$. Since $JCJ=C^{-1}$ and $C^3=-I$ on odd forms, $J$ commutes with $P$. Also $AP=0$, because $A=T(I+C)$ and $(I+C)(I-C+C^2)=I+C^3$.

Suppose $Af=\lambda f$ and $Jf=\epsilon f$. An eigenvector over $\mathbb R$ gives one over $\mathbb Q$ by Gaussian elimination. Take $f$ with primitive integer coefficients. The reduction of $Qf$ modulo $2$ is nonzero. Otherwise $f\equiv Pf\pmod2$, which would imply $Af\equiv0\pmod2$ and contradict the oddness of $\lambda$. Applying $R$ to $Qf$ gives

$$
R(Qf)=Q(A+J)(f-Pf)=(\lambda+\epsilon)Qf.
$$

We now show that $R$ maps the lattice into twice the lattice and that the reduction of $R/2$ modulo $2$ is square zero. If $\lambda+\epsilon\equiv2\pmod4$, the displayed equation would then give a nonzero vector on which that square-zero operator acts as the identity. Thus $\lambda+\epsilon\equiv0\pmod4$.

## Computing the divided operator

When $k=2r+1$, a form has a unique expression

$$
xF(x^2,y^2)+yG(x^2,y^2)
$$

for homogeneous degree-$r$ forms $F,G$. Hence over $\mathbb F_2$ the odd-degree space is the tensor product of the two-dimensional space of linear forms with the degree-$r$ space, where the latter acts on $x^2,y^2$. Use $\rho_r$ for the usual action on the degree-$r$ forms.

Expand $R$ as a linear combination of substitutions modulo $4$. The group algebra expression to expand is

$$
(2I+3C+C^2)(T+T^{\mathsf T}+J)(2I+3C+C^2),
$$

because $1/3=3$ modulo $4$. Group the matrices in its expansion by reduction $g$ modulo $2$. If $g_0$ is the lift with entries $0$ or $1$, each of the matrices in this group can be written uniquely modulo $4$ as $g_0+2D$. For the change from $g_0$ to $g_0+2D$, every squared substitution argument is unchanged modulo $4$. The external linear factors change by twice the corresponding linear form from $D$. After division by $2$ and reduction modulo $2$, the difference between the two substitutions is therefore the operator $D\otimes\rho_r(g)$.

Let $s_g$ be the sum of coefficients in the group and $d_g$ the sum of the matrices $D$ weighted by those coefficients. Direct matrix multiplication gives this table. The first column is modulo $2$, the second modulo $4$, and the third modulo $2$.

| $g$ | $s_g$ | $d_g$ |
| --- | --- | --- |
| $J$ | $0$ | $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ |
| $T$ | $0$ | $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ |
| $T^{\mathsf T}$ | $0$ | $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ |
| all other matrices | $0$ | $0$ |

The arithmetic is reproducible by `python3 verify_two_adic.py`. Since $s_g=0$ modulo $4$ in every group, the common substitution by $g_0$ contributes zero modulo $4$. The remaining terms are multiples of $2$ with the stated divided reduction. Consequently $R/2$ modulo $2$ is

$$
\begin{pmatrix}1&1\\1&1\end{pmatrix}\otimes
\bigl(\rho_r(T)+\rho_r(T^{\mathsf T})+\rho_r(J)\bigr).
$$

The two-by-two factor squares to zero over $\mathbb F_2$, so the whole operator squares to zero. This proves the congruence.

## Exact check through degree 501

The two congruences leave only the symmetric sector in degrees $k\equiv1\pmod4$. For each $k=5,9,\ldots,501$, `verify_odd_bound.gp` computes the determinant at $3$ for that sector modulo $1009$. In the basis indexed by $j=0,\ldots,(k-1)/2$ consisting of $x^{k-j}y^j+x^jy^{k-j}$, the $(i,j)$ entry of the matrix before subtracting $3I$ is

$$
\binom ji+\binom{k-j}{k-i}+\binom{k-j}i+\binom j{k-i}.
$$

All 125 residues are nonzero, so every block in this range with $k>1$ excludes $3$. Replay with `gp -fq -s 96000000 verify_odd_bound.gp`. The output `odd_bound_results.txt` lists each degree, modulus, and nonzero determinant residue. The residue in degree $501$ is $797$.

The degree-one block is $\begin{pmatrix}2&1\\1&2\end{pmatrix}$ and has one copy of the eigenvalue $3$. In Boolean dimension $n=2h+1$, the rational tensor representation contains $\binom{2h+1}{h}-\binom{2h+1}{h-1}=\mathrm{Cat}_{h+1}$ copies of this block. Therefore the Boolean eigenvalue $3$ has exactly that multiplicity for every odd $n\le501$.
