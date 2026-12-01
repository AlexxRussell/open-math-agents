# At least $n+1$ factors in the symmetrized Boolean zeta matrix

Alexander Russell

Let $Z_n$ be the inclusion matrix of the subsets of an $n$-element set, with entry $1$ when the row subset is contained in the column subset, and put $M_n=Z_n+Z_n^{\mathsf T}$. Let $d(n)$ count the distinct monic irreducible factors of $\det(xI-M_n)$ over $\mathbb Q$.

**Theorem.** For every $n\ge2$, $d(n)\ge n+1$. More precisely, every factor in dimension $n$ persists in dimension $n+2$, and at least two distinct new factors appear at each step $n\mapsto n+2$, including $n=0,1$.

René Marczinzik conjectured equality. The upper bound $d(n)\le n+1$ remains open. Richard Stanley pointed out the symmetric-group decomposition and the additional complement symmetry in comments on the original question. The project participants CydeWeys and dtcrb also used the tensor description. The argument below uses the positive and negative ends of the spectrum to separate two rational factors. [Original question and Stanley's comments](https://mathoverflow.net/questions/369515)

## Persistence

In the binary-word basis,
$$
T=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad Z_n=T^{\otimes n}.
$$
Both $T^{\otimes2}$ and $(T^{\mathsf T})^{\otimes2}$ fix $w=e_0\otimes e_1-e_1\otimes e_0$, since $\det T=1$. The injection $x\mapsto x\otimes w$ therefore intertwines $M_n$ and $M_{n+2}$ over $\mathbb Q$. Extending a basis of its image to a basis of the ambient space shows $\det(xI-M_n)\mid\det(xI-M_{n+2})$.

## Two eigenvalues outside the older spectrum

Write $\phi=(1+\sqrt5)/2$ and take the unit vectors
$$
u=\frac{(\phi,1)^{\mathsf T}}{\sqrt{1+\phi^2}},\qquad
v=\frac{(1,\phi)^{\mathsf T}}{\sqrt{1+\phi^2}}.
$$
They satisfy $Tv=\phi u$ and $T^{\mathsf T}u=\phi v$. The other singular value is $\phi^{-1}$ by $\det T=1$. Thus every eigenvalue of $M_{n-2}$ has absolute value at most $2\phi^{n-2}$, by the tensor product rule for the operator norm and the triangle inequality.

Set $s=\langle u,v\rangle=2/\sqrt5$, $\delta=v^{\mathsf T}Tu/\phi>0$, $U=u^{\otimes n}$ and $V=v^{\otimes n}$. Let $J$ complement every bit. Then $J$ interchanges $U$ and $V$, interchanges $Z_n$ with $Z_n^{\mathsf T}$ by conjugation, and commutes with $M_n$. For $n\ge1$ both $U+V$ and $U-V$ are nonzero. Their Rayleigh quotients are
$$
R_+=\phi^n\frac{2s^n+1+\delta^n}{1+s^n},\qquad
R_-=\phi^n\frac{2s^n-1-\delta^n}{1-s^n}.
$$
Indeed, the two diagonal pairings with $Z_n$ are $(\phi s)^n$ and the two crossed pairings are $\phi^n$ and $(\phi\delta)^n$. The squared norms are $2(1\pm s^n)$.

The largest eigenvalue $\lambda_+$ is at least $R_+>\phi^n>2\phi^{n-2}$. For $n\ge16$, we have $s^n\le(4/5)^8<3/16$. The function $(1-2z)/(1-z)$ decreases on $[0,1)$ and equals $10/13$ at $z=3/16$. Also $2/\phi^2=3-\sqrt5<10/13$, since $5\cdot13^2>29^2$. Hence $R_-<-2\phi^{n-2}$. The least eigenvalue $\lambda_-$ of $M_n$ restricted to the antisymmetric sector $J=-I$ satisfies $\lambda_-\le R_-$ by the variational principle. Both eigenvalues are outside the entire older spectrum.

## Why the factors differ

The real symmetric matrix $M_n$ is nonnegative and $(M_n)^2$ is strictly positive, since the empty subset is comparable with every subset. Perron–Frobenius gives simplicity of $\lambda_+$ and a strictly positive eigenvector. Complementing its coordinates gives another positive eigenvector of the same norm, so simplicity implies that $J$ fixes it. In particular $\lambda_+$ is absent from the antisymmetric sector.

Let $p_+$ and $p_-$ be the rational minimal polynomials of $\lambda_+$ and $\lambda_-$. Each divides the characteristic polynomial in dimension $n$. Neither divides the characteristic polynomial in dimension $n-2$, since that would make the corresponding real number an old eigenvalue. The antisymmetric sector has a rational basis of differences of complementary standard basis vectors. Its characteristic polynomial over $\mathbb Q$ is divisible by $p_-$. If $p_+=p_-$, then $\lambda_+$ would also be a root of that sector's characteristic polynomial, which contradicts simplicity and symmetry of the positive eigenvector. This proves $d(n)\ge d(n-2)+2$ for $n\ge16$.

## Exact initial dimensions

Over $\mathbb Q$, the decomposition of $(\mathbb Q^2)^{\otimes n}$ under $\mathrm{SL}_2$ contains $\binom nj-\binom n{j-1}$ copies of the symmetric power of degree $k=n-2j$, for $0\le j\le\lfloor n/2\rfloor$, with $\binom n{-1}=0$. This follows by induction from the Clebsch–Gordan rule for tensoring a symmetric power with the defining two-dimensional representation. Since both shears have determinant one, the same decomposition applies to their sum. In the monomial basis the block in degree $k$ has entries
$$
B_k(i,j)=\binom ji+\binom{k-j}{k-i}\qquad(0\le i,j\le k)
$$
with out-of-range binomial coefficients zero.

The accompanying PARI/GP calculation factors each $\det(xI-B_k)$ exactly over $\mathbb Q$ for $0\le k\le15$, then takes the union for each parity. In dimensions $0,1,\ldots,15$ the respective counts are $1,2,\ldots,16$. It also compares the reconstructed characteristic polynomial with the full inclusion matrix through dimension six. These counts and persistence give the two-factor increment in every remaining dimension, and induction on each parity proves the theorem. [Exact calculation](check_factor_lower.gp)

## Kernel-checked proof for every dimension

The standalone source proves the complete inequality for all natural $n$ using the project's original rational matrix. It imports Mathlib and the original statement. Lean verifies the exact small initial cases, the antisymmetric and symmetric estimates in the intermediate range, and the two-factor induction, using only the standard axioms. The rational computation above gives a shorter independent treatment of the initial range. [Complete Lean proof](FactorCountLowerBound.lean)

The trial-vector formulas and the older spectral bound are also available separately. [Portable proof of the bounds](VerifiedBooleanTrial.lean) · [Project statement bridge](OfficialBooleanTrial.lean)
