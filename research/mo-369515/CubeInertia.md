# Inertia of the Boolean inclusion form and Chocano's cube form

Alexander Russell

Let $Z=T^{\otimes n}$ with $T=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$. Write $M=Z+Z^{\mathsf T}$ and $N=2^n$. We give the numbers of positive, negative and zero eigenvalues, in that order. For $n\ge1$ the two eigenspaces of bitwise complementation each carry exactly half of every entry in the inertia of $M$.

| Dimension | Positive eigenvalues | Negative eigenvalues | Zero eigenvalues |
| --- | --- | --- | --- |
| $n=2h$, $h\ge1$ | $N/2+2\cdot3^{h-1}$ | $N/2-2\cdot3^{h-1}$ | $0$ |
| $n=2h+1$, $h\ge0$ | $(N+1)/3+3^h$ | $(N+1)/3-3^h$ | $(N-2)/3$ |

The determinant and nullity of this Boolean matrix also follow from the zeta pencil studied by Ballantine, Frechette and Little. The signature argument here comes from a two-dimensional real congruence. [Ballantine, Frechette and Little](https://arxiv.org/abs/math/0403401)

## Congruence to a normal matrix

Put $H=(T+T^{\mathsf T})/2$, $K=(T-T^{\mathsf T})/2$ and $L=H^{-1/2}$. Here $H$ is positive definite and $\det H=3/4$. For a two-dimensional skew matrix $K$, $L^{\mathsf T}KL=(\det L)K$. Thus
$$
L^{\mathsf T}TL=I+\frac1{\sqrt3}\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The matrix on the right is normal, with eigenvalues $(2/\sqrt3)\exp(\pm i\pi/6)$. Tensoring the congruence and adding its transpose preserves inertia. Its symmetric part before division by two has eigenvalues
$$
2(2/\sqrt3)^n\cos\!\left(\frac{\pi(n-2j)}6\right)
$$
with the binomial multiplicities $\binom nj$. Complementation is the tensor power of the coordinate swap. The swap commutes with $H$ and $L$ and interchanges the two complex eigenlines. On tensor eigenvectors it therefore exchanges each sign tuple with its opposite, up to reciprocal nonzero scalars. Each two-element orbit contributes one symmetric and one antisymmetric vector of the same real eigenvalue, proving the assertion about reversal sectors.

For $n$ odd, the cosines above are $0$ or $\pm\sqrt3/2$. Their signs are $2/\sqrt3$ times the cosines themselves. For $n$ even, write $\theta=\pi(n-2j)/6$; the six possible angles modulo $2\pi$ satisfy
$$
\operatorname{sgn}\cos\theta=\tfrac43\cos\theta-\tfrac13\cos(3\theta).
$$
The binomial sum of $\cos(t(n-2j))$ is $(2\cos t)^n$. This gives signature $2\cdot3^{(n-1)/2}$ for odd $n$ and $4\cdot3^{n/2-1}$ for positive even $n$. Even $n$ has zero nullity. For odd $n$, the nonzero-count indicator is $\tfrac43\cos^2\theta$. Summing it gives rank $\tfrac23(2^n+1)$, using $2\cos(\pi/3)=1$. Combining rank and signature yields the table.

## Chocano's finite model of the cube

In Example 3.4, Pedro J. Chocano considers $I^n$, the product of $n$ two-point chains. His form $2Q_{I^n}$ has zero diagonal, entry one for distinct comparable subsets and entry two for incomparable subsets. It is therefore $D=2uu^{\mathsf T}-M$, where $u$ is the all-ones column. If $(p,m,z)$ is the inertia of $M$, then
$$
\operatorname{inertia}(D)=
\begin{cases}
(m+1,p-1,0),&n\text{ even or }n=1,\\
(m+1,p,z-1),&n\ge3\text{ odd}.
\end{cases}
$$
For $n=11$ this gives **441 positive, 926 negative and 681 zero**. The three counts agree with the numerical triple in the paper in the order zero, positive, negative. Figure 5 on page 271 labels that row zero, negative, positive. In that printed column order the correct triple for $I^{11}$ is $(681,926,441)$. [Chocano, Example 3.4 and Figure 5](https://burjcdigital.urjc.es/server/api/core/bitstreams/77f11ba7-f216-4114-ab2d-98657fba1e45/content#page=9)

To prove the update, set $c=T^{-1}T^{\mathsf T}=\left(\begin{smallmatrix}0&-1\\1&1\end{smallmatrix}\right)$ and $C=c^{\otimes n}$. Then $M=Z(I+C)$, $C^3=(-1)^nI$ and $Z^{-1}u=e_1^{\otimes n}$ with $e_1=(0,1)^{\mathsf T}$. When $n$ is positive and even, $(I+C)^{-1}=(I-C+C^2)/2$. Pairing $e_1$, $ce_1$ and $c^2e_1$ with $(1,1)$ gives $1,0,-1$, respectively, so $u^{\mathsf T}M^{-1}u=1$. For $n=1$ direct inversion gives $2/3$. In both cases this scalar $g$ is greater than $1/2$. Split the space into $\mathbb R M^{-1}u$ and the hyperplane $u^\perp$, which are orthogonal for both forms. On the line $-M$ takes the value $-g$ on the chosen generator and $D$ takes $-g+2g^2>0$. On the hyperplane the two forms coincide. This proves the first case. It also gives $\det D=-2^{(2^n+2)/3}$ for positive even $n$ by the determinant lemma.

For odd $n\ge3$, the operator $I-C+C^2$ annihilates $I+C$. Applied to $e_1^{\otimes n}$ it gives
$$
e_1^{\otimes n}-(-1,1)^{\otimes n}+(-1,0)^{\otimes n}\ne0.
$$
For instance, a coordinate with one zero bit and all other bits one gets a nonzero middle contribution. Thus $u\notin\operatorname{im}M$ and some $v\in\ker M$ satisfies $u^{\mathsf T}v=1$. Choose a complement of $\ker M$ and subtract $(u^{\mathsf T}x)v$ from each of its vectors $x$. This moves the complement into $u^\perp$ while preserving the nonsingular form there. The remaining kernel splits as $\mathbb R v$ and $\ker M\cap u^\perp$. On those two spaces the updated form has one positive square and $z-1$ zero directions, respectively.

The verification script independently computes the signs from exact rational characteristic polynomials through dimension 32. In dimension 11 it reconstructs all 2,048 signs using the rational block decomposition. It also compares direct dense forms and both complement sectors through dimension six. [Exact arithmetic verification](check_cube_inertia.gp)
