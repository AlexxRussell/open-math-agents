# Smith normal form of the Boolean zeta pencil

Let $Z_n$ be the inclusion matrix on the subsets of an $n$-element set. Take integers $a,b$, set $g=\gcd(|a|,|b|)$, and first suppose $g>0$. Put $u=a/g$, $v=b/g$. The following entries, each multiplied by $g$, give the Smith normal form over $\mathbb Z$ of $aZ_n+bZ_n^{\mathsf T}$ in divisibility order. A superscript in parentheses denotes repetition.

| Rank parameter | Multiplicity | Smith entries before multiplication by $g$ |
|---|---:|---|
| $n$ even | $m=(2^n-1)/3$ | $1^{(2m)},\ \lvert u+v\rvert,\ \lvert u^3+v^3\rvert^{(m)}$ |
| $n$ odd | $m=(2^n-2)/3$ | $1^{(2m+1)},\ u^2+uv+v^2,\ \lvert u^3-v^3\rvert^{(m)}$ |

When $a=b=0$ every entry is zero. In particular for $a=b=1$ the even-dimensional cokernel is $(\mathbb Z/2)^{(2^n+2)/3}$, while the odd-dimensional cokernel is $\mathbb Z/3\oplus\mathbb Z^{(2^n-2)/3}$. Ballantine, Frechette and Little evaluated the determinant of this pencil. The integer decomposition below determines the torsion invariant factors, including the single factor of three in every odd dimension. [Ballantine, Frechette and Little, §4](https://mathcs.holycross.edu/~sfrechet/zeta_posets.pdf#page=11)

## An integral cyclic basis

Write $t=\begin{pmatrix}1&1\\0&1\end{pmatrix}$ and $B=-t^{-1}t^{\mathsf T}=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$. In bit order $Z_n=t^{\otimes n}$, so multiplication on the left by its integral inverse gives the equivalent pencil $aI+(-1)^n bB^{\otimes n}$. The identity $B^3=I$ makes $L=\mathbb Z^2$ an integral module for the cyclic group $G=\langle B\rangle$ of order three.

Let $H=B\otimes B$. In the order $00,01,10,11$ take
$$
u_0=(0,1,-1,0),\qquad v_0=(0,0,1,0).
$$
Direct multiplication gives $Hu_0=u_0$, $Hv_0=(0,-1,0,1)$ and $H^2v_0=(1,-1,0,0)$. The four columns $u_0,v_0,Hv_0,H^2v_0$ have determinant $-1$. This proves the integral splitting
$$
L\otimes L \simeq \mathbb Z\oplus\mathbb Z[G].
$$
Furthermore $\mathbb Z[G]\otimes L$ with diagonal action is two copies of the regular module. The integral map $h\otimes z\mapsto h\otimes h^{-1}z$ transfers the action entirely to the first factor. Induction now gives $L^{\otimes n}\simeq\mathbb Z\oplus\mathbb Z[G]^m$ for even $n$, and $L\oplus\mathbb Z[G]^m$ for odd $n$, with $m$ as in the table. This also includes $n=0$ with the trivial lattice. Hille and Müller use the associated Coxeter tensor products and cyclic characters in their calculation of Coxeter polynomials. [Hille and Müller, §2](https://arxiv.org/abs/1206.1152)

## Smith reduction of the blocks

Remove the common factor $g$. On each regular summand the generator is the cyclic permutation matrix $P$ of size three. For $\epsilon=(-1)^n$ the matrix $uI+\epsilon vP$ has entries with gcd one. Its two-row minors include $u^2$ and $v^2$ up to sign, hence also have gcd one. Its determinant is $u^3+\epsilon v^3$. These statements give the Smith entries $1,1,\lvert u^3+\epsilon v^3\rvert$, including the singular case.

In even degree the remaining rank-one block is $u+v$. In odd degree the remaining matrix is $uI-vB$, whose entries have gcd one and determinant $u^2+uv+v^2$. Each of these final factors divides the cubic factor of the corresponding parity. Assembling the blocks and restoring $g$ proves the table.

There is also a polynomial specialization. Over $\mathbb Z[X]$, the pencil $XZ_n+Z_n^{\mathsf T}$ has a diagonal form in divisibility order given by the same table with $u=X,v=1$ and monic factors in place of absolute values. Indeed each cyclic block has unit entries and a two-row minor equal to a unit, so two integral polynomial elimination steps give diagonal $1,1,X^3+\epsilon$. More explicitly, its consecutive off-diagonal entries are units and the three cyclic relations eliminate two generators, leaving that single relation on the third. The odd exceptional block similarly eliminates one generator using its unit off-diagonal. These eliminations give invertible polynomial row and column operations.

The accompanying PARI/GP check starts from the actual subset-inclusion matrices and computes their integer Smith forms. [Independent Smith-form checks](check_boolean_pencil.gp)
