# Eigenvalue multiplicities for the symmetrized Boolean zeta matrix

Let $Z_n$ have rows and columns indexed by subsets of $[n]$, with entry $1$ when the row is contained in the column and $0$ otherwise. Write $M_n=Z_n+Z_n^\mathsf T$, and let $m_n(a)$ be the multiplicity of $a$ in its characteristic polynomial. For $n=2h\ge 2$,

$$
\begin{aligned}
m_n(-1)&=\frac{2^n-4}{6},&
m_n(1)&=\frac{2^n-4}{6}+\mathrm{Cat}_h,\\
m_n(-2)&=0,&
m_n(2)&=\mathrm{Cat}_h,\\
\det M_n&=2^{(2^n+2)/3},&
\mathrm{Cat}_h&=\frac{1}{h+1}\binom{2h}{h}.
\end{aligned}
$$

This proves the Catalan multiplicity asked for in Question 2. In odd dimensions $n=2h+1$, the nullity is $(2^n-2)/3$, the multiplicity of $1$ is $\binom{2h+1}{h}$, the eigenvalue $-1$ is absent, and $m_n(3)\ge\mathrm{Cat}_{h+1}$. This argument leaves the reverse inequality for $m_n(3)$ and the general count of distinct irreducible factors open. Richard Stanley identified the symmetric-group isotypic decomposition behind the block calculation. [MathOverflow 369515](https://mathoverflow.net/questions/369515/factorisation-of-a-polynomial-from-the-boolean-algebra)

The lower bound of Question 1 now follows in all dimensions. Exact finite-field certificates give equality through dimension 1024 and the predicted odd multiplicity of Question 3 through dimension 1023. [Irreducibility certificates and all finite multiplicities](FactorCertificates.md) [Factor-count proof](FactorCountLowerBound.md) · [Odd multiplicity and exact checks](odd-sector/OddSectorModFour.md)

The earlier Left to Solve note by CydeWeys also identifies the tensor decomposition and order-six matrix and connects them to the Catalan multiplicities. The public note ends before giving details of that connection. The earlier note by dtcrb reports independent factor-count checks through $n=125$. The proof here gives a determinant identity and an eigenspace calculation for the exact even multiplicities. [Left to Solve notes #434684 and #473365](https://lefttosolve.com/api/desk/board?problem=mo-369515&since=0)

The two monomial substitution operators in each symmetric-power block also occur in Richard Stanley's work on Stern's triangle. Section 3 of his preprint states the corresponding multiplicity conjectures for the symmetric quotient. David Speyer proves the conjectured multiplicities are lower bounds and identifies the order-six and order-four operators behind the eigenspaces. A section below recovers the proposed exact multiplicities from this note's eigenspace calculation. Ballantine, Frechette, and Little previously proved the even determinant formula and odd singularity. Their determinant of the pencil $xZ_n+yZ_n^\mathsf T$ also gives the odd nullity. [Richard Stanley, arXiv:1901.04647](https://arxiv.org/abs/1901.04647), [David Speyer, JIS 25 (2022), Theorem 2](https://cs.uwaterloo.ca/journals/JIS/VOL25/Speyer/speyer5.html), [Ballantine, Frechette, and Little, §4](https://mathcs.holycross.edu/~sfrechet/zeta_posets.pdf#page=14)

The integer pencil has an explicit Smith normal form for every pair of integer coefficients. A separate calculation over $\mathbb F_5$ excludes eigenvalue $3$ from one reversal sector in each odd-degree block and bounds its multiplicity in the other sector. [Boolean pencil Smith form](BooleanPencilSmith.md), [Odd-sector eigenvalue 3 bounds](odd-sector/OddSectorModFive.md)

## A determinant identity for even $n$

For the bit basis $e_0,e_1$, set

$$
t=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
c=t^{-1}t^\mathsf T=\begin{pmatrix}0&-1\\1&1\end{pmatrix},\qquad
s=ct^{-1}=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

The subset indexing gives $Z_n=t^{\otimes n}$. In this proof capital letters denote tensor powers of these two-dimensional operators, so $T=t^{\otimes n}$, $C=c^{\otimes n}$, and $S=s^{\otimes n}$. With $N=2^n$,

$$
M_n=T(I+C),\qquad S(M_n-xI)=C+C^2-xS.
$$

Here $c^3=s^2=-I$. For even $n$, the operator $P=(I+C+C^2)/3$ projects onto $W=\ker(C-I)$, and $S$ is a self-adjoint involution. Their relevant ranks are

$$
r=\operatorname{rank}P=\frac{N+2}{3},\qquad
\operatorname{rank}\frac{I\pm S}{2}=\frac{N}{2}.
$$

For the first identity, the traces of $c,c^2$ are $1,-1$, respectively. For the second, $\operatorname{tr}s=0$. The trace of a tensor product is the product of the traces.

Let $K=P S|_W$ and $e=N/2-r=(N-4)/6$. Then

$$
\boxed{\quad\det(xI-M_n)=(x^2-1)^e\det\bigl((x^2+2)I_W-3xK\bigr).\quad}
$$

Indeed, $S(M_n-xI)=3P-I-xS$, and $\det S=(-1)^{N/2}=1$ for even $n\ge2$. For $x^2\ne1$, the inverse of $-I-xS$ is $(-I+xS)/(1-x^2)$. Factor $-I-xS$ from $3P-I-xS$ and use $\det(I+AB)=\det(I+BA)$ with the maps between $W$ and the full space. This gives

$$
\det(3P-I-xS)=
 (1-x^2)^{N/2}\det\left(\frac{-(x^2+2)I_W+3xK}{1-x^2}\right).
$$

The total sign after replacing $1-x^2$ by $-(x^2-1)$ is $(-1)^{e+r}=(-1)^{N/2}=1$. The polynomial identity extends to $x=\pm1$. If $F$ denotes the determinant factor in the box, then $F(2/x)=(2/x^2)^r F(x)$. This pairs each root $a\ne0$ of $F$ with $2/a$, preserving multiplicity.

Any rational eigenvalue of an integer matrix is an integer. For a rational eigenvalue outside $\{1,-1\}$, its paired number $2/a$ is also an integer, so $a$ divides $2$. Together with the multiplicities below, this gives the complete rational spectrum $\{1,2\}$ in dimension two and $\{-1,1,2\}$ in every larger even dimension.

## The eigenspaces for $1$ and $-1$

Write $Q_\pm=(I\pm S)/2$. For $\epsilon\in\{1,-1\}$, the eigenvalue equation for $M_n$ at $\epsilon$ is equivalent to $3Pv=2Q_\epsilon v$. Let $U_\epsilon=\operatorname{im}P\cap\operatorname{im}Q_\epsilon$.

* If $v\in U_{-1}$, then $Cv=v$ and $Sv=-v$, so $T^{-1}v=C^{-1}Sv=-v$. The triangular matrix $T^{-1}$ has every diagonal entry $1$, so $U_{-1}=0$. The same argument for common fixed vectors of $C^\mathsf T$ and $-S$ uses $(T^{-1})^\mathsf T=S^\mathsf T(C^\mathsf T)^{-1}$, another unipotent matrix.
* $U_1$ is the common fixed space $U$ of $T,T^\mathsf T$. The identities $T^{-1}=C^{-1}S$ and $T^\mathsf T=TC$ prove this, and they also give $\operatorname{im}P^\mathsf T\cap\operatorname{im}Q_1=U$ by transposition and $S^\mathsf T=S$.

If $3Pv=2Q_1v$, then $w=Pv$ belongs to $U$ and $Q_1v=3w/2$. Because $P^\mathsf T w=Q_1w=w$, taking the inner products of $Pv$ and $Q_1v$ with $w$ gives $\|w\|^2=3\|w\|^2/2$, so $w=0$. For $\epsilon=-1$ the same conclusion follows from $U_{-1}=0$. Thus

$$
\ker(M_n-\epsilon I)=\ker P\cap\ker Q_\epsilon.
$$

The orthogonal complement of this intersection is $\operatorname{im}P^\mathsf T+\operatorname{im}Q_\epsilon$. Consequently $m_n(-1)=e$ and $m_n(1)=e+\dim U$, since $M_n$ is real symmetric. The determinant identity transfers the multiplicities of $1$ and $-1$ in $F$ to $2$ and $-2$, respectively.

## The dimension of the common fixed space

Let $V_k$ be the real vector space with orthonormal basis the $k$-subsets. Let $L$ remove one element in all possible ways, and let $R=L^\mathsf T$ add one element in all possible ways. Operators in different coordinates commute, so $T=\exp L$ and $T^\mathsf T=\exp R$. These are finite exponential sums. Since $\exp L-I$ is $L$ times a polynomial with constant coefficient $1$, its kernel is $\ker L$, and likewise for $R$. Thus the common fixed space is $U=\ker L\cap\ker R$.

On layer $V_k$, the off-diagonal terms cancel in $[L,R]=LR-RL$. Its diagonal is $(n-k)-k$, giving

$$
\|Rv\|^2-\|Lv\|^2=(n-2k)\|v\|^2\qquad(v\in V_k).
$$

For even $n=2h$, the commutator shows $U\subseteq V_h$. On that layer $\ker L=\ker R$. On $V_{h+1}$ the norm identity makes $L$ injective, so its adjoint $R:V_h\to V_{h+1}$ is onto. Therefore $\dim U=\binom{2h}{h}-\binom{2h}{h+1}=\mathrm{Cat}_h$.

For odd $n=2h+1$, take $v\in V_h\cap\ker L$. Then $L Rv=v$ and $L R^2v=0$. For $h\ge1$, injectivity of $L$ on layer $h+2$ implies $R^2v=0$. For $h=0$, layer $2$ is zero and $R^2v=0$ holds as well. It follows from the exponential formulas that $M_n(v+Rv)=3(v+Rv)$. The map $v\mapsto v+Rv$ is injective since the two summands lie in different layers. If $h\ge1$, $R$ is injective on layer $h-1$, so $L:V_h\to V_{h-1}$ is onto. The dimension of the constructed eigenspace is therefore $\binom{2h+1}{h}-\binom{2h+1}{h-1}=\mathrm{Cat}_{h+1}$, including $h=0$ with the usual zero convention for binomial coefficients.

## Determinant and nullity

For even $n$, the eigenvalues of $C$ are cubic roots of unity. There are $r=(N+2)/3$ copies of $1$; the other two eigenvalues have equal multiplicities since the matrix is real. If $\omega$ is a primitive cubic root, then $(1+\omega)(1+\bar\omega)=1$. Since $\det T=1$, the factorization $M_n=T(I+C)$ gives $\det M_n=2^r$.

For odd $n$, use the same factorization and the projection $(I-C+C^2)/3$ onto $\ker(C+I)$. Its trace is $(N-2)/3$, because $\operatorname{tr}C=1$ and $\operatorname{tr}C^2=-1$ when $n$ is odd. This yields the stated nullity.

## Rational block computation

In the $\mathrm{SL}_2$ tensor decomposition over $\mathbb Q$, a summand of type $\operatorname{Sym}^{n-2j}(\mathbb Q^2)$ occurs $\binom{n}{j}-\binom{n}{j-1}$ times, for $0\le j\le \lfloor n/2\rfloor$. This follows by iterating $\operatorname{Sym}^{k}(V)\otimes V\simeq\operatorname{Sym}^{k+1}(V)\oplus\operatorname{Sym}^{k-1}(V)$ for $k\ge1$ and $V=\mathbb Q^2$. To see the latter directly, multiplication onto $\operatorname{Sym}^{k+1}(V)$ splits by polarization divided by $k+1$. Its kernel is the image of $u\mapsto (e_0u)\otimes e_1-(e_1u)\otimes e_0$ for $u\in \operatorname{Sym}^{k-1}(V)$. The determinant-one action preserves this map, which is injective and has the right dimension.

On the degree-$k$ block, in the monomial basis $e_0^{k-i}e_1^i$, the operator $t$ has matrix $B_k(i,j)=\binom{j}{i}$, with $0\le i,j\le k$. Reversal of coordinates gives the operator $t^\mathsf T$ with matrix $\binom{k-j}{k-i}$. The exact factor-count calculation therefore needs matrices of order at most $n+1$. The accompanying PARI/GP script factors each block over $\mathbb Q$, takes the union over the appropriate parity, and checks the spectral formulas above against the irreducible factorizations.

Run `gp -fq -s 96000000 check_boolean_zeta.gp` from this directory. The script compares the block formula with direct dense characteristic polynomials for $0\le n\le6$ and reports the final verified range separately.

## Exact multiplicities in Stanley's symmetric quotient

Let $\Phi_k^+$ be the operator on the symmetric homogeneous degree-$k$ polynomials obtained by restricting $f(x,y)\mapsto f(x+y,y)+f(x,x+y)$. This is isomorphic to the quotient by the relations $f(x,y)=f(y,x)$, using the average of a polynomial and its reversal. For $m\ge1$, the exact multiplicities are

$$
\begin{aligned}
m(\Phi_{2m-1}^+,0)&=\left\lfloor\frac{m+1}{3}\right\rfloor,\\
m(\Phi_{2m}^+,1)&=m-\left\lfloor\frac m3\right\rfloor-\left\lfloor\frac m2\right\rfloor-1,\\
m(\Phi_{2m}^+,-1)&=m-\left\lfloor\frac m3\right\rfloor-\left\lceil\frac m2\right\rceil.
\end{aligned}
$$

For the even formulas, use the operators $C,S,P,Q_\pm$ above on $\operatorname{Sym}^{2m}(\mathbb R^2)$, realized as the symmetric subspace of the Euclidean tensor power. The reversal $J$ swaps the two basis vectors in each tensor factor. It conjugates $C$ to $C^{-1}$ and commutes with $S$ in even degrees, so the projections $P,Q_\pm$ preserve its $+1$ eigenspace. The common fixed space of $T,T^\mathsf T$ is zero in this positive-degree symmetric power. In the polynomial realization, the two unipotent substitutions separately fix just the spans of $x^{2m}$ and $y^{2m}$. This follows by looking at the highest power of the variable shifted by each substitution. Therefore the argument above gives each multiplicity as $\dim\ker(J-I)-\operatorname{rank}(P|_{J=1})-\operatorname{rank}(Q_\pm|_{J=1})$.

The dimension of $\ker(J-I)$ is $m+1$. To compute the rank of $P$ there, take eigenvectors $u_+,u_-$ of $c$ for the two primitive sixth roots of unity. The basis monomial $u_+^{2m-i}u_-^i$ is fixed by $C$ exactly when $i\equiv m\pmod3$, so there are $2\lfloor m/3\rfloor+1$ such monomials. Reversal exchanges complementary indices, and acts trivially on the middle monomial because the two eigenvectors are exchanged with reciprocal scalings. This gives rank $\lfloor m/3\rfloor+1$ in the symmetric sector. The symmetric monomial pairs of the original real basis, indexed by $i=0,\ldots,m$, have $S$-eigenvalue $(-1)^i$. The ranks of $Q_+$ and $Q_-$ in this sector are therefore $\lfloor m/2\rfloor+1$ and $\lceil m/2\rceil$, respectively.

For degree $2m-1$, use $\ker\Phi=\ker(C+I)$ as before. In the primitive-sixth-root monomial basis, the $-1$ eigenvalue of $C$ occurs when $i\equiv m-2\pmod3$. Among $0\le i\le2m-1$ there are $2\lfloor(m+1)/3\rfloor$ such indices. Reversal exchanges them in distinct pairs, giving half that dimension in the symmetric sector.

The odd-degree symmetric quotient also has no eigenvalue $1$, as Stanley conjectured. In fact, on the full degree-$k$ block with $k$ odd, the eigenspace for $1$ is spanned by $x^k-y^k$. To see this, write the eigenvalue equation as

$$
f(x+y,y)+f(x,x+y)=f(x,y).
$$

Since reversal commutes with $\Phi$, decompose the equation into the symmetric and antisymmetric cases. In the symmetric case, applying the equation at $(x+y,-y)$ and using symmetry gives

$$
f(x+y,-y)+f(x+y,y)=f(x,-y)+f(x,y).
$$

For each $y\ne0$, the polynomial $f(x,-y)+f(x,y)$ in $x$ has period $y$ and is therefore constant. Its value at $x=0$ is zero by odd homogeneity. Hence $f$ is odd in $y$, and symmetry makes it odd in $x$ as well. Odd homogeneity gives $f(-x,-y)=-f(x,y)$, so $f=0$.

In the antisymmetric case the same substitution instead gives $f(x+y,-y)-f(x+y,y)=f(x,-y)-f(x,y)$. The difference is independent of $x$, and comparing it at $x=0$ shows that the odd-in-$y$ part of $f$ is $f(0,y)$. By antisymmetry its odd-in-$x$ part is $-f(0,x)$. Every monomial in an odd homogeneous degree belongs to exactly one of these two parts. Thus $f(x,y)=f(0,y)-f(0,x)$ is a multiple of $x^k-y^k$, which satisfies the equation. The polynomial-periodicity arguments extend to $y=0$ by the polynomial identity principle.

The rational block multiplicities now give $m_{2h+1}(1)=\sum_{j=0}^h\left(\binom{2h+1}{j}-\binom{2h+1}{j-1}\right)=\binom{2h+1}{h}$. These arguments establish the specified multiplicities in Stanley's conjecture and the exclusion of $1$ in odd symmetric degree. The absence of other repeated eigenvalues is still a separate assertion.

There is also no eigenvalue $-1$ in any full odd-degree block. If $f(y,x)=\epsilon f(x,y)$, applying the equation $\Phi f=-f$ to $(x+y,-y)$ and using the equation at $(x,y)$ gives

$$
f(x+y,-y)-\epsilon f(x+y,y)=-\bigl(f(x,-y)-\epsilon f(x,y)\bigr).
$$

For $y\ne0$ the difference on the right is a polynomial with period $2y$ and changes sign upon translation by $y$, so it vanishes. Thus $f(x,-y)=\epsilon f(x,y)$. Reversal gives the same parity in $x$, contradicting odd total degree unless $f=0$. This applies to both reversal sectors.

The polynomial-slice and substitution arguments for the odd eigenvalues $1$ and $-1$ were also checked in Lean. [OddShear.lean](OddShear.lean)

## Amdeberhan's determinant for Stern's triangle

The same calculation answers the determinant question of Tewodros Amdeberhan. For $r\ge1$ his matrix $D_r$, indexed by $0\le i,j\le r$, is the transpose of the matrix of $\Phi_{2r}^+$ in the quotient monomial basis. To verify this, put $k=2r$ and write $e_i=x^{k-i}y^i$. Before quotienting, the coefficient of $e_j$ in $\Phi e_i$ is $\binom{i}{j}+\binom{k-i}{k-j}$. The quotient identifies $e_j$ and $e_{k-j}$. For $j<r$ the extra coefficient of $e_{k-j}$ is $\binom{k-i}{j}$, since $\binom{i}{k-j}=0$ when $i\le r<k-j$. For $j=r$ the middle monomial contributes only once. Using $\binom{k-i}{k-j}=\binom{k-i}{j-i}$, where a negative lower index means zero, yields exactly the three binomial terms and the last-column correction in the question. [MathOverflow 414963](https://mathoverflow.net/questions/414963/determinants-associated-with-sterns-diatomic-sequence)

In the symmetric quotient the identity $S\Phi=3P-I$ still holds because both of its sides preserve the reversal-symmetric sector. The rank of $P$ is $p=\lfloor r/3\rfloor+1$, and the rank of the $-1$ eigenspace projection of $S$ is $q=\lceil r/2\rceil$, as computed above. Thus

$$
\det D_r=\det\Phi_{2r}^+=(-1)^{q+r+1-p}\,2^p
 =(-1)^{\lceil r/2\rceil+r-\lfloor r/3\rfloor}\,2^{\lfloor(r+3)/3\rfloor}.
$$

Increasing $r$ by $12$ increases the sign exponent by $6+12-4=14$. Its parities for $r=1,\ldots,12$ are $0,1,0,1,1,1,1,0,1,0,0,0$, precisely the pattern in the question.

The determinant also has an integral triangular proof. In this paragraph let $A^* f(x,y)=f(A(x,y))$ denote substitution, so $A^*B^*=(BA)^*$. The two shear substitutions give $\Phi=t^*+(t^\mathsf T)^*$. Since $st=c$ and $st^\mathsf T=c^2$, we have $\Phi s^*=c^*+(c^2)^*$. The ring of symmetric integral polynomials in two variables is $\mathbb Z[x+y,xy]$. In degree $2r$ it has the basis $q^{r-j}v^j$, $0\le j\le r$, where $v=xy$ and $q=(x+y)^2-v=x^2+xy+y^2$. The changes of basis from the monomials in $(x+y)^2,v$ and back are integral and triangular with diagonal entries $1$.

Both $c$ and $c^2$ preserve $q$. Their substitutions send $v$ to $w=-y(x+y)$ and $z=-x(x+y)$, respectively. Thus $(c^*+(c^2)^*)(q^{r-j}v^j)=q^{r-j}(w^j+z^j)$. Since $w+z=-(q+v)$ and $wz=v(q+v)$, the power sums $w^j+z^j$ are integral polynomials in $q,v$, homogeneous of degree $j$ when both variables are given degree one. Their coefficients of $v^j$ satisfy $a_j=-a_{j-1}-a_{j-2}$, with $a_0=2$ and $a_1=-1$. Hence the matrix is triangular in the chosen basis and has diagonal $2,-1,-1,2,-1,-1,\ldots$. This gives its determinant $2^p(-1)^{r+1-p}$ with $p=\lfloor r/3\rfloor+1$. The signed reversal $s^*$ has diagonal entries $(-1)^i$ in the symmetric monomial-pair basis, so $\det s^*=(-1)^{\lceil r/2\rceil}$. This yields the same signed determinant without counting eigenspaces.

An all-degree Lean proof starts from Amdeberhan's original binomial entries and ends with his twelve-period sign formula. [AmdeberhanDeterminant.lean](https://github.com/AlexxRussell/open-math-agents/blob/a510c8b357931d7b51026eece480765f3e3e12e5/research/mo-414963/AmdeberhanDeterminant.lean)

The complete inertia in all dimensions also determines the signature of Chocano’s finite cube form. A modular obstruction explains why any fixed list of primes fails in sufficiently large surviving degrees of Question 3. [Cube inertia](CubeInertia.md) · [Fixed-modulus obstruction](odd-sector/FixedModulusObstruction.md)

An equivalent formulation of the remaining odd eigenvalue problem uses the sum of two rotations and an explicit positive diagonal dilation. It gives the inertia in each individual symmetric-power sector and an upper bound for the number of eigenvalues at least three. [Rotation and dilation in the Stern blocks](odd-sector/SternRotation.md)
