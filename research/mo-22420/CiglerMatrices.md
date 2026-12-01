# Direct integral computation of Cigler's Catalan-like matrices

Alexander Russell

Johann Cigler asked for a direct way to compute the determinants of his matrices $H_n^{(p)}(k,c)$. We give an integer presentation of their cokernels. Its size is $k+p$, independent of $n$. This gives the signed determinant including its identically vanishing residue classes, and closed Smith formulas for all shifts $p\le2$. The argument works directly on Cigler's entries. [Cigler's question](https://mathoverflow.net/questions/22420/a-class-of-determinants-associated-to-catalan-like-hankel-determinants)

Complementary minors and remainders of orthogonal polynomials have previously been used for related determinants. Krattenthaler gives a general root-evaluation formula for modifications of Hankel moments and considers singular cases. Yu uses remainders modulo a Chebyshev polynomial for a later Motzkin recurrence of Cigler. The results here concern integral equivalence for the matrices in the 2010 question, their generic nullity, and their torsion under integer specialization. [Krattenthaler](https://www.mat.univie.ac.at/~kratt/artikel/cigldet3.html) · [Yu](https://arxiv.org/abs/2611.27575)

## A presentation over any coefficient ring

Let $R$ be a commutative ring, $c\in R$, and use the monic polynomials
$$
U_0=1,\quad U_1=t,\quad U_{j+2}=tU_{j+1}-U_j.
$$
These are the Chebyshev polynomials of the second kind evaluated at $t/2$. Put $F(t)=(t+c)^pU_k(t)$ and $d=k+p$. For $0\le j<d$, let column $j$ of $B$ consist of the coefficients in degrees $0,\ldots,d-1$ of the remainder of $U_{n+j}$ modulo $F$. Then
$$
\mathrm{diag}(H_n^{(p)}(k,c),I_d)\sim\mathrm{diag}(I_n,B),
\qquad
\det H_n^{(p)}(k,c)=(-1)^{nd}\det B.
$$
Here equivalence means invertible row and column operations over $R$. The empty determinant is one.

Indeed, $U_k U_j=\sum_{a=0}^{\min(k,j)} U_{k+j-2a}$ by the three-term recurrence. Its coefficient of $U_i$ is one exactly when the triangle inequalities for $i,j,k$ hold and $i+j-k$ is even. These are Cigler's initial entries. Multiplication by $t+c$ realizes the prescribed recurrence in $k$, using $tU_0=U_1$ at the boundary. Thus $H$ takes the first $n$ coordinates of multiplication by $F$ on the span of $U_0,\ldots,U_{n-1}$.

In polynomials of degree less than $n+d$, present a square matrix by the ordered columns
$$
FU_0,\ldots,FU_{n-1},\quad U_n,\ldots,U_{n+d-1}.
$$
In the ordered $U$ basis, eliminating the last $d$ columns leaves $H$. Instead use the basis $1,t,\ldots,t^{d-1},FU_0,\ldots,FU_{n-1}$. It has successive monic degrees, so the basis change has determinant one. The first $n$ columns now form an identity block in the last $n$ rows. Eliminating them leaves the remainders $B$. Interchanging the two column groups accounts for the displayed sign. Since all basis changes and eliminations are integral, this also computes the Smith invariants at any integer $c$.

## Generic nullity and the degree of the determinant

Put $L=k+1$ and $r=n\bmod L$. Over $\mathbb Q(c)$, the nullity is exactly
$$
\ell=\max(0,\min(r,L-p-r)).
$$
In particular the determinant, as a polynomial in $c$, vanishes identically precisely when $0<r<L-p$. The nullity after any specialization is at least $\ell$.

To see this, first project $R[t]/(F)$ onto $R[t]/(U_k)$. In its $U_0,\ldots,U_{k-1}$ basis, the successive $U_m$ reduce to
$$
U_0,\ldots,U_{k-1},0,-U_{k-1},\ldots,-U_0,0
$$
repeated with period $2L$. This follows directly from the recurrence at $U_k=0$. Each of the $d$ columns is therefore zero or a signed basis vector in projection. Count which $k$ coordinates occur in the window $m=n,\ldots,n+d-1$. A shift by $L$ only reverses and changes signs. Starting at $r$, the first segment covers $r,\ldots,k-1$. After the zero, the next segment descends from $k-1$ for up to $r+p-1$ terms; when $r=p=0$ this segment is empty. If it reaches the end, no coordinates are missing. Otherwise the missing initial segment has the stated length. For $p=0$ and $r=0$ the full initial segment is already present.

For each occurring coordinate choose its earliest appearance as pivot. Keep a zero column unchanged, and subtract the matching signed earlier pivot from each repeated column. The resulting $p+\ell$ polynomials $G_j$ lie in $(U_k)$; each has leading coefficient one and its original degree $m_j$. The kernel of the projection is $U_k R[t]/(F)$, identified by multiplication by $U_k$ with $R[t]/((t+c)^p)$. Using the signed unit pivots splits off $\ell$ free coordinates. Consequently the remaining presentation has $p$ rows and $p+\ell$ columns. In particular the torsion subgroup at every integer specialization needs at most $p$ generators, independently of $n$ and $k$. Its entries are the coefficients of $y^i$ in $(G_j/U_k)(y-c)$, for $0\le i<p$.

For $p>0$, choose any $p$ of these columns. The polynomials $G_j/U_k$ have distinct nonnegative degrees $s_j=m_j-k$. Their coefficient matrix at the variable point $-c$ has determinant of degree $\sum_j s_j-\binom p2$ in $c$. Its top coefficient in $-c$ is $\det[\binom{s_j}{i}]_{0\le i<p}$, a nonzero Vandermonde product divided by $\prod_{i=0}^{p-1}i!$. This proves the asserted generic rank. When $\ell=0$, the degree formula gives the exact degree of the original determinant polynomial. For $p=0$ all nonzero pivots are already units.

## Closed integral formulas

Write $n=qL+r$, $0\le r<L$. Let $D_L(t)$ be the monic polynomial with $D_L(z+z^{-1})=z^L+z^{-L}$, and put $W_q(t)=U_q(D_L(t))$.

* **No shift.** For $p=0$, the cokernel is $R^{\min(r,L-r)}$. In particular all nonzero integer Smith factors are one. The determinant is zero unless $r=0$, in which case it is $(-1)^{qk(k+1)/2}$. Indeed, a full $L$-shift multiplies the determinant of the projected $k$ columns by the determinant of signed reversal, and $nk$ is even when $r=0$.
* **One zero column before folding the repeats.** Suppose $p\ge1$ and $r+p\le L$. There is exactly one $m$ with $U_m=0$ modulo $U_k$ in the window, namely $m_0=(q+1)L-1$. Then
$$
\operatorname{coker}H_n^{(p)}(k,c)
\simeq R^\ell\oplus R[y]/(y^p,W_q(y-c))
$$
as $R$-modules. This covers **every** $n,k$ for $p=1$. In particular, over $\mathbb Z$ the singly shifted torsion is cyclic, given by $W_q(-c)$, with the convention $\mathbb Z/(0)=\mathbb Z$.
* **Two shifts.** For $p=2$ the preceding formula applies whenever $r<k$. Writing $w=W_q(-c)$ and $v=W_q'(-c)$, its extra summand is the cokernel of $\left(\begin{smallmatrix}w&0\\v&w\end{smallmatrix}\right)$. For $w\ne0$ its integer invariant factors are $\gcd(w,v)$ and $w^2/\gcd(w,v)$, with the gcd nonnegative. For $w=0$ it is $\mathbb Z\oplus\mathbb Z/(v)$. At the remaining residue $r=k$ the *entire* cokernel is cyclic with modulus, up to sign,
$$
 L U_k(-c)\ \sum_{j=0}^{q} U_j(D_L(-c))^2 .
$$
Here the assertion about cyclicity at $r=k$ holds over $\mathbb Z$ for every integer $c$.

For the middle formula there is a zero residue at $m_0$ and the repeated coordinates pair exactly as $m_0-a,m_0+a$ for all successive $a=1,\ldots,p+\ell-1$. The identity
$$
U_{m_0}=U_k W_q,\qquad
U_{m_0-a}+U_{m_0+a}=D_a U_{m_0}
$$
follows on substituting $t=z+z^{-1}$ and writing $U_j(t)=(z^{j+1}-z^{-j-1})/(z-z^{-1})$. Thus the columns after eliminating pivots are the remainders of $W_q$ times $1,D_1,\ldots,D_{p+\ell-1}$. The latter span the full truncated ring because they are monic in successive degrees and include every degree below $p$. This proves the module formula, including when $k=0,p=1$.

For $p=2,r=k$, the window starts and ends with zero residues. Each intervening coordinate occurs once. The two uneliminated columns are the value and derivative of $W_q,W_{q+1}$ at $-c$, using rows for derivative orders zero and one. Consecutive $U$ values at any integer are coprime by their recurrence. The matrix thus has a unit Smith factor. The determinant of the other factor follows by the chain rule, $D_L'=L U_{L-1}$, and
$$
U_{q+1}'U_q-U_{q+1}U_q'=\sum_{j=0}^{q}U_j^2.
$$
The last identity follows by differentiating $U_{q+1}=tU_q-U_{q-1}$ and telescoping. The derivative formula for $D_L$ follows from its Laurent expression above.

## Which specializations introduce a kernel or another Smith factor?

The single-zero formula gives more information for every shift satisfying $r+p\le L$. Put $N=(q+1)L$. The remaining polynomial is
$$
 W_q=U_{N-1}/U_{L-1}.
$$
The distinct roots of $U_{s-1}$ are $2\cos(j\pi/s)$ for $1\le j<s$, by the sine formula. The roots of $W_q$ are therefore simple, real, and strictly between $-2$ and $2$. Over a characteristic-zero field the nullity is $\ell+1$ precisely when $-c$ is one of these roots, and is $\ell$ otherwise. Indeed, multiplication by a polynomial vanishing to order $e$ has nullity $\min(p,e)$ on the truncated algebra. For integer $c$, the full list of jumps is

* $c=0$, with $2\mid N$ and $2\nmid L$;
* $c=1$ or $c=-1$, with $3\mid N$ and $3\nmid L$.

One can determine the number of Smith factors detected at **each prime**, for arbitrarily large $p$ in the same range. Fix a prime $h$. For $s=L,N$, write $s=b u$ where $b$ is the largest $h$-power dividing $s$. With $t=-c\bmod h$, define $e_s$ by the following table. An indicator $[P]$ is one when $P$ holds.

| In $\mathbb F_h$ | $h$ odd | $h=2$ |
| --- | --- | --- |
| $t=2$ or $t=-2$ | $(b-1)/2$ | $b-1$ |
| Other $t$ | $b[U_{u-1}(t)=0]$ | $2b[U_{u-1}(t)=0]$ |

Then the nullity of the original matrix modulo $h$ is exactly
$$
 \ell+\min(p,e_N-e_L).
$$
In integer Smith form this counts zero diagonal entries together with nonzero entries divisible by $h$. If $h\nmid 2L(q+1)$, the $h$-primary torsion is cyclic: in that case $e_N-e_L\le1$. In particular when $w=W_q(-c)\ne0$ and $\gcd(w,2L(q+1))=1$, the full extra summand is cyclic of order $|w|^p$.

To prove the table, take $z+z^{-1}=t$ over the algebraic closure. For $z\ne\pm1$, the map $z\mapsto z+z^{-1}$ has nonzero derivative, and $z^s-z^{-s}=z^{-s}(z^{2s}-1)$. Its roots have multiplicity $b$ in odd characteristic and $2b$ in characteristic two. Division by $z-z^{-1}$ preserves this multiplicity. At $z=\pm1$, the map to $t$ instead has multiplicity two because $t-(\pm2)=(z\mp1)^2/z$. The denominator has order one in odd characteristic and two in characteristic two. Subtracting that order and dividing by two gives the first row. Taking the quotient $U_{N-1}/U_{L-1}$ subtracts the two multiplicities, and truncation gives the formula.

## Exact checks

The PARI/GP verifier constructs $H$ from Cigler's original recursion and computes its full integer Smith form. Independently it constructs the remainder matrix, verifies the signed determinant and all invariant factors, and checks the closed formulas where applicable. Its default range is $1\le n\le12$, $0\le k\le9$, $0\le p\le6$ and $-3\le c\le3$, comprising 5,880 cases. A further 432 exact polynomial calculations check generic nullities, including 291 nonzero determinant degrees. Another 1,330 integer specializations test the kernel jumps. Direct finite-field computations check 17,179 nullities, including 598 with root multiplicity above one. [Verification script](check_cigler.gp)

The Lean companion proves the product expansion, the symmetric column relation, the multiple-angle quotient, the Cassini identity, and the Wronskian identity. The matrix equivalence and Smith theorems are proved above. [Lean identities](CiglerChebyshev.lean)

The boundary determinant also gives explicit scalar recurrences in the matrix size and quasipolynomial formulas at five integer values of $c$. [Size recurrences](SizeRecurrences.md)
