# The determinant in Amdeberhan’s question about Stern’s triangle

**Alexander Russell · 1 December 2026**

Tewodros Amdeberhan asked whether a binomial-coefficient matrix from Stern’s diatomic sequence has a determinant with a period-twelve sign and a magnitude that doubles every third step. The answer is yes. For every $r\ge1$,
$$
\det M(r)=(-1)^{\lceil r/2\rceil+r-\lfloor r/3\rfloor}\,2^{\lfloor r/3\rfloor+1}.
$$
Thus the sign is negative precisely for $r\equiv2,4,5,6,7,9\pmod {12}$, with the indexing from the question. [Original question](https://mathoverflow.net/questions/414963/determinants-associated-with-sterns-diatomic-sequence)

## From the matrix to two substitutions

Use the degree-$2r$ homogeneous forms in $x,y$, with monomials $e_i=x^{2r-i}y^i$, and identify $e_i$ with $e_{2r-i}$ in the quotient. The operator
$$
(\Phi f)(x,y)=f(x,x+y)+f(x+y,y)
$$
respects this identification. Expanding $\Phi e_i$, the coefficient of $e_j$ before passing to the quotient is $\binom{i}{j}+\binom{2r-i}{2r-j}$. For $0\le i,j\le r$, folding in the coefficient of $e_{2r-j}$ adds $\binom{2r-i}{j}$ if $j<r$. When $j=r$ the middle monomial is counted once. These are exactly the entries in Amdeberhan’s matrix after transposition, with binomial coefficients outside their range interpreted as zero.

The signed swap $Sf(x,y)=f(-y,x)$ acts on the quotient basis as the diagonal matrix with entries $(-1)^j$. Its determinant is $(-1)^{\lceil r/2\rceil}$. The operator $\Phi S$ substitutes $(-y,x+y)$ and $(-(x+y),x)$, then adds the results. Both substitutions preserve $q=x^2+xy+y^2$.

## A triangular matrix

Set $v=xy$ and use the symmetric forms $q^{r-j}v^j$, $0\le j\le r$. Their images are independent in the folded quotient over the rationals. Indeed the unfolded $j$-th form has its outer nonzero coefficients at indices $j$ and $2r-j$, each equal to one. Its folded column has zeros above row $j$ and diagonal entry $2$ for $j<r$, or $1$ in the middle case $j=r$. The change of columns is therefore nonsingular.

The two substitutions send $v$ to $w=-y(x+y)$ and $z=-x(x+y)$, with $w+z=-(q+v)$ and $wz=v(q+v)$. Hence
$$
(\Phi S)(q^{r-j}v^j)=q^{r-j}(w^j+z^j).
$$
The power sum is homogeneous of degree $j$ in $q,v$. Its coefficient $a_j$ of $v^j$ satisfies $a_0=2,\ a_1=-1,\ a_{j+2}=-a_{j+1}-a_j$, by the second-order recurrence with roots $w,z$. Thus $a_j$ repeats $2,-1,-1$. The resulting matrix is triangular, with $1+\lfloor r/3\rfloor$ diagonal entries equal to $2$ and $r-\lfloor r/3\rfloor$ equal to $-1$. Dividing its determinant by the sign of $S$ proves the formula.

Stanley studied the power-sum recurrences that motivate this matrix. Speyer gave the shear operators and their relation to finite-order substitutions. The calculation above uses their framework to obtain Amdeberhan’s determinant. [Stanley](https://arxiv.org/abs/1901.04647) · [Speyer](https://cs.uwaterloo.ca/journals/JIS/VOL25/Speyer/speyer5.html)

## Formal verification

The accompanying Lean file starts with Amdeberhan’s integer matrix, proves the folded coefficient formula, constructs the change of columns, and computes the signed determinant. It imports only Mathlib. With Lean 4.33.1 and the project’s pinned Mathlib, run the following from a configured checkout.

~~~sh
lake env lean -DwarningAsError=true AmdeberhanDeterminant.lean
~~~

The axiom audit of the final theorem returns only propext, Classical.choice, and Quot.sound. [Complete Lean proof](AmdeberhanDeterminant.lean)

The integral operators also determine all Smith invariants of this matrix. [Smith normal form](SternSmith.md)
