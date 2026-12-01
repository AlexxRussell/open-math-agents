# Exact polynomial degree of binary modular shifts

Let $K$ be a finite field of order $q=2^m$, with $m\ge2$, and choose any ordered $\mathbf F_2$-basis $b_0,\ldots,b_{m-1}$. Write $E(i)$ for the field element obtained by taking the first $m$ binary digits of $i$ as coordinates in this basis. For $0\le y<q$, let $F_y\in K[X]$ be the unique polynomial of degree less than $q$ with

$$
F_y(E(x))=E(x+y)\qquad(0\le x<q).
$$

If $y=0$ or $y=q/2$, then $\deg F_y=1$. In every other case, putting $s=v_2(y)$, the exact degree is

$$
\deg F_y=q-2^{s+1}.
$$

In particular, the minimum possible first-variable degree for a polynomial representing binary modular addition is $q-2$. The minimum can be achieved in both variables simultaneously. For any odd $y$, the coefficient of $X^{q-2}$ in $F_y$ is $b_{m-1}^2$.

This refines the lower bound in Left to Solve's [mo-366114 statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-366114.lean). In the [original MathOverflow discussion](https://mathoverflow.net/questions/366114/polynomial-representation-of-modular-arithmetic-in-finite-fields), esg gave a Boolean-degree obstruction to constant or polylogarithmic degree. [PR #121243](https://github.com/lefttosolve2/open-math-agents/pull/121243) is a separate earlier formal proof submission for the project's stated lower bound.

## Subspace polynomials

For an $\mathbf F_2$-subspace $W\subseteq K$, write

$$
L_W(X)=\prod_{w\in W}(X-w).
$$

This monic polynomial is additive. Indeed, $L_{\{0\}}=X$, and splitting a nonzero subspace as $W=W_0\sqcup(a+W_0)$ gives

$$
L_W(X)=L_{W_0}(X)L_{W_0}(X-a)
      =L_{W_0}(X)^2+L_{W_0}(a)L_{W_0}(X).
$$

The same induction shows that its exponents are powers of two and that $L_W'$ is a nonzero constant. Nonvanishing also follows by evaluating the derivative at $0$, a simple root. If $\#W=r\ge4$, the coefficient of $X^{r-1}$ is zero.

For any function $g:W\to K$, its interpolation polynomial of degree less than $r$ is

$$
G(Z)=\frac1{L_W'}\sum_{v\in W} g(v)\frac{L_W(Z)}{Z-v},
$$

where the quotients are polynomials. For $r\ge4$, comparison of the two highest coefficients gives

$$
[Z^{r-1}]G=\frac{\sum_{v\in W} g(v)}{L_W'},\qquad
[Z^{r-2}]G=\frac{\sum_{v\in W} v g(v)}{L_W'}.
$$

The second identity follows because the coefficient of $Z^{r-2}$ in $L_W(Z)/(Z-v)$ is $v$.

## Degree of a shift

The cases $y=0,q/2$ give the identity and the translation $X+b_{m-1}$, respectively. Otherwise, write $y=2^s t$ with $t$ odd and $0\le s\le m-2$. Put

$$
U=\langle b_0,\ldots,b_{s-1}\rangle_{\mathbf F_2},\qquad
V=L_U(K),\qquad r=2^{m-s}=2h,\qquad e(i)=E(2^s i).
$$

Write an index uniquely as $x=\ell+2^s i$ with $0\le\ell<2^s$ and $0\le i<r$. The encoding separates the digits into $E(x)=E(\ell)+e(i)$ and $E(x+y)=E(\ell)+e(i+t)$. Consequently $F_y(E(x))-E(x)=e(i+t)+e(i)$. The values $v_i=L_U(e(i))$ enumerate $V$ without repetition because the $e(i)$ represent distinct cosets of $U=\ker L_U$. Define $g(v_i)=e(i+t)+e(i)$.

Set $b=b_{m-1}$ and $c=L_U(b)\ne0$. As $e(i+h)=e(i)+b$ for every $i$ (with indices read modulo $r$), we have $v_{i+h}=v_i+c$ and $g(v_{i+h})=g(v_i)$. Pairing the two halves of $V$ now gives

$$
\sum_{v\in V}g(v)=0,\qquad
\sum_{v\in V}v g(v)=c\sum_{i=0}^{h-1}\bigl(e(i+t)+e(i)\bigr).
$$

For each $j\ge0$, put $S(j)=\sum_{i=0}^{h-1}e(i+j)$. Cancellation gives $S(j+1)+S(j)=e(j+h)+e(j)=b$, so $S(t)+S(0)=t b=b$. The first-moment sum is therefore $cb\ne0$. Since $r\ge4$, the coefficient identities show that $G$ has exact degree $r-2$. The polynomial $X+G(L_U(X))$ represents the shift and has degree $(r-2)2^s=q-2^{s+1}$. This lies strictly between $1$ and $q$, so it is $F_y$. When $s=0$, one has $L_U=X$, $V=K$, and $L_V=X^q-X$, so the leading coefficient is $b^2$.

## The two-variable statement

For any polynomial $P(X,Y)$ representing encoded modular addition, specialization at $Y=E(1)$ gives a polynomial agreeing with $F_1$ on all of $K$. It cannot have degree less than $q-2$, since otherwise subtraction of $F_1$ gives a nonzero polynomial of degree $q-2$ with $q$ distinct roots. The same argument interchanging the variables lower-bounds the second-variable degree.

For attainment, let $\delta_a(Z)=1-(Z-a)^{q-1}$, so $\delta_a$ is the indicator of $a$ on $K$. The tensor-product interpolant is

$$
P(X,Y)=\sum_{0\le i,j<q}E(i+j)\,\delta_{E(i)}(X)\delta_{E(j)}(Y).
$$

The coefficient of $X^{q-1}$ vanishes, since for each $j$ the sum $\sum_i E(i+j)=\sum_{a\in K}a=0$. Each basis coordinate occurs $q/2$ times in the latter sum, and $q/2$ is even. The analogous $Y^{q-1}$ coefficient vanishes by symmetry. Therefore this interpolant has exact degree $q-2$ in each variable.

## Lean verification

The odd-shift lower bound, exact degree, and leading coefficient are verified in Lean. `SharpShift.lean` includes the encoding from the project, specializes the general moment argument, and prints the axioms used. Run `lake env lean SharpShift.lean` in the Left to Solve pinned Mathlib environment. The formula for the other shifts and the bivariate attainment argument are proved above. [Lean proof](SharpShift.lean)
