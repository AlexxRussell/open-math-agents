# The zeros and stationary points of Jatpil’s sums

For every $n\ge1$, Jatpil’s reciprocal-exponent sum $f_n$ has exactly $n$ simple zeros and exactly $n-1$ simple stationary points in $(0,1)$. Between successive zeros lies one stationary point. Thus the degree-$n$ unit bound reduces to testing precisely $n-1$ interior values once its endpoint values are known. The argument below also applies to the real-pole all-pass step responses with distinct positive rates in the [sharp-bound proof](SharpBound.md).

## Orthogonality and the zero count

Let $F(t)=f_n(e^{-t})$. Set $a_j=1/j$ and $B(s)=\prod_{j=1}^n(a_j-s)/(a_j+s)$. Partial fractions give, for real $s>0$,

$$
\int_0^\infty e^{-st}F(t)\,dt
=\int_0^1 x^{s-1} f_n(x)\,dx
=\frac{B(s)}s.
$$

Indeed, integrating the constant and the $n$ powers term by term gives $1/s+\sum_{j=1}^n k_{n,j}/(s+a_j)$, the partial fractions of the right side. At $s=-a_j$ its residue is $-2\prod_{i\ne j}(a_i+a_j)/(a_i-a_j)=k_{n,j}$; at zero its residue is one. Both rational functions tend to zero at infinity. The same transform identity holds for arbitrary distinct positive rates with these residues. In particular $F$ is orthogonal under integration to each of the $n$ functions $e^{-a_jt}$.

A nonzero linear combination of $r$ distinct real exponentials has at most $r-1$ real zeros, counting multiplicities. Divide by the slowest exponential, then differentiate and use Rolle’s theorem inductively. The constant function counts as the exponential of rate zero. Thus $F$ has at most $n$ zeros, and $F'$ at most $n-1$. All the coefficients at the positive exponents are nonzero.

If $F$ changed sign only $m<n$ times on $(0,\infty)$, choose a nonzero linear combination $Q$ of $m+1$ of the positive-rate exponentials vanishing at those $m$ locations. The homogeneous equations have a nonzero solution, and independence of the exponentials gives a nonzero function. The exponential zero bound makes all $m$ roots of $Q$ simple and excludes any others. Consequently $FQ$ has one sign and is nonzero on an interval. Its integral converges and is nonzero, which contradicts the orthogonality. Therefore $F$ has exactly $n$ simple zeros in $(0,\infty)$. Rolle’s theorem now supplies one zero of $F'$ in each of the $n-1$ gaps. The upper bound counted multiplicities, so these are all its zeros and all are simple. The smooth change $x=e^{-t}$ gives the claims for $f_n$.

This uses the classical sign-change argument for Chebyshev systems. Borwein, Erdélyi and Zhang give zero and interlacing theorems for the ordinary Müntz–Legendre family with exponents above $-1/2$. Jatpil’s step response corresponds, after multiplication by a power of $x$, to the boundary exponent $-1/2$. The direct moment calculation above covers this case. [Borwein, Erdélyi and Zhang, §4](https://people.tamu.edu/~terdelyi/papers-online/BEZmuntz.pdf#page=13)

## A finite test at each degree

With $x=t^{n!}$ the sum is the ordinary integer-coefficient polynomial
$$P_n(t)=1+\sum_{j=1}^n k_{n,j}t^{n!/j}.$$
The endpoint values are $P_n(0)=1$ and $P_n(1)=(-1)^n$. The latter is the $n$th forward-difference identity for the polynomial $u\mapsto\binom un$, evaluated at $u=n$. The change of variable preserves the number and simplicity of the interior roots and stationary points. In particular these stationary points are real algebraic numbers. Testing the two directions of the bound at those points and the endpoints proves the original inequality by the extreme-value theorem. The case $n=0$ is the constant one.

The Lean reduction verifies both endpoint values, the change of variable and the implication from the two stationary-value tests. Its prerequisite is the corrected all-degree statement in upstream PR 167162. The exact count and the orthogonality proof are given above. An independent rational Sturm computation verifies both counts through $n=6$ and the Mellin identity is checked at 1,325 rational inputs through $n=50$. [Lean reduction](mo-507483.R1.lean) · [Exact verifier](check_stationary.py) · [Statement correction](https://github.com/lefttosolve2/open-math-agents/pull/167162)
