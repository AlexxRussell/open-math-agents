# How Cigler's determinants depend on the matrix size

Alexander Russell

Fix $k,p\ge0$ and $c\in\mathbb C$, and write $d_n=\det H_n^{(p)}(k,c)$ with $d_0=1$. For every fixed pair $k,p$, the full sequence is computed by scalar constant-coefficient recurrences. At $c=-2,-1,0,1,2$, it is polynomial on explicit arithmetic progressions. The bounds below use the multiplicity of just one root. They follow directly from the integer presentation in [Cigler matrices](CiglerMatrices.md). Krattenthaler previously gave recurrences for a wider class of Hankel moment determinants. [Krattenthaler, recurrences for linear combinations of moments](https://www.mat.univie.ac.at/~kratt/artikel/cigldet3.html)

## The recurrence

Put $L=k+1$, $S=2L$, $\tau=-c$, and $m=p+[U_k(\tau)=0]$. Choose $z$ with $z+z^{-1}=\tau$. Let $T$ advance the size by $S$, so $(Td)_n=d_{n+S}$.

When $\tau\ne\pm2$, an annihilating polynomial for the sequence is
$$
 \prod_{a=0}^m\left(T-z^{S(2a-m)}\right)^{a(m-a)+1}.
$$
Its order is $(m+1)+\binom{m+1}{3}$. For integer $c$ this polynomial belongs to $\mathbb Z[T]$: opposite exponents pair to give $T^2-D_{S|2a-m|}(\tau)T+1$, where $D_j(z+z^{-1})=z^j+z^{-j}$. At a repeated characteristic root the displayed order may be reduced.

More explicitly, on each class of $n$ modulo $S$ there are polynomials $P_a$ with
$$
 d_n=\sum_{a=0}^m z^{(2a-m)n}P_a(n),\qquad \deg P_a\le a(m-a).
$$
Thus when $c=0$ the sequence is polynomial on size classes modulo $\mathrm{lcm}(2L,4)$, and when $c=\pm1$ it is polynomial on classes modulo $\mathrm{lcm}(2L,6)$. In all three cases the degree is at most $\lfloor m^2/4\rfloor$. At $c=\pm2$ the sequence is polynomial on size classes modulo $2L$ of degree at most $p(p+1)/2$. These statements include all sizes, starting with the empty matrix. For the five integer specializations, values on a single residue class follow from one more initial value than the corresponding degree bound, by polynomial interpolation.

## Proof

Set $F=(t-\tau)^p U_k$. Work in $\mathbb C[t]/(F)$. Confluent evaluation at its distinct roots, using the first $s$ Taylor coefficients at a root of multiplicity $s$, gives an isomorphism with a vector space of dimension $k+p$. Under this fixed change of coordinates the boundary determinant in [the integral presentation](CiglerMatrices.md) becomes a constant times the determinant of the corresponding evaluations of $U_n,\ldots,U_{n+k+p-1}$. The sign $(-1)^{n(k+p)}$ is constant on classes modulo $S$. All roots of $U_k$ are simple and have the form $2\cos(j\pi/L)$ with $1\le j<L$. The evaluation row at any of them other than $\tau$ is periodic in $n$ of period dividing $2L$. The $m$ remaining rows are the Taylor coefficients at $\tau$, ordered by $i=0,\ldots,m-1$.

First take $z\ne\pm1$. Near $\tau$ either branch of $z+z^{-1}=t$ is analytic and nonzero. For each $i$, the $i$th Taylor coefficient of
$$
 U_h(t)=\frac{z(t)^{h+1}-z(t)^{-h-1}}{z(t)-z(t)^{-1}}
$$
is a sum of $z^{h}$ times a polynomial in $h$ of degree at most $i$ and $z^{-h}$ times another such polynomial. This follows by differentiating: one derivative raises the degree in $h$ at most once. Write $h=n+s$, where $s$ runs over the column indices $0,\ldots,k+p-1$. Expand each polynomial in powers of $s$. The $i$th row is a sum of the fixed vectors
$$
 v_{\epsilon,j}=(z^{\epsilon s}s^j)_{s=0}^{k+p-1},\qquad
 \epsilon\in\{1,-1\},\quad 0\le j\le i ,
$$
with coefficients $z^{\epsilon n}$ times polynomials in $n$ of degree at most $i-j$.

Expand the determinant by multilinearity. If a summand uses $a$ positive signs, it uses $m-a$ negative ones. Within each sign the chosen $j$'s must be distinct, since repeating a row gives determinant zero. The degree in $n$ is therefore at most
$$
 \sum_{i=0}^{m-1}i-\binom a2-\binom{m-a}{2}=a(m-a).
$$
The exponential factor is $z^{(2a-m)n}$. On a residue class the other rows are constant, proving the expansion. Each factor of the displayed recurrence is a finite-difference operator on the polynomial accompanying its respective exponential. When $\tau=0$ the choices of $z$ have order four; when $\tau=\pm1$ their orders divide six. This gives the three quasipolynomial bounds.

Finally $U_k(\pm2)=(\pm1)^k(k+1)\ne0$, so $m=p$. At $2$ the $i$th Taylor coefficient of $U_h$ is $\binom{h+i+1}{2i+1}$, a polynomial of degree $2i+1$ in $h$. Indeed,
$$
 \sum_{h\ge0}U_h(2+y)u^h=((1-u)^2-yu)^{-1},
$$
and extracting $y^i$ gives $u^i/(1-u)^{2i+2}$. At $-2$ the symmetry $U_h(-t)=(-1)^h U_h(t)$ adds a sign $(-1)^{h-i}$. Its $n$-dependent part is constant on our even step. As before, expanding in column offsets $s$ requires $p$ distinct powers of $s$ in every nonzero determinant term. The total degree bound is $\sum_{i=0}^{p-1}(2i+1)-\binom p2=p(p+1)/2$.

## Example

For $k=0$, $p=2$ and $c=2$, the two-by-two boundary determinant is the Wronskian of $U_n,U_{n+1}$ at $-2$. The sum-of-squares identity gives $\sum_{j=0}^{n}(j+1)^2$, so $d_n=(n+1)(n+2)(2n+3)/6$. The cubic degree bound is attained.

The verifier checks 4,524 scalar recurrence instances, 5,664 finite differences on residue classes, and 2,084 initial values against the original matrix entries. [Exact recurrence checks](check_sizes.gp)
