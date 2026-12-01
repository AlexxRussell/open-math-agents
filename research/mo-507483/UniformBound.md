# A uniform bound for the reciprocal-exponent Legendre sum

Let

\[
f_n(x)=1+\sum_{j=1}^n(-1)^{n+j+1}
  \binom nj\binom{n+j}{j}x^{1/j}.
\]

Then **\( |f_n(x)|\le 10 \)** for every integer \(n\geq 0\) and every
\(x\in[0,1]\). This proves the \(n\)-independent bound requested in
[F. Jatpil's MathOverflow question](https://mathoverflow.net/questions/507483/proving-bounds-for-function-set-with-similarities-to-legendre-polynomials).
The sharper bound of 1 remains a separate question.

The starting point is the integral formula proposed in Jatpil's third
update. Borwein, Erdélyi, and Zhang give related contour representations
and norm estimates for Müntz–Legendre polynomials in
[Müntz Systems and Müntz–Legendre Polynomials](https://people.tamu.edu/~terdelyi/papers-online/BEZmuntz.pdf).

## Integral formula

For \(n\geq 1\), write
\[
B_n(s)=\prod_{j=1}^n\frac{1-js}{1+js},
\qquad
\Phi_n(\omega)=2\sum_{j=1}^n\arctan(j\omega).
\]
The rational function \(B_n(s)/s\) vanishes at infinity. Its residue at
\(s=0\) is 1, and its residue at \(s=-1/j\) is
\[
-2\prod_{\substack{1\leq k\leq n\\ k\ne j}}\frac{j+k}{j-k}
=(-1)^{n+j+1}\frac{(n+j)!}{(n-j)!\,(j!)^2}.
\]
The latter is exactly the coefficient \(c_{n,j}\) of \(x^{1/j}\) in
\(f_n\). Thus
\[
\frac{B_n(s)}s=\frac1s+\sum_{j=1}^n\frac{c_{n,j}}{s+1/j}.
\]
On \(s=i\omega\), taking the real part after multiplying by
\(e^{it\omega}\) gives
\[
\frac{\sin(t\omega-\Phi_n(\omega))}{\omega}
=\frac{\sin(t\omega)}{\omega}
+\sum_{j=1}^n c_{n,j}\operatorname{Re}
  \frac{e^{it\omega}}{1/j+i\omega}.
\]
For \(t>0\), the first term integrates to \(\pi/2\) on \((0,\infty)\)
by the Dirichlet integral. For \(a>0\), Fourier inversion of the
integrable, piecewise smooth function \(u\mapsto\mathbf 1_{u\geq0}e^{-au}\)
at \(t>0\) gives
\[
\int_0^\infty\operatorname{Re}\frac{e^{it\omega}}{a+i\omega}\,d\omega
=\pi e^{-at},
\]
where the integral has an ordinary improper limit. This validates the
integral formula suggested in the MathOverflow question,
\[
f_n(e^{-t})=\frac12+
\frac1\pi\int_0^\infty\frac{\sin(t\omega-\Phi_n(\omega))}{\omega}\,d\omega.
\tag{1}
\]
At \(x=0\) we have \(f_n(0)=1\), while multiplying the partial fractions
identity by \(s\) and sending \(s\) to positive infinity gives
\(f_n(1)=(-1)^n\). Also \(f_0\) is the constant 1.

## A second derivative estimate

Suppose a real \(C^2\) phase \(\varphi\) satisfies
\(\varphi''\geq q>0\) on an interval \([w,b]\) with \(w>0\).
Then
\[
\left|\int_w^b \frac{e^{i\varphi(u)}}{u}\,du\right|
\leq\frac{6}{w\sqrt q}.
\tag{2}
\]
Indeed, on any subinterval, the part where
\(|\varphi'|\leq\sqrt q\) has length at most \(2/\sqrt q\).
Each of the other two parts has monotone \(\varphi'\) of constant sign and
\(|\varphi'|\geq\sqrt q\). Integration by parts against
\((e^{i\varphi})'=i\varphi'e^{i\varphi}\) bounds its unweighted integral
by \(2/\sqrt q\), since the integral of
\(\varphi''/(\varphi')^2\) is the difference of the endpoint reciprocals
of \(\varphi'\). Thus every unweighted partial integral starting at
\(w\) has magnitude at most \(6/\sqrt q\). Integration by parts against
the weight \(1/u\) now yields (2), using
\(1/b+\int_w^b u^{-2}\,du=1/w\).

## Bounding the integral

Fix \(t>0\) and let \(\varphi(u)=tu-\Phi_n(u)\).
Set \(L=n^{-4/3}\) and \(H=\sum_{j=1}^n 1/j\), so
\(0<L\leq 1/n\leq 1\leq H\). We use
\[
\varphi''(u)=4u\sum_{j=1}^n\frac{j^3}{(1+j^2u^2)^2}.
\tag{3}
\]
For any interval in the dyadic partitions below, the weighted integral
also has magnitude at most \(\log 2\), since its weight is \(1/u\).

We will use two bounds on the sine integral. Put
\(S(z)=\int_0^z \sin v\,dv/v\) for \(z\geq0\). The integrals of
\(|\sin v|/v\) on consecutive intervals of length \(\pi\) decrease in
magnitude, and \(\sin v\) alternates sign there. Hence
\(0\leq S(z)\leq S(\pi)\) for all \(z\geq0\). In particular,
\[
S(z)\leq 1+\log\pi<9/4,\qquad
\left|\int_z^\infty \frac{\sin v}{v}\,dv\right|
=|\pi/2-S(z)|\leq\pi/2.
\]
For the first bound split \(S(\pi)\) at 1 and use
\(|\sin v|\leq\min(v,1)\). For the second use the Dirichlet integral
and \(S(\pi)<9/4<\pi\).

- **From 0 to \(L\).** Since \(0\leq v-\arctan v\leq v^3/3\)
  for \(v\geq 0\), we can replace \(\sin\varphi(u)\) by
  \(\sin((t-n(n+1))u)\) at a cost of at most
  \[
  \frac23\sum_{j=1}^n j^3\int_0^L u^2\,du
  \leq\frac29 n^4L^3=\frac29 .
  \]
  The resulting sine integral has magnitude at most \(9/4\).
  Changing the sign of the frequency just changes the sign of the
  integral, and a zero frequency gives zero.

- **From \(L\) to \(1/n\).** Partition into intervals with successive
  left endpoints \(w=L2^k\) and right endpoint \(\min(2w,1/n)\),
  using only \(w<1/n\). On each such interval (3) gives
  \(\varphi''(u)\geq w\sum_{j=1}^n j^3\geq wn^4/4\), since
  \(ju\leq1\) and \(\sum j^3=(n(n+1)/2)^2\). The sum of the
  bounds (2), using \(\log 2\) for the first three intervals, is at most
  \[
  3\log 2+\sum_{k\geq 3} \frac{12}{n^2(L2^k)^{3/2}}
  =3\log 2+\frac{3}{4\sqrt2-2}.
  \]

- **From \(1/n\) to 1.** Use intervals of the same form starting at
  \(1/n\) and ending at 1. For \(j\geq\lceil n/2\rceil\),
  \(ju\geq1/2\), so \(1+j^2u^2\leq5j^2u^2\). The sum of
  \(1/j\) over these indices is at least \(1/2\). Consequently on
  each interval starting at \(w\),
  \[
  \varphi''(u)\geq\frac{2}{25u^3}
  \geq\frac{1}{100w^3}.
  \]
  Formula (2) gives \(60\sqrt w\) per interval. Since the largest
  left endpoint is below 1 and the previous ones decrease geometrically
  by a factor of \(1/2\), the bounds in reverse order are at most
  \(60\cdot 2^{-k/2}\), \(k=0,1,\ldots\). Using \(\log 2\) for the
  first thirteen intervals in this order, the sum is at most
  \[
  13\log 2+\sum_{k\geq13}60\cdot 2^{-k/2}
  =13\log 2+\frac{15}{16}(\sqrt2+1).
  \]

- **From 1 to \(H\).** Use the same intervals starting at 1. Now
  \(ju\geq1\) for every \(j\), so
  \(1+j^2u^2\leq2j^2u^2\), and
  \(\varphi''(u)\geq H/u^3\geq H/(8w^3)\) on each interval.
  Formula (2) gives \(6\sqrt{8w/H}\) per interval. In reverse order,
  use \(\min(\log 2,6\sqrt8\cdot 2^{-k/2})\) for the \(k\)-th interval.
  This gives
  \[
  10\log 2+\sum_{k\geq10}6\sqrt8\cdot 2^{-k/2}
  =10\log 2+\frac34(\sqrt2+1).
  \]

- **From \(H\) to infinity.** Since
  \[
  0\leq n\pi-\Phi_n(u)
  =2\sum_{j=1}^n\arctan(1/(ju))\leq 2H/u,
  \]
  replacing \(\sin\varphi(u)\) by \((-1)^n\sin(tu)\) changes the
  integral by at most \(2H\int_H^\infty u^{-2}\,du=2\).
  The remaining integral has magnitude at most \(\pi/2\) by the
  sine integral bound after substituting \(v=tu\).

An interval of zero length contributes zero. Combining the five bounds
in (1) gives
\[
|f_n(e^{-t})|
\leq 1+\frac1\pi\left(
\frac94+\frac{20}{9}+26\log 2+
\frac{3}{4\sqrt2-2}+\frac{27}{16}(\sqrt2+1)
\right)<10.
\]
For the last inequality, using \(7/5<\sqrt2<3/2\) and
\(\log 2<7/10\) bounds the parenthesis by
\(9/4+20/9+91/5+5/6+135/32<9\cdot(31/10)<9\pi\).
