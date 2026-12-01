# The sharp bound for the reciprocal-exponent Legendre sum

For every integer $n\geq0$ and every $x\in[0,1]$,
$$
\left|1+\sum_{j=1}^n(-1)^{n+j+1}\binom nj\binom{n+j}{j}x^{1/j}\right|\leq1.
$$
This proves the sharp bound proposed by F. Jatpil. The proof applies to step responses with arbitrary positive real rates. [Original MathOverflow question](https://mathoverflow.net/questions/507483/proving-bounds-for-function-set-with-similarities-to-legendre-polynomials)

## Real-pole step responses

Let $0<a_1<\cdots<a_n$ and put
$$
B(s)=\prod_{i=1}^n\frac{a_i-s}{a_i+s},\qquad
d=(-1)^n,\qquad
b_i=2a_i\prod_{j\ne i}\frac{a_i+a_j}{a_j-a_i}.
$$
For $n=0$ take $B=1$ and the step response $F=1$. In the rest of the proof take $n\geq1$. Distinctness of the rates gives the partial fractions
$$
B(s)=d+\sum_{i=1}^n\frac{b_i}{s+a_i}.
$$
Since $B(0)=1$, the inverse Laplace transform of $B(s)/s$ is
$$
F(t)=1-\sum_{i=1}^n\frac{b_i}{a_i}e^{-a_i t},\qquad t\geq0.
\tag{1}
$$
In particular, $F(0)=d$, and $F(t)\to1$ as $t\to\infty$.

Write $v_i(u)=e^{-a_i u}$ for $u\geq0$, and let $V\subset L^2(0,\infty;\mathbb R)$ be their span. The $v_i$ are linearly independent, as is seen by taking $u\to\infty$ after dividing a proposed dependence by its slowest-decaying term. Let $h(u)=\sum_i b_i v_i(u)$. The operator on $V$ with the symmetric kernel $h(t+u+v)$ is
$$
H_t=\sum_{i=1}^n b_i e^{-a_i t}v_i\otimes v_i.
\tag{2}
$$
Here $v_i\otimes v_i$ sends $q$ to $\langle q,v_i\rangle v_i$. From $\|v_i\|_2^2=1/(2a_i)$ and equation (1),
$$
\operatorname{tr}H_t=\tfrac12(1-F(t)).
\tag{3}
$$

## The squares are concentration operators

Write $C_{ij}=1/(a_i+a_j)$ for the Gram matrix, and $D=\operatorname{diag}(b_1,\ldots,b_n)$. The coordinate matrix of $H_0$ in the basis $v_i$ is $DC$. For $i\ne k$, the $(i,k)$-entry of $CDC$ is zero, since
$$
\sum_j\frac{b_j}{(a_i+a_j)(a_k+a_j)}
=\frac{B(a_i)-B(a_k)}{a_k-a_i}=0.
$$
Its $(i,i)$-entry is $-B'(a_i)=1/b_i$, by differentiating the partial fractions and evaluating the product derivative at $s=a_i$. Thus $CDC=D^{-1}$, so $H_0^2=I$ on $V$. In particular $H_0$ is an orthogonal involution on $V$.

Let $Q_t:V\to V$ be the compression of multiplication by $\mathbf 1_{[t,\infty)}$. This means $\langle Q_t p,q\rangle=\int_t^\infty p(u)q(u)\,du$ for $p,q\in V$. Squaring the kernel in equation (2) gives
$$
\int_0^\infty h(t+u+r)h(t+v+r)\,dr
=\int_t^\infty h(u+s)h(v+s)\,ds,
$$
which is the kernel of $H_0Q_tH_0$ on $V$. These kernel identities involve only finite sums of integrable exponentials. Hence $H_t^2=H_0Q_tH_0$. For $t>0$ the eigenvalues of $Q_t$ lie strictly between 0 and 1, because every nonzero exponential sum has positive squared integral on each of $(0,t)$ and $(t,\infty)$.

## Simplicity and the signs of the eigenvalues

A nonzero sum of $m$ distinct real exponentials has at most $m-1$ real zeros counted with multiplicity. To see this, divide by one exponential, differentiate to remove its constant coefficient, and use induction and Rolle’s theorem. For any finite collection of zeros of the sum, Rolle’s theorem counts between successive zeros and the derivative also retains one less than each zero’s multiplicity. This proves the claim even if a zero count on an unbounded interval was initially in question.

Consequently a nonzero function $g$ of the form used below, with finitely many sign changes and $g$ orthogonal to $V$, must have at least $n$ sign changes on $(0,\infty)$. Indeed, if there are $m<n$ sign-change locations, take a nonzero linear combination of $v_1,\ldots,v_{m+1}$ vanishing at those $m$ locations. There are more coefficients than homogeneous equations. The zero bound makes all $m$ roots simple and excludes any others. After changing its sign if necessary, the combination has the same sign as $g$ wherever $g$ is nonzero, so their integral pairing is positive. In the application both functions are finite exponential sums on each side of $t$, ensuring integrability.

Now let $p\in V$ be an eigenvector of $Q_t$ with eigenvalue $\mu\in(0,1)$. The function
$$
g(u)=(\mathbf 1_{[t,\infty)}(u)-\mu)p(u)
$$
is orthogonal to $V$ by the definition of $Q_t$. If the eigenspace had dimension at least two, a nonzero $p$ in that eigenspace could be chosen with $p(t)=0$. Then every sign change of $g$, including a possible one at $t$, would occur at a zero of $p$. There are at most $n-1$ such zeros. This contradicts the preceding sign-change argument. Therefore $Q_t$ has simple eigenvalues for every $t>0$, and the eigenvalues of $H_t$ are nonzero and have distinct absolute values.

Order the eigenvalues of $H_t$ by decreasing absolute value and denote them by $\lambda_1(t),\ldots,\lambda_n(t)$. Their signs remain constant for $t>0$ by continuity of self-adjoint eigenvalues, since the ordering has no ties and none can cross zero. To determine the signs, use equation (2) on the $k$-th exterior power of $V$. Its operator is a sum over index sets $I=\{i_1<\cdots<i_k\}$ of the terms
$$
\left(\prod_{i\in I}b_i\right)e^{-t\sum_{i\in I}a_i}v_I\otimes v_I,
\qquad v_I=v_{i_1}\wedge\cdots\wedge v_{i_k}.
$$
To obtain this expression, write $H_t=W\operatorname{diag}(b_i e^{-a_i t})W^*$, where $W$ sends the coordinate vectors to $v_i$, and take exterior powers of the three factors. After multiplication by $e^{t(a_1+\cdots+a_k)}$, the sole nonvanishing term in the limit $t\to\infty$ is the one for $I=\{1,\ldots,k\}$. The limit has rank one with its nonzero eigenvalue of sign $\operatorname{sgn}(b_1\cdots b_k)$. Thus, for large $t$, the eigenvalue of largest absolute value of the rescaled exterior power has that sign. This eigenvalue is the positive rescaling of $\lambda_1(t)\cdots\lambda_k(t)$. Taking successive ratios of signs yields $\operatorname{sgn}\lambda_k(t)=\operatorname{sgn}b_k=(-1)^{k-1}$ for every $t>0$.

The trace is an alternating sum of strictly decreasing positive magnitudes. Pairing terms starting with the first shows the trace is positive, and pairing starting with the second shows it is at most $\lambda_1(t)<1$. By equation (3), $-1<F(t)<1$ for $t>0$. The value $F(0)=(-1)^n$ establishes the bound at the endpoint.

Repeated positive rates also satisfy the bound. For $a>0$, the one-factor map acts on a continuous function $p$ by
$$
T_a p(t)=-p(t)+2a\int_0^t e^{-a(t-u)}p(u)\,du.
$$
The step response is obtained by applying the $n$ such maps to the constant function 1, since their Laplace multipliers are $(a-s)/(a+s)$. On every compact time interval $T_a p$ depends continuously on $a$ and $p$ in the uniform norm, by the integral formula. Approximation by tuples of distinct positive rates and passage to the limit give the repeated-rate assertion. The argument assumes real, strictly positive rates throughout.

## Identification with Jatpil’s sum

Use the distinct rates $1,1/2,\ldots,1/n$, ordered increasingly in the preceding proof. With $j$ labelling a rate by $a=1/j$, its coefficient in equation (1) is
$$
-2\prod_{\substack{1\le k\le n\\k\ne j}}\frac{j+k}{j-k}
=(-1)^{n+j+1}\frac{(n+j)!}{(j!)^2(n-j)!}
=(-1)^{n+j+1}\binom nj\binom{n+j}{j}.
$$
Set $t=-\log x$ for $0<x\le1$ so that $e^{-t/j}=x^{1/j}$. The bound for $F$ proves the desired inequality there. At $x=0$ all nonconstant terms vanish and the value is $1$. At $x=1$ the value is $(-1)^n$, so the constant $1$ is sharp.

## Related results

The involution $H_0^2=I$ on $V$ is the real-pole case of the unit Hankel singular values of a normalized all-pass system. Antoulas, Sorensen, and Zhou recall that property in Lemma 4.1 of *On the decay rate of Hankel singular values and related issues*. The partial-fractions proof above verifies the specific matrix identity directly. [Antoulas, Sorensen, and Zhou (2002)](https://s2.smu.edu/yzhou/publications/decay.pdf#page=8)

The contour formula for Müntz–Legendre polynomials in Borwein, Erdélyi, and Zhang gives another connection. Use $a_1-1/2,\ldots,a_n-1/2$ as the first $n$ exponents and $-1/2$ as the last exponent. In their formula, shifting the contour variable by $1/2$ gives $x^{1/2}L_n(x)=(-1)^nF(-\log x)$ for $0<x\le1$. The last exponent is on the boundary of their assumption $\lambda_j>-1/2$. Their unit sup-norm result in Corollary 2.9 assumes a last exponent large relative to the previous ones. [Borwein, Erdélyi, and Zhang](https://people.tamu.edu/~terdelyi/papers-online/BEZmuntz.pdf)

## Exact arithmetic check

Run `python3 check_sharp_bound.py` to replay the matrix, trace, and coefficient identities on rational examples. The script uses only the Python standard library.
