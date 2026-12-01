# Jointly equidistributed integer ratios with periodic residues modulo every integer

Alexander Russell · [@AlexxRussell](https://github.com/AlexxRussell)

John C asked whether joint equidistribution of the fractional parts of $z_{n+1}/z_n$ and $z_{n+2}/z_n$, together with bounded one-step ratios, forces a positive-integer sequence to be nonperiodic modulo every integer coprime to some fixed $d$. The following construction gives a counterexample. For every $m\ge1$ the sequence is periodic modulo $m$ from its first term, with $2^m$ as one possible period. [Original conjecture, final paragraph](https://mathoverflow.net/questions/509100/conjecture-on-bounded-multiplicative-increments-and-equidistribution-modulo-1)

Write $\{x\}=x-\lfloor x\rfloor$. We first construct real ratios $r_n\in[2,51]$ for which
$$
\bigl(\{r_n\},\{r_nr_{n+1}\}\bigr)
$$
is equidistributed in $[0,1)^2$. We then round their successive products to integers with prescribed congruences.

## 1. A pair with a fixed fractional product

Fix $0<t<1$ and write $A=100+t$. For $0\le u<1$, put
$$
x=2+u,\qquad y=\frac{A}{2+u},\qquad F(u)=\left\{\frac{A}{2+u}\right\}.
$$
Thus $xy=A$ and both $x,y$ lie in $[2,51]$. We will give $u$ a density under which choosing $x$ or $y$ with equal probability yields a uniform fractional part.

Let $L$ denote the density transformation for $F$, so that if $u$ has density $f$, its image under $F$ has density $Lf$. This definition extends linearly to signed integrable functions by change of variables. On each interval of continuity of $F$ it sums the inverse-branch contributions
$$
(Lf)(v)=\sum_{F(u)=v} f(u)w(u),\qquad w(u)=\frac{(2+u)^2}{A}.
$$
Identities of densities are understood almost everywhere. The operator preserves integrals and is bounded on bounded functions because there are at most 19 branches.

Let $V(f)$ be the total variation on the interval, using the usual almost-everywhere representative for functions of bounded variation. Since $\sup w\le9/100$ and $V(w)\le5/100$, summing variations on the branch interiors gives at most
$$
V(fw)\le (9V(f)+5\|f\|_\infty)/100.
$$
Every full branch maps onto the entire unit interval and introduces no interior jump of its own from extending its range by zero. Only the two end branches can have a partial image, each with at most one interior endpoint. Each such jump is at most $9\|f\|_\infty/100$. Thus
$$
V(Lf)\le(9V(f)+23\|f\|_\infty)/100.
$$
For a zero-integral function, $\|f\|_\infty\le V(f)$, where the norm is the essential supremum. Consequently $V(Lf)\le0.32V(f)$ on that subspace. Also $g=1-L1$ has integral zero and $V(g)\le0.23$.

Define
$$
p_t=1+\sum_{j=0}^{\infty}(-L)^j g .
$$
The series converges in essential supremum, since the norms of its terms are bounded by $0.23(0.32)^j$. Hence $p_t$ has integral one, $p_t\ge1-0.23/(1-0.32)>0$, and $(I+L)p_t=2$ by telescoping. The equal mixture of the fractional parts of $x$ and $y$ therefore has density $(p_t+Lp_t)/2=1$. This holds for each fixed $t$. It supplies the dependence needed to make the fractional part of the product independent of the fractional part of a typical term.

The construction also admits finite iteration. Starting from $p_0=1$, set $p_{h+1}=2-Lp_h$. Each $p_h$ has integral one and the same positive lower bound as above, because $p_{h+1}-p_h=(-L)^h g$. Its error in the mixture identity is at most $0.23(0.32)^h/2$. Stage $m$ below may therefore use $p_m$ in place of the exact limiting density without changing either equidistribution conclusion.

## 2. A deterministic sequence

For stage $m=1,2,\ldots$, take $t=j/(m+1)$ for $1\le j\le m$. For each $t$, take the $m$ midpoint quantiles of the density $p_t$, that is, the points at cumulative probabilities $(i-1/2)/m$ for $1\le i\le m$. The distribution function is continuous and strictly increasing because $p_t$ has a positive lower bound. At each quantile $u$ append $m$ copies of the pair $(x,y)$ defined above. Use increasing $j$ and then increasing $i$ in each stage.

For any interval the fraction of these quantiles in the interval differs from its $p_t$-mass by at most $2/m$. For a threshold $a\in[0,1]$, the test $\{x\}<a$ is an interval in $u$. The test $\{y\}<a$ is a union of at most 19 intervals: the decreasing function $A/(2+u)$ has range of length $A/6<17$, and splitting it at integers suffices. Thus, uniformly in $a,t$, the fraction below $a$ among both entries of these pairs is $a+O(1/m)$, by the exact density identity above.

Consider an anchored rectangle $[0,a)\times[0,b)$. Index each product by its first term. Inside a run at one quantile the product is always $100+t$, except possibly the last product, which uses the first term of the next run. There are $m^2$ runs and $2m^3$ terms in a stage. If every such product were assigned fractional part $t$, counting the grid points below $b$ and then the quantiles would give a proportion $ab+O(1/m)$, uniformly in $a,b$. The exceptional products change that proportion by at most $1/(2m)$.

After $M$ complete stages the length is $2\sum_{m\le M}m^3$, of order $M^4$. The total counting error is $O(\sum_{m\le M}m^2)=O(M^3)$. A partial next stage contributes at most $2(M+1)^3$ further error. All prefix proportions therefore tend to $ab$. Inclusion-exclusion extends the conclusion from anchored rectangles to every rectangle.

## 3. Periodicity modulo every integer

Set $z_0=1$. For $n\ge1$ put $j=\lfloor\log_2 n\rfloor$. Choose $z_n$ to be the least integer at least $r_{n-1}z_{n-1}$ such that
$$
z_n\equiv z_{\,n\bmod 2^j}\pmod{j!}.
$$
The referenced index is smaller than $n$. Each arithmetic progression has an element in every half-open interval of length $j!$, so this defines the sequence and
$$
z_n\ge 2^n,\qquad
0\le\frac{z_n}{z_{n-1}}-r_{n-1}<\frac{j!}{2^{n-1}}\longrightarrow0.
$$
Indeed $\log(j!)=O(j\log(j+1))=o(n)$. Thus the one-step ratios are bounded. Their products show that $z_{n+2}/z_n-r_nr_{n+1}\to0$ as well. On the two-dimensional torus the distances between the corresponding ratio vectors tend to zero. Uniform continuity of continuous test functions preserves their limiting averages. The integer ratio vectors have the same joint equidistribution.

Fix $m\ge1$. We claim $z_n\equiv z_{\,n\bmod 2^m}\pmod{m!}$ for every $n$. For $n<2^m$ this is immediate. Otherwise $j\ge m$. Reducing the defining congruence modulo $m!$ identifies $z_n$ with $z_{\,n\bmod 2^j}$. Apply the induction hypothesis at that smaller index. Since $2^m$ divides $2^j$, reducing an index first modulo $2^j$ and then modulo $2^m$ gives its original residue modulo $2^m$. This proves the claim by strong induction. In particular $z_{n+2^m}\equiv z_n\pmod m$ for every $n\ge0$, since $m$ divides $m!$. Lean checks this induction and an explicit rounding function. With target threshold $T=\lfloor r_{n-1}z_{n-1}\rfloor$, modulus $M=j!$ and representative $v$, the formalized variant takes $(\lfloor T/M\rfloor+1)M+(v\bmod M)$. Its upward error is at most $2M$. The checker verifies exponential growth, periodicity for every modulus and convergence to zero of the errors in both the one-step and the two-step ratios. [Periodic rounding lemma](PeriodicRounding.lean)

For any proposed $d$ there exists a prime coprime to $d$, and the sequence is periodic modulo that prime. This disproves the conjecture, including the interpretation that only moduli at least two are considered.

## Related constructions and verification

The earlier positive bounded-ratio construction by max-otc establishes the two separate one-dimensional equidistribution conditions. Chris Sanders also observed how to restrict a given integer example to a single residue class under those marginal hypotheses. The construction here produces joint equidistribution and enforces periodicity at every modulus in one sequence. The full counterexample above is a mathematical proof. The Lean file formalizes the integer rounding, its convergence and every modular period. [Earlier separate-marginal construction](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Sanders’s residue-class observation](https://math.stackexchange.com/a/5128594)

The block construction, stability of the joint distribution under perturbations, and the final combination with integer rounding are verified in Lean given the finite-pair count in Section 2. The abstract density correction is also verified for its stated operator hypotheses. [Block construction](JointBlocks.lean) · [Perturbation lemma](JointTransfer.lean) · [Combined conditional theorem](JointIntegerRatios.lean) · [Abstract density correction](DensityCorrection.lean)
