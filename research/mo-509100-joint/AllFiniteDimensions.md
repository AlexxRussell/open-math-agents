# Simultaneous equidistribution of ratio vectors of every finite length

There is a single sequence of positive integers $z_n$, with bounded one-step ratios and periodic modulo every positive integer, such that for every fixed $d\ge1$ the vectors
$$
\left(\{z_{n+1}/z_n\},\{z_{n+2}/z_n\},\ldots,\{z_{n+d}/z_n\}\right)
$$
are equidistributed in $[0,1)^d$. The case $d=2$ refutes the conjecture in the original question and has a standalone Lean proof. This section gives a mathematical proof for simultaneous arbitrary $d$. [Original question](https://mathoverflow.net/questions/509100/conjecture-on-bounded-multiplicative-increments-and-equidistribution-modulo-1) · [Two-dimensional Lean proof](JointRatioCounterexample.lean)

## A short existence proof

For each time $t\ge1$ take independent uniform random variables $U_{t,1},\ldots,U_{t,t}$ on $[0,1)$, independently at different times. Recursively set
$$
r_t=2+\sum_{h=1}^t
\frac{U_{t,h}}{r_{t-1}r_{t-2}\cdots r_{t-h+1}},
$$
with empty product one. Inductively $2\le r_t<4$, by summing the geometric series. Fix $h\le t$. Conditional on all previous times and on the other noises at time $t$, the product $r_{t-h+1}\cdots r_t$ is a fixed shift of $U_{t,h}$. Its fractional part is uniform.

For a fixed start $s$, reveal the products $r_s$, $r_s r_{s+1}$, through $r_s\cdots r_{s+d-1}$ in order. At each reveal the fractional part is uniform conditional on the past. Their vector is therefore uniform in $[0,1)^d$ conditional on the history before $s$. The vectors whose starting indices belong to a fixed residue class modulo $d$ are independent and identically distributed by that same conditioning. Apply the strong law to each such class and each rational rectangle. The countable intersection over these rectangles, residue classes and dimensions has probability one. Any path in it has all the required real product distributions.

## A deterministic rational construction

The following finite selection realizes the same simultaneous result without randomness. At stage $m$ use $L_m=m^{3m}$ transitions. Start time is $T_m=1+\sum_{u<m}L_u\ge m$. In the formula for $r_t$, use just the first $m$ summands and replace each $U_{t,h}$ by $i_h/m$ with $0\le i_h<m$. There are $m^m$ indexed candidates. For any lag $h\le m$, fixing the other choices and cycling $i_h$ gives a shifted grid of fractional parts for the product ending at $t$. The indicator of falling below any grid threshold $a_h=k_h/m$ consequently has mean $a_h$ over the candidates.

Use one coordinate for every vector $a=(a_1,\ldots,a_m)$ of positive grid thresholds, including $1$. For a start $s$, let
$$
A_{s,h}=\mathbf 1_{\{r_s\cdots r_{s+h-1}\}<a_h},\qquad
F_{s,h}=\left(\prod_{g<h}A_{s,g}\right)(A_{s,h}-a_h)\prod_{g>h}a_g.
$$
The identity $\sum_hF_{s,h}=\prod_h A_{s,h}-\prod_h a_h$ follows by telescoping. Assign to the choice made at time $t$ the increment $\Delta_{t,a}=\sum_{h=1}^m F_{t-h+1,h}$. For each term the factors before $A_{s,h}-a_h$ depend only on previous times, while the centered factor has mean zero over the candidates. Thus every increment coordinate has mean zero and absolute value at most $m$.

Reset the vector $S$ to zero at each stage, select the lexicographically first index tuple with $S\cdot\Delta_t\le0$, and add $\Delta_t$ to $S$. The choice exists by the zero-mean identity. After $H$ steps the squared norm is at most $m^2m^m H$. To compare its sum with actual counts for starts in this portion of the stage, shift the summation interval by $h-1$ for lag $h$. Its symmetric difference contains at most $2(h-1)$ indices, and $|F_{s,h}|\le1$. The anchored-grid rectangle count therefore differs from its target by at most
$$
m\sqrt{m^m H}+m(m-1).
$$
This comparison is valid across stage boundaries because the products are computed from the single concatenated sequence.

Fix $d$. In stages $m\ge d$, taking trailing thresholds equal to $1$ gives the $d$-dimensional rectangles. Bracketing each of the first $d$ coordinates adds at most $(d/m)H$ to the count error for an arbitrary anchored rectangle. A zero threshold gives the empty rectangle. For a full stage the normalized bound tends to zero, since $m\sqrt{m^m/L_m}=m^{1-m}$. The accumulated completed stages consequently have vanishing normalized error by the weighted-average criterion. For a partial stage, let $N=\sum_{u<m}L_u$ be the preceding length. For $m\ge2$,
$$
\frac{m\sqrt{m^m H}}{N+H}\le\frac{m\sqrt{m^m}}{2\sqrt N}
\longrightarrow0,
$$
using $N\ge (m-1)^{3(m-1)}$. The other normalized error terms are at most $m(m-1)/N+d/m$. Thus the desired convergence holds along every prefix, for each fixed dimension on this one path.

## Integer rounding

Take $z_0=1$ and apply the factorial-congruence rounding construction to the target ratios $r_1,r_2,\ldots$, using $r_t$ for $z_t/z_{t-1}$. It gives a positive integer sequence periodic modulo every modulus, with $z_t/z_{t-1}-r_t\to0$. For every fixed $h$ the difference between products of $h$ successive rounded and target ratios tends to zero, by telescoping the product and using boundedness of all factors. Hence for fixed $d$ the distances between the two ratio vectors on the $d$-torus tend to zero. Equidistribution carries over in every dimension by uniform continuity of continuous test functions. [Rounding construction](README.md#3-rounding-to-integers-with-all-periods)
