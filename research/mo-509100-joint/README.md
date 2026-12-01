# A deterministic, periodic integer counterexample to the joint ratio conjecture

Alexander Russell · [@AlexxRussell](https://github.com/AlexxRussell)

There is a sequence of positive integers $z_n$ with bounded successive ratios for which the vectors
$$
\left(\left\{\frac{z_{n+1}}{z_n}\right\},\left\{\frac{z_{n+2}}{z_n}\right\}\right)
$$
are equidistributed in the unit square, even though $z_{n+2^m}\equiv z_n\pmod m$ for every $n\ge0$ and every $m\ge1$. This disproves the final conjecture in John C’s question. The algorithm below uses exact rational arithmetic and deterministic tie-breaking. [Original conjecture](https://mathoverflow.net/questions/509100/conjecture-on-bounded-multiplicative-increments-and-equidistribution-modulo-1) · [Executable construction](construct.py)

**Lean verifies the full counterexample.** The standalone file imports Mathlib and proves the explicit negation of the conjecture with moduli restricted to integers greater than one. The theorem `OMA.GreedyJoint.joint_nonperiodicity_conjecture_false` depends only on `propext`, `Classical.choice` and `Quot.sound`. [Complete Lean proof](JointRatioCounterexample.lean)

## 1. A pair of shifted grids

Write $\{u\}=u-\lfloor u\rfloor$. For any shift $c$, exactly $k$ of the $m$ points $\{c+i/m\}$, $0\le i<m$, lie in $[0,k/m)$, for every $0\le k\le m$. To see this, write $\{c\}=(s+\theta)/m$ with integer $s$ and $0\le\theta<1$. The points are one per half-open bin, all at offset $\theta/m$ from its left endpoint.

Start with $r_0=2$. In stage $m\ge1$, given the current ratio $x=r_n$, the next ratio $y=r_{n+1}$ is selected from the $m^2$ indexed choices
$$
y=2+\frac{i}{m}+\frac{j}{mx},\qquad 0\le i,j<m .
$$
Inductively $2\le x,y<7/2$. Fixing $j$ and varying $i$ gives a shifted grid for $\{y\}$. Fixing $i$ and varying $j$ gives a shifted grid for $\{xy\}$, because $xy=2x+xi/m+j/m$. Consequently for grid thresholds $a=k/m$, $b=l/m$, the averages over the $m^2$ choices of $\mathbf 1_{\{y\}<a}$ and $\mathbf 1_{\{xy\}<b}$ are exactly $a$ and $b$. [Lean verification of both shifted-grid counts](ShiftedGrid.lean)

## 2. Selecting one transition

Use all $m^2$ threshold pairs with $1\le k,l\le m$. Write $A_n(a)=\mathbf 1_{\{r_n\}<a}$ and $B_n(b)=\mathbf 1_{\{r_nr_{n+1}\}<b}$. Each candidate transition has an increment vector
$$
\Delta_{a,b}
 = A_n(a)\bigl(B_n(b)-b\bigr)+b\bigl(A_{n+1}(a)-a\bigr).
$$
Every coordinate has mean zero over the choices in the preceding section, and $|\Delta_{a,b}|\le2$. At the start of the stage put $S=0$. Choose the lexicographically first $(i,j)$ such that $S\cdot\Delta\le0$, and replace $S$ with $S+\Delta$. Such a choice exists because the average dot product is zero.

After $h$ transitions, $\|S\|^2\le4m^2h$, since each step increases the squared Euclidean norm by at most $\|\Delta\|^2\le4m^2$. For a fixed rectangle $[0,a)\times[0,b)$ the actual counting discrepancy is $\sum_n(A_n(a)B_n(b)-ab)$. Its difference from $S_{a,b}$ telescopes to $b$ times the difference of two endpoint indicators. Thus on any initial portion of this stage the discrepancy is at most $2m\sqrt h+1$ for every grid rectangle. [Lean proof of the finite selection estimate](GreedyBalance.lean)

Use exactly $m^4$ transitions in stage $m$ and carry its last ratio into stage $m+1$. For an arbitrary anchored rectangle, bracket both thresholds by adjacent grid thresholds, with zero thresholds immediate. The difference in area from either bounding rectangle is at most $2/m$. Hence the completed stage has discrepancy at most $4m^3+1$. After $M$ stages the total discrepancy is $O(M^4)$ and the length is $\sum_{m\le M}m^4$, of order $M^5$. An unfinished next stage contributes at most $(M+1)^4$ to the error. Thus along all prefixes the discrepancy divided by the length tends to zero, uniformly over anchored rectangles. This proves joint equidistribution of $(\{r_n\},\{r_nr_{n+1}\})$.

## 3. Rounding to integers with all periods

Set $z_0=1$. For $n\ge1$ put $j=\lfloor\log_2 n\rfloor$ and take the least integer $z_n\ge r_{n-1}z_{n-1}$ satisfying
$$
z_n\equiv z_{\,n\bmod 2^j}\pmod{j!}.
$$
The referenced term has already been constructed. The rounding error is less than $j!$ and $z_n\ge2^n$, so
$$
0\le z_n/z_{n-1}-r_{n-1}<j!/2^{n-1}\longrightarrow0 .
$$
Here $\log(j!)=O(j\log(j+1))=o(n)$. The one-step ratios are bounded, and multiplying two consecutive ratios gives $z_{n+2}/z_n-r_nr_{n+1}\to0$. Both ratio vectors therefore approach one another on the unit torus. Uniform continuity of continuous test functions preserves equidistribution. [Lean verification of periodic rounding and both ratio limits](PeriodicRounding.lean)

Fix $m\ge1$. Strong induction gives $z_n\equiv z_{n\bmod 2^m}\pmod{m!}$. Below $2^m$ this is immediate. For $n\ge2^m$, $j\ge m$, so reduce the defining congruence modulo $m!$ and apply induction at $n\bmod 2^j<n$. Since $2^m$ divides $2^j$, the index reduces to $n\bmod 2^m$. Thus $2^m$ is a period modulo $m$ from index zero. For every proposed $d$, any prime coprime to $d$ now contradicts the conjectured nonperiodicity.

## Every finite lag dimension

A single sequence can satisfy the stronger condition that for every fixed $d$ all $d$ ratios $z_{n+1}/z_n,\ldots,z_{n+d}/z_n$ have jointly equidistributed fractional parts. The extension has both a probabilistic proof and a deterministic grid construction. [Proof for every finite dimension](AllFiniteDimensions.md)

## Reproduction and related work

Check the standalone Lean file against Lean 4.33.1 and the pinned Formal Conjectures Mathlib. From that Lake workspace run

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /path/to/JointRatioCounterexample.lean
```

Run `python3 construct.py 12` for the first twelve rational target ratios, or `python3 construct.py --integers 12` for the first twelve integers. The Lean rounding function uses a variant that also rounds upward in the required progression and has error at most $2j!$. Its bounds suffice for the same argument.

An alternative proof uses pairs with fixed product and a transfer operator on densities of bounded variation. A separate earlier construction by max-otc answers the one-dimensional marginal question. Chris Sanders also showed that an existing integer example for those marginals can be restricted to a single residue class. [Alternative proof](VariationProof.md) · [Earlier marginal construction](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Sanders’s observation](https://math.stackexchange.com/a/5128594)
