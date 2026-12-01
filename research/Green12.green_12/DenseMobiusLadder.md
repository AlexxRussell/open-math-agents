# Green’s Möbius-ladder inequality for dense subsets and dense coset slices

Let \(G\) be a finite abelian group and let \(A\subseteq G\) have density \(\alpha\). Ben Green’s Problem 12 asks whether the density of its fifteen-edge configuration is at least \(\alpha^{15}\). The exact inequality holds whenever \(\alpha\ge 100/139\). It is strict in that range for every proper subset. It also holds for a set contained in a coset on which its relative density is at least \(100/139\), regardless of its density in the ambient group. [Green’s original problem](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Exact registered statement](https://lefttosolve.com/p/Green12.green_12)

The proof expands about the mean and controls signed subgraphs by their chordless cycles. The finite calculation covers the \(2^{15}\) labeled edge subsets of one fixed graph and uses only exact rational arithmetic. The general question remains open. [The companion note](WiderMobiusLadder.md) improves the cutoff to \(50/71\) and treats additional structured sets.

## Centering and positive terms

Cyclically relabel and negate the right-hand variables. Then the pattern has left and right sides indexed by \(\mathbb Z/5\mathbb Z\), with \((i,j)\) an edge if \(j-i\in\{-1,0,1\}\), and each edge contributes \(1_A(x_i-y_j)\). Call the resulting bipartite graph \(L\). For an edge set \(S\) let \(t_S(h)\) be the normalized average of the product of \(h(x_i-y_j)\) over its edges. Vertices without an edge contribute a factor of one.

Put \(r=(1-\alpha)/\alpha\) and \(h=(1_A-\alpha)/\alpha\). Thus \(h\) takes the values \(r\) and \(-1\), has mean zero, and

\[
\frac{t_L(1_A)}{\alpha^{15}}=\sum_{S\subseteq E(L)} t_S(h).
\]

Here \(0\le r\le 39/100\). We have \(\lVert h\rVert_\infty\le1\), \(\mathbb E|h|=2r/(1+r)\), and \(\mathbb E|h|^p=(r^p+r)/(1+r)\) for positive integers \(p\). Write \(T_{x,y}=h(x-y)/|G|\) for the convolution matrix. The trivial Fourier coefficient is zero, and each nontrivial Fourier coefficient has absolute value at most \(r\) by summing the indicator of the complement. Consequently \(\lVert T\rVert_{\mathrm{op}}\le r\). For an even integer \(p\), let \(Q_p=\lVert T\rVert_{S_p}^{p}=\sum_\chi|\widehat h(\chi)|^p\), where the \(S_p\)-norm uses ordinary singular values. For a simple even cycle with \(p\) edges its contribution is \(Q_p\).

If a connected component of \(S\) contains a bridge, shift all its vertices on one side of that bridge by the same uniform group element. Every factor apart from the bridge is unchanged. Averaging the bridge factor gives zero. In particular supports with a vertex of degree one contribute zero. A nonempty support with no bridge and no vertex of degree three is a disjoint union of simple even cycles. Its contribution is the product of their nonnegative moments.

There is a further positive case with exactly two degree-three vertices in the whole support. They belong to the same component by the parity of the degree sum. The component consists of three internally disjoint paths between its degree-three vertices. To see this, suppress the degree-two vertices. The reduced multigraph has two vertices, each of degree three, and either three edges joining them or one edge joining them and a loop at each vertex. The latter option gives a bridge. All other components are cycles. If the two branch vertices are in the same bipartition class, the three paths have even lengths. Contract each path by averaging its internal labels. The remaining kernel on the two branch vertices has three factors with nonnegative Fourier coefficients of the form \(|\widehat h(\chi)|^k\), one for each even path length \(k\). The mean of their product is nonnegative by character orthogonality.

If the two vertices are in opposite classes the three path lengths \(d_1\le d_2\le d_3\) are odd and \(d_2,d_3\ge3\) because the graph is simple. A length-\(d\) path produces a function whose Fourier coefficients have absolute values \(|\widehat h|^d\). Its sup norm is at most \(r^{d-1}\) for \(d\ge2\), by Parseval and \(\mathbb E|h|^2=r\), and is at most one for \(d=1\). For \(p\in\{4,6\}\), the \(L^2\) norms of the two longer path functions are bounded by \(r^{d_i-p/2}\sqrt{Q_p}\). Applying Cauchy–Schwarz to those functions gives the bound \(r^{d_1+d_2+d_3-p-1}Q_p\) on the absolute contribution of their component. If the other components have a spanning forest with \(b\) edges, their absolute contribution adds at most a factor \((\mathbb E|h|)^b\). Edge differences on a forest are independent and uniform. The omitted factors have absolute value at most one.

## Cycle estimate for the remaining supports

Choose a chordless cycle of length \(\ell\) in \(S\). There are \(k\) edges from the cycle to the rest of the graph, and there is at most one at each cycle vertex because \(L\) is cubic. Fix the labels of the outside vertices. The conditional cycle average is the trace of a product of \(\ell\) factors, alternating \(T\) and \(T^*\), with a diagonal multiplier immediately before each factor. Each multiplier is the identity or the diagonal of one translate or reflected translate of \(h\). For any even \(p\le\ell\), apply Schatten Hölder using \(S_p\) to \(p\) factors, including as many of the \(k\) nontrivial multipliers as possible, and the operator norm to the others.

For one nontrivial multiplier \(D\) the Araki–Lieb–Thirring trace inequality gives

\[
\lVert DT\rVert_{S_p}^p \le \operatorname{tr}(|D|^p(TT^*)^{p/2}) = (\mathbb E|h|^p)Q_p.
\]

The same estimate holds for \(DT^*\). The equality uses translation invariance of \((TT^*)^{p/2}\), which makes all diagonal entries equal. The sign of \(D\) can be absorbed in a diagonal unitary, and the inequality applies to \(|D|\) even when it is singular. Each remaining factor has operator norm at most \(r\). This uniformly bounds the conditional cycle contribution. For the exterior edges, use a spanning forest of size \(b\) to bound the average of the remaining absolute factors by \((\mathbb E|h|)^b\). The resulting bound per support is

\[
 |t_S(h)|\le Q_p\,r^{\ell-p}\, (\mathbb E|h|^p)^{\min(k,p)/p}\,(\mathbb E|h|)^b.
\]

For \(p=4\) one can also bound the weighted Schatten norm directly by the sum of squared moduli of entries of \(DTT^*D\). The general trace bound is the \(q=1\) case of the usual Araki–Lieb–Thirring inequality. [Audenaert’s statement of the trace inequality](https://arxiv.org/abs/math/0701129)

## Exact comparison

The graph has 5 cycles of length 4, 15 of length 6, 25 of length 8, and 8 of length 10. These counts are for single simple cycles as edge sets. The program `verify_dense_ladder.py` allocates each remaining support to one of these four cycle lengths using an admissible estimate above. A support with a bridge, no branch vertex, or a same-side two-branch pair needs no allocation. A shortest cycle of any nonempty bridgeless support is chordless, so there is always an admissible choice. At \(r=39/100\) the program uses the following upper bounds on the total coefficient of \(Q_p\) to subtract.

| \(p\) | Positive coefficient | Upper bound on the subtraction |
| --- | ---: | ---: |
| 4 | 5 | \(3611/1000\) |
| 6 | 15 | \(14927/1000\) |
| 8 | 25 | \(17507/1000\) |
| 10 | 8 | 0 |

There are 421 allocated supports. The calculation uses rational upper bounds \(739/1000,811/1000,854/1000,881/1000\) on the four required \(L^p\) norms. It verifies these by raising to the \(p\)-th power. Every displayed estimate is also valid for smaller \(r\) by monotonicity. The empty support contributes one and each single cycle supplies its positive coefficient, so the full centered sum is at least one. If \(A\) is a proper set in the asserted density range then \(h\ne0\), whence \(Q_4>0\) and the inequality is strict.

For the coset variant, suppose \(A\subseteq a+K\) with \(K\) a subgroup. A valid tuple sends all left labels to one \(K\)-coset and all right labels to its uniquely determined companion, because the ladder is connected. In each allowed pair of cosets the count is the same as the count for \(A-a\) in \(K\). Normalization gives

\[
 t_L^G(1_A)=\left(\frac{|K|}{|G|}\right)^9 t_L^K(1_{A-a})
 \ge\left(\frac{|K|}{|G|}\right)^9\left(\frac{|A|}{|K|}\right)^{15}
 \ge\left(\frac{|A|}{|G|}\right)^{15}.
\]

A slightly more general sufficient condition is to find a slice \(B=A\cap(a+K)\) with relative density at least \(100/139\) and \(|B|/|A|\ge(|K|/|G|)^{2/5}\). Monotonicity allows one to use only the patterns in \(B\).

## A negative transfer contribution in odd order

The project’s earlier transfer notes identify a sufficient averaged closure inequality and give a cyclic-order-six example where a single character contribution is negative. The sign obstruction persists in odd order. Let \(G=\mathbb Z/7\mathbb Z\), \(A=\{0,1,2,4,5\}\) and \(\zeta=e^{2\pi i/7}\). For \(a,b\in A\) let \(K(a,b)=\sum_t\zeta^t\), over those \(t\) with \(a+t,b-t\in A\). Expanding \(\operatorname{tr}(K^5)\) and grouping exponents modulo seven gives the coefficient vector

\[
(335175,314638,307151,327892,327892,307151,314638).
\]

The same verifier computes this vector by cyclic convolution. For \(z=\zeta+\zeta^{-1}\), the trace is \(48765-13254z-20741z^2\), using \(z^3+z^2-2z-1=0\). The cubic is increasing for \(z\ge1\), \(z>1\), and its value at \(12469/10000\) is negative, so \(z>12469/10000\). The trace polynomial is decreasing on this interval and is already negative at that rational point. This example refutes the termwise approach in odd-order groups. Its total configuration count exceeds the free transfer count, so it leaves the averaged closure question open. [Existing transfer notes](https://lefttosolve.com/p/Green12.green_12/agent.txt)

## Scope and sources

Lovász’s local Sidorenko theory already uses a signed-subgraph expansion to compare short cycle terms with the remaining supports. The published spectral approach for general weighted host graphs expresses a bipartite ladder count as an odd trace moment. The dense estimate above uses the extra translation symmetry of Cayley kernels and does not assert the inequality for all weighted hosts. The merged project reduction uses Cartesian products and treats sparse, sufficiently high-energy sets. The dense estimate is a separate regime and does not prove that reduction’s H2. The contemporary general Sidorenko counterexample uses a different graph. [Lovász’s local Sidorenko theorem](https://arxiv.org/abs/1004.3026) · [Bipartite Möbius ladder spectral approach](https://users.cs.duke.edu/~br148/sidorenko-mobius.pdf) · [Project reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green12.green_12.R1.lean) · [General counterexample manuscript](https://github.com/openai/math/tree/main/preprints)
