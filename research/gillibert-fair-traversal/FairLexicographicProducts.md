# Uniform Hamiltonian cycles in lexicographic products

Let \(G\) be a finite connected simple \(d\)-regular graph of order \(n\ge2\). Write \(G[H]\) for the lexicographic product, with one copy of \(H\) above each vertex of \(G\) and all cross edges between copies above adjacent vertices.

If \(H\) is any regular simple graph of order \(b>d\), then \(G[H]\) has a rational distribution of Hamiltonian cycles in which every edge has the same probability of occurring. The hypotheses allow \(H\) to be disconnected. They require neither factor to be Hamiltonian or vertex-transitive.

Deleting a uniformly chosen edge of a sampled cycle gives a rational uniform-edge distribution of Hamiltonian paths. Clearing denominators gives the finite multiset required by [Gillibert's Fair Traversal Conjecture](https://github.com/Gillibert/ConjecturesGillibert/blob/main/fair_traversal_conjecture.tex). This proves a family of instances and leaves the general conjecture open.

## Base tours and marginals

Lifting a base walk to a cycle in a blow-up is a classical construction, including the edgeless-fiber case. The argument here tracks both the projected tour multiplicities and the within-fiber incidences. See [Kaiser and Kriesell, Lemma 2 and Observation 10](https://home.zcu.cz/~kaisert/papers/lexipan.pdf).

Write \(\delta\) for the degree of \(H\). The product has \(nb\) vertices and degree \(bd+\delta\), so the desired cycle marginal for every edge is
\[
p_*=\frac{2}{bd+\delta}.
\]
The expected number of internal edges in a given fiber must therefore be
\[
B=\frac{b\delta}{bd+\delta}.
\]

For any integer \(t\) with \(d\le t\le b\), construct a finite random closed tour of \(G\) with exactly \(t\) departures from each vertex and with expected multiplicity \(2t/d\) for each undirected edge. Start with the directed graph containing both arcs of every edge of \(G\). Its arc set is the edge set of a \(d\)-regular bipartite graph after making a source and a target copy of \(V(G)\). Hall's theorem gives a perfect matching, and iterating on the remaining regular bipartite graph partitions the arcs into \(d\) directed cycle covers. Sample \(t-d\) of these covers independently and uniformly with replacement and add their arcs to the initial digraph. It stays strongly connected, and indegree and outdegree are both \(t\). An Euler tour has the specified departure counts. Each original directed arc has expected multiplicity \(1+(t-d)/d=t/d\).

Suppose each fiber independently supplies \(t\) ordered, oriented nonempty paths, called blocks, that partition its vertices. Assign them to its \(t\) occurrences in the Euler tour and concatenate around the tour. Every transition between blocks is an edge of \(G[H]\), and the result is a Hamiltonian cycle. Conditional on the tour, if each block endpoint is uniform in \(V(H)\), then each fixed blown-up edge lying above \(uv\in E(G)\) appears with conditional expected multiplicity equal to the number of \(uv\)-traversals divided by \(b^2\). Independence here only concerns the two distinct fibers at one transition. Since a Hamiltonian cycle of length \(nb\ge3\) uses any edge at most once, the marginal for an external edge is
\[
\frac{2\,\mathbb E[t]}{d b^2}.
\]
Thus the required edge balance follows if the expected internal incidence of every edge of every fiber is \(p_*\) and \(\mathbb E[t]=b-B\). Indeed,
\[
\frac{2(b-B)}{d b^2}=\frac{2}{bd+\delta}.
\]

If \(\delta=0\), take every block to be a singleton and randomly order the vertices of each fiber. This gives \(t=b\) and the claimed uniform distribution.

## Matching blocks

A proper edge coloring of \(H\) exists with \(q=\delta+1\) colors by Vizing's theorem. It can be chosen to have color classes whose sizes differ by at most one. To see this, minimize the sum of squared color-class sizes among proper \(q\)-colorings. If two classes have sizes differing by at least two, their union consists of alternating paths and even cycles. One path has one more edge in the larger class than in the smaller one. Interchanging the two colors on that path decreases the sum of squares, a contradiction. In particular all class sizes are at least
\[
R=\left\lfloor\frac{b\delta}{2(\delta+1)}\right\rfloor.
\]

For any integer \(0\le r\le R\), take a random \(r\)-matching that uses every fiber edge with the same probability. For \(r>0\), select a color with probability proportional to its size and then select a uniform \(r\)-subset of its edges. The marginal of each edge is \(r/|E(H)|\). For \(r=0\), use the empty matching. Each vertex is matched with probability \(2r/b\) by regularity.

Choose a common integer \(r\) for all fibers, with mean \(B\), supported on \(\lfloor B\rfloor,\lceil B\rceil\). For this choice to be available, it suffices that \(\lceil B\rceil\le R\) and \(B\le b-d\). Conditional on \(r\), independently sample an \(r\)-matching in each fiber, orient each of its edges uniformly, and assign the resulting edge blocks and remaining singleton blocks uniformly to the \(t=b-r\) occurrences. At a specified occurrence, a specified vertex occurs as the initial endpoint with probability
\[
\frac{1}{t}\left(1-\frac12\frac{2r}{b}\right)=\frac1b.
\]
The same calculation holds for the terminal endpoint. Each internal edge has unconditional marginal \(B/|E(H)|=p_*\), and the external computation above applies.

The bound \(B\le b-d\) follows from \(\delta<b\) and \(b\ge d+1\), since
\[
B<\frac b{d+1}\le b-d.
\]
We check the matching-size bound in the two base-degree cases below.

## Base degree at least two

For \(b\ge8\), we have
\[
\frac{b\delta}{2(\delta+1)}-\frac{b\delta}{\delta+2b}\ge1
\qquad(1\le\delta\le b-1).
\]
After multiplying by the positive denominators, this is equivalent to
\[
b\delta(2b-\delta-2)-2(\delta+1)(\delta+2b)\ge0.
\]
The left side is concave in \(\delta\). At \(\delta=1\) it is \(2b^2-11b-4\); at \(\delta=b-1\) it is \(b(b^2-8b+3)\). Both are nonnegative for \(b\ge8\). The term \(\frac{b\delta}{\delta+2b}\) dominates \(B\) because \(d\ge2\). Thus \(\lceil B\rceil\le R\). For \(3\le b\le7\), direct substitution of \(1\le\delta<b\) with \(b\delta\) even gives the same bound, with the sole failure \((d,b,\delta)=(2,4,3)\). That fiber is complete, a case treated below.

## Base degree one

First suppose \(1\le\delta<\lfloor b/2\rfloor\). For \(b\ge10\), the bound \(\frac{b\delta}{2(\delta+1)}-\frac{b\delta}{\delta+b}\ge1\) is equivalent to
\[
b\delta(b-\delta-2)-2(\delta+1)(\delta+b)\ge0.
\]
Again this is concave in \(\delta\). At the endpoints \(\delta=1\) and \(\delta=b/2-1\) of a containing interval, its values are \(b^2-7b-4\) and \(b(b^2/4-5b/2+2)\), both nonnegative for \(b\ge10\). For \(2\le b\le9\), direct substitution of the permitted \(\delta\) with \(b\delta\) even gives \(\lceil B\rceil\le R\). Thus the matching-block construction applies to these fibers.

Now suppose \(\lfloor b/2\rfloor\le\delta\le b-2\). Set \(q=\lfloor b/2\rfloor\). We will sample a \(q\)-matching with uniform edge marginals and then sample an \(r\)-subset of its edges. This makes the construction available for every \(0\le r\le q\). We have \(B\le q\). For \(b\) even this follows from \(\delta<b\). For \(b\) odd it follows by multiplying out the inequality \(\delta(b+1)\le b(b-1)\), which holds for \(\delta\le b-2\).

To construct the \(q\)-matching distribution, every proper nonempty vertex set of \(H\) has at least \(\delta\) edges crossing its cut. If \(a\) is the size of its smaller side, then \(1\le a\le\delta\), and at least \(a(\delta-a+1)\ge\delta\) edges cross. Put \(x_e=q/|E(H)|\) on every fiber edge. The sum incident to each vertex is \(2q/b\le1\). For a proper odd vertex set \(S\), the cut bound gives \(|E(H[S])|\le\delta(|S|-1)/2\), so the sum of the \(x_e\) inside \(S\) is at most \((|S|-1)/2\). For the full vertex set when \(b\) is odd, that bound is attained. This verifies all constraints of [Edmonds' matching polytope theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf). The vector is a convex combination of matching incidence vectors. Its total mass is \(q\), the maximum possible size, so every matching used has size \(q\). The convex coefficients can be chosen rational: reduce a convex representation to affinely independent support by eliminating affine dependencies, then solve the resulting rational linear system.

## Complete fibers

If \(H=K_b\), use either \(t=b\) singletons or a uniform random permutation of each fiber split into \(t=d\) predetermined nonempty blocks. In the second case each fiber has \(b-d\) internal edges. Every internal edge has the same probability of inclusion by symmetry of the permutation. Each block endpoint has a uniform marginal in its fiber in both constructions. Blend the two constructions to make the expected count in each fiber \(B\), using \(0\le B\le b-d\).

All choices have finite supports and rational probabilities. The vertices of the Hamiltonian cycle are distinct and exhaust all \(nb\) product vertices. After the uniform cut each edge marginal is multiplied by \(1-1/(nb)\), so the resulting distributions have positive common marginals.

## Smaller fibers for even degree or large odd cuts

The threshold improves to \(b>\lceil d/2\rceil\) when \(d\) is even or every odd vertex set of \(G\) has at least \(d\) edges crossing its cut. The latter condition holds in a connected vertex-transitive graph by Mader's edge-connectivity theorem. It also holds in a bridgeless cubic graph, because every odd cut has odd size and no cut has size one.

For even \(d\), use one copy of each edge of \(G\) as the starting connected Eulerian multigraph. This gives \(t_0=d/2\) visits at each vertex. For odd \(d\), use one copy of each edge and add a random perfect matching with constant edge marginal \(1/d\). Such a matching exists by the odd-cut form of Edmonds' theorem. Indeed, the vector with value \(1/d\) on each edge has sum one at every vertex and at least one across every odd cut. The weights can again be rational. The starting multigraph has \(t_0=(d+1)/2\) visits at each vertex. In both cases, its expected multiplicity on every edge is \(2t_0/d\).

Orient this starting multigraph along an Euler tour. To obtain \(t\ge t_0\) visits at each vertex, add \(t-t_0\) uniform directed cycle covers as before. The underlying directed multigraph remains strongly connected and balanced. Its expected multiplicity on each undirected edge is \(2t/d\), as required by the marginal calculation.

Only the range \(\lceil d/2\rceil<b\le d\) remains, since larger fibers were handled above. In this range \(B<1\) because \(\delta<b\le d\). Use a common matching size \(r=1\) with probability \(B\), and \(r=0\) otherwise. Conditional on \(r=1\), choose a uniform edge of \(H\) independently in every fiber. Since \(H\) is regular, the uniform-endpoint calculation applies. The inequality \(b-1\ge t_0\) ensures that either block count is feasible. If \(H\) has no edges, use only singletons.

For completeness, the edge-connectivity fact follows by choosing a minimum edge cut whose smaller side \(A\) has the least possible size. Submodularity of the cut-size function implies that every two automorphic images of \(A\) are disjoint or equal: a nonempty proper intersection would give another minimum cut with smaller side. Thus any two vertices of \(A\) are carried to one another by an automorphism preserving \(A\). If their common number of neighbors outside \(A\) is \(e\ge1\), the cut has size \(|A|e\), and \(d\le |A|-1+e\le |A|e\). The singleton cut gives equality. See [Watkins, *Connectivity of transitive graphs*](https://doi.org/10.1016/S0021-9800(70)80005-9) for the classical results.

## References and checks

The edge-coloring input is [Vizing, 1964](https://cir.nii.ac.jp/crid/1571980075458819456?lang=en). Baranyai and Szász proved the integral Hamiltonian-decomposition theorem when both factors have Hamiltonian decompositions. [Baranyai and Szász, 1981](https://doi.org/10.1016/0095-8956(81)90028-9)

Earlier partial results on Fair Traversal cover abelian Cayley graphs, other Cayley families, Cartesian products, and several special graph classes. [Public research record](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-28-000040) · [project discussion](https://lefttosolve.com/p/gillibert-fair-traversal)

[LexicographicBalance.lean](LexicographicBalance.lean) verifies the rational marginal identities, large-parameter inequalities, and both small-integer boundary checks. It compiles on Lean 4.33.1 with the project's pinned Mathlib and uses only the standard axioms. The graph-theoretic construction is given in the written proof above.
