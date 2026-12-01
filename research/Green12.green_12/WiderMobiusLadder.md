# A wider density range and complements in a single coset

Green’s Möbius-ladder inequality holds for every finite abelian group if \(|A|/|G|\ge 50/71\). It is strict for proper sets in this range. Separately, the sharp inequality holds whenever \(G\setminus A\) lies in one coset of a proper subgroup, including cases of ambient density \(1/2\). These extend the dense estimate. [The next note](CompressedCycles.md) lowers the unconditional cutoff to \(9/13\) and gives explicit Fourier criteria at every density. The full problem remains open. [Green’s original question](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

## Joint control of cycle moments

Retain the centered expansion and the chordless-cycle and theta bounds in `DenseMobiusLadder.md`. At \(r\le21/50\), we have \(\alpha\ge50/71\). The same edge-subset enumeration uses \(751/1000,819/1000,860/1000,886/1000\) as rational upper bounds on \(\lVert h\rVert_p\) for \(p=4,6,8,10\), respectively. For each remaining signed support, it chooses one admissible bound relative to \(Q_p\). If \(B_p\) is the total coefficient of the corresponding upper bounds, the verifier gives

\[
B_4\le 4.407,\quad B_6\le 22.327,\quad B_8=B_{10}=0.
\]

In this comparison a deficit in the sixth moment can be paid for jointly by the fourth and eighth moments. Write \(s_\chi=|\widehat h(\chi)|^2\). Using the counts of simple cycles, the contribution past the empty support is bounded below by

\[
\sum_\chi s_\chi^2\left(0.593-7.327s_\chi+25s_\chi^2+8s_\chi^3\right).
\]

The quadratic part is positive for every real argument since \(4\cdot25\cdot0.593>7.327^2\), and the cubic term is nonnegative for \(s_\chi\ge0\). This proves the sharp inequality and strictness when \(h\ne0\). The same dense-containing-coset and dense-slice corollaries hold with the improved threshold \(50/71\).

The signed-subgraph expansion and the use of short cycle terms to dominate longer signed terms are classical in Lovász’s local Sidorenko theory. The explicit constant here uses translation-invariant convolution, bounds on the weighted cycle factors, and the exact subgraphs of the fifteen-edge ladder. Zhao’s Fourier positivity for even subdivisions is closely related to the same-side theta case. Those subdivision theorems concern a different class from the full cubic ladder. [Lovász on local Sidorenko](https://arxiv.org/abs/1004.3026) · [Zhao on even subdivisions over abelian groups](https://arxiv.org/abs/2507.15723)

## The exceptional coset

Translate \(A\) so its complement lies in a proper subgroup \(K\). Put \(q=|G/K|\), \(B=A\cap K\), and \(p=|B|/|K|\). The ambient density is \(\alpha=(q-1+p)/q\). If \(q\ge4\), the preceding dense theorem applies since \(\alpha\ge3/4\). Only \(q=2,3\) remain.

Use the difference-variable form of the pattern and condition on the quotient labels of its ten vertices. An edge with unequal quotient labels costs nothing, as all elements outside \(K\) are in \(A\). For the remaining edges choose the same representative for each quotient label. The differences on each remaining edge then lie in \(K\) and must belong to \(B\). The active connected components are induced subgraphs on vertices with one quotient label. Unless the labels are all equal, each component omits at least one of the ten vertices of the full ladder. Thus at least one of its two bipartition classes has at most four vertices. Sidorenko’s theorem for this graph class bounds its conditional pattern density below by \(p^{e}\), where \(e\) is the component’s edge count. The components use independent vertex labels, so these bounds multiply. This applies to the bipartite kernel \(1_B(x-y)\), whose mean is \(p\). [Sidorenko’s integral inequality for graphs with a small part](https://doi.org/10.1515/dma.1992.2.5.489)

Let \(N_{q,k}\) be the number of quotient labelings with exactly \(k\) of the fifteen edges having equal labels. The full ladder is connected, so \(N_{q,15}=q\) counts exactly the constant labelings. Discarding them altogether and scaling by \(q^{15}\), the gap between the conditional lower bound and the desired answer is

\[
P_q(p)=q^5\sum_{k=0}^{14}N_{q,k}p^k-(q-1+p)^{15}.
\]

The verifier establishes positivity over \(0\le p\le p_0(q)=100q/139-q+1\). It counts all \(q^{10}\) assignments, treats \(P_q(p_0 s)\) as degree 15, and checks that all 16 of its Bernstein coefficients exceed 43 for \(q=2\) and 36,000 for \(q=3\). For a polynomial \(\sum_i a_i s^i\) of degree at most 15, its coefficient of \(\binom{15}{j}s^j(1-s)^{15-j}\) is \(\sum_{i\le j} a_i\binom{j}{i}/\binom{15}{i}\), by the binomial theorem. On \([0,1]\) these Bernstein basis polynomials are nonnegative and sum to one. For \(p\ge p_0(q)\) the earlier dense theorem already applies to \(A\) itself. This leaves no gap in \(p\).

In particular, if a nontrivial character achieves \(|\widehat{1_A}(\chi)|=1-\alpha\), then all elements of the complement have the same value of that character by equality in the triangle inequality. They lie in one coset of its proper kernel, so the exceptional-coset case applies.

## Complementary translates

Suppose instead that there is a group element \(t\) with \(A+t=G\setminus A\). This forces density \(1/2\). The same sharp bound holds without any assumption on cosets. With the centering used above, \(h(x+t)=-h(x)\). In the summand for any edge set having an odd-degree vertex, shift that vertex’s independent label by \(t\). Each incident factor changes sign, including for the opposite endpoint convention since \(h(x-t)=-h(x)\). The summand is its own negative and vanishes. Every remaining support is an even-degree subgraph of a cubic bipartite graph, hence a union of even cycles and isolated vertices. Its contribution is nonnegative.

The same reasoning has a Fourier version for weighted hosts. If the symmetric support of the nontrivial Fourier coefficients of the centered weight contains no triple with product the trivial character, including triples with repetitions, no nonzero Fourier term can use three edges at a vertex. A degree-one vertex is impossible as well. All surviving edge supports are again unions of even cycles. This Fourier condition applies to complementary translates because each character in the support has value \(-1\) at \(t\).

Run `python3 verify_wider_ladder.py` to replay the exact moment and quotient bounds. `WiderBudget.lean` checks the tabulated rational inequalities and the polynomial sign. `TranslationCancellation.lean` checks the sign-reversing reindexing and cancellation at an odd-incidence vertex.
