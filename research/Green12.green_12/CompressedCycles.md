# The Möbius ladder at density 9/13 and for sets with small Fourier coefficients

Let \(A\) be a subset of a finite abelian group \(G\) of positive density \(\alpha\). The sharp Green 12 inequality holds in each of the following regimes.

- \(\alpha\ge 9/13\), with no Fourier assumption.
- \(\alpha\ge1/2\) and \(\max_{\chi\ne1}|\widehat{1_A}(\chi)|\le (144/625)\alpha\).
- At any positive density, put \(M=\max\{\alpha,1-\alpha\}\) and \(w=M/\alpha\). It suffices that \(\max_{\chi\ne1}|\widehat{1_A}(\chi)|/M\le 5/(421w^{11})\).

The first two inequalities are strict for proper sets. This improves the unconditional threshold in `WiderMobiusLadder.md` and gives a separate explicit Fourier condition down to arbitrary density. [Green’s original question](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Exact project formulation](https://lefttosolve.com/p/Green12.green_12)

## Suppressing degree-two vertices

Use the centered expansion over the edge sets of the cubic bipartite ladder \(L\). Let \(g\) be the real centered weight, normalized to have sup norm at most one, let \(\rho=\max_{\chi\ne1}|\widehat g(\chi)|\), and put \(Q_p(g)=\sum_\chi |\widehat g(\chi)|^p\). For a fixed signed support \(S\), choose a chordless even cycle of length \(\ell\). The cycle carries the signed kernel \(T_{x,y}=g(x-y)/|G|\) and its transpose. The non-cycle edges attach to each cycle vertex at most once.

Outside the cycle choose any independent set of degree-two vertices of \(S\), each with at most one neighbor on the cycle. Within the signed product, average their labels out. This replaces each pair of incident edges by a single factor of the autocorrelation \(c=g*\widetilde g\), where \(\widetilde g(x)=g(-x)\) and the convolution uses uniform probability. Because the chosen vertices are independent, these averages multiply. Each new autocorrelation factor is either a multiplier at a single cycle vertex or an edge entirely outside the cycle. No new chord of the cycle arises.

Put \(R=\mathbb E g^2\). Parseval gives

\[
 \lVert c\rVert_\infty\le R,\qquad
 \lVert c\rVert_2^2=Q_4(g)\le \rho^2R,\qquad
 \lVert c\rVert_p^p\le R^{p-1}\rho^2\quad(p\ge2).
\]

After fixing the exterior labels, a cycle multiplier is either one, a translate of \(g\), or a translate of \(c\), allowing reflection as well. As in the earlier dense proof, a diagonal multiplier from a function \(a\) costs at most \(\lVert a\rVert_p\) when paired with \(T\) or \(T^*\) in the Schatten \(p\)-norm. This follows by Araki–Lieb–Thirring and the constant diagonal of \((TT^*)^{p/2}\). In the operator norm it costs at most \(\lVert a\rVert_\infty\). Apply Schatten Hölder using \(p\) Schatten factors and \(\ell-p\) operator factors, for any \(p\in\{4,6,8,10\}\) with \(p\le\ell\).

After this uniform conditional bound, keep any forest from the exterior edges. Differences along its edges are independent and uniform, so each kept original factor costs \(\mathbb E|g|\), and each kept autocorrelation factor costs at most \(\rho\sqrt R\). All unkept factors have modulus at most one. The verifier first takes a spanning forest of the autocorrelation edges, and then extends it using the ordinary edges. Any such forest suffices. The theta estimates, cycle counts and bridge cancellation from the earlier proof remain available. [Earlier dense proof](DenseMobiusLadder.md) · [Araki–Lieb–Thirring inequality](https://arxiv.org/abs/math/0701129)

## Unconditional dense cutoff

Take \(g=(1_A-\alpha)/\alpha\) so \(R=r=(1-\alpha)/\alpha\) and \(\rho\le r\). The range \(\alpha\ge9/13\) gives \(r\le4/9\) and \(\lVert g\rVert_\infty\le1\). Now an autocorrelation multiplier costs at most \(r^{1+1/p}\) in the Schatten estimate and \(r\) in the operator estimate. Each exterior autocorrelation edge in the chosen forest costs at most \(r^{3/2}\). The verifier checks rational upper bounds on these costs at \(r=4/9\), which also bound the costs for smaller \(r\).

The total potentially negative contributions are at most \(4.445Q_4+21.079Q_6\). The single even cycles contribute \(5Q_4+15Q_6+25Q_8+8Q_{10}\). Write \(s=|\widehat g(\chi)|^2\) for each character separately. The difference is bounded below by the sum of

\[
s^2(0.555-6.079s+25s^2+8s^3).
\]

The quadratic part has negative discriminant and positive leading coefficient, and \(s\ge0\). Thus the centered expansion is at least one and is strictly greater if \(Q_4>0\). The containing-coset corollary in the earlier note applies with this new density threshold as well.

## Fourier criterion at any density

Take \(g=(1_A-\alpha)/M\) with \(M=\max\{\alpha,1-\alpha\}\). Then \(R\le1\) and \(1_A=\alpha(1+wg)\), with \(w=M/\alpha\ge1\). Every autocorrelation multiplier paired with a Schatten 4 factor costs at most \(\rho^{1/2}\). Each independent exterior autocorrelation costs at most \(\rho\). Use \(p=4\) on the cycle and ignore the damping from ordinary exterior factors. For an odd-path theta, use the direct path proof. If the first path is a single edge, it gives exponent \(e-5\) in \(\rho\) for a theta with \(e\) edges. If the shortest path has length at least three, use \(\lVert g_d\rVert_\infty\le\rho^{d-2}R\) for that path, giving exponent \(e-6\). In each case the scale factor is \(Q_4(g)\).

For each of the same 421 potentially negative supports, the verifier chooses the largest allowed exponent of \(z=\sqrt\rho\). The frequencies of those exponents are

| Exponent of \(z\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Supports | 5 | 5 | 11 | 40 | 80 | 20 | 150 | 50 | 20 | 40 |

When \(w=1\), the sum of the resulting coefficients is less than five at \(z=12/25\), so five positive four-cycle terms suffice. When \(w>1\), each negative coefficient is at most \(\rho w^{15}\), because every listed exponent is at least two and every support has at most fifteen edges. The five four-cycle terms now have coefficient \(5w^4\); comparison gives the stated general sufficient condition.

Run `python3 verify_compressed_ladder.py` for both exact comparisons. This does not establish the sharp bound for all finite abelian sets, nor the general low-density H2 in the project’s tensor-power reduction. [Merged reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green12.green_12.R1.lean) · [Pending energy split](https://github.com/lefttosolve2/open-math-agents/pull/171137)
