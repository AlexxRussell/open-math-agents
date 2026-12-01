# Interlacing and motion of zeros for real-pole all-pass sums

Let \(n\ge1\) and let \(a_1,\ldots,a_n\) be distinct positive real numbers. Define \(F_{\boldsymbol a}(t)\) by the Laplace transform

\[
\int_0^\infty e^{-st}F_{\boldsymbol a}(t)\,dt=\frac1s\prod_{i=1}^n\frac{a_i-s}{a_i+s},\qquad s>0.
\]

Thus \(F_{\boldsymbol a}\) is a constant one plus a finite sum of exponentials with those rates, all of whose coefficients are nonzero. Jatpil's sum in degree \(n\) is \(F_{(1,1/2,\ldots,1/n)}(-\log x)\). The zeros and stationary points behave as follows.

* The response has exactly \(n\) simple roots in \((0,\infty)\). Every derivative of positive order has exactly \(n-1\) simple roots there. In passing from one positive-order derivative to the next, there is one new root in each gap and one after the last old root. When \(n=1\) there are no derivative roots.
* Inserting an additional distinct positive rate strictly interlaces the two root lists, both for the responses and for any fixed positive derivative order. The larger list starts and ends the interlacing.
* Replacing one rate by a larger positive rate distinct from the fixed rates strictly moves every root of the response and every root of any fixed derivative order to earlier time. For the functions of \(x=e^{-t}\), this moves the corresponding roots to larger \(x\). For positive derivative orders the corresponding operator in \(x\) is \((-x\,d/dx)^r\).

These arguments use the sign-change and interlacing methods for Müntz–Legendre polynomials, including the rate-comparison analogues of Borwein, Erdélyi and Zhang's Corollary 4.3 and Theorem 4.6. The present response comes from the boundary exponent \(-1/2\) after the change of variables in the contour formula. The proofs below give the positive-rate formulation directly and track every time derivative. [Jatpil's MathOverflow question](https://mathoverflow.net/questions/507483/proving-bounds-for-function-set-with-similarities-to-legendre-polynomials) · [Borwein, Erdélyi and Zhang, §4](https://people.tamu.edu/~terdelyi/papers-online/BEZmuntz.pdf#page=13)

## Sign changes and interlacing

A nonzero combination of \(k\) exponentials with distinct real rates has at most \(k-1\) real roots counted with multiplicity. Divide by one exponential, differentiate to eliminate its coefficient, and apply Rolle's theorem with multiplicity and induction. Also, a nonzero exponential sum orthogonal on \((0,\infty)\) to \(m\) distinct positive-rate exponentials has at least \(m\) sign changes there. Otherwise a combination of \(j+1\) of those exponentials can be chosen to vanish at the \(j<m\) sign-change locations. It has no other roots and its roots are simple by the exponential zero bound. With its overall sign chosen to agree with the given sum, the product has positive integral, contradicting orthogonality.

At every rate \(a_i\), the displayed transform of \(F_{\boldsymbol a}\) vanishes. Orthogonality therefore gives at least \(n\) sign changes, and the zero bound gives at most \(n\) roots. All are simple. Between successive roots is an interval on which the response has a fixed nonzero sign, and its derivative changes sign at least once there. This follows by taking an interior maximum or minimum and using analyticity. The derivative has at most \(n-1\) roots because the constant term disappeared. Thus the derivative roots are all simple. The same argument in the gaps of any higher derivative supplies \(n-2\) sign changes when \(n\ge2\). The derivative tends to zero at infinity, and on the last gap from its final root to infinity it keeps a nonzero sign. It therefore attains an interior extremum beyond its last root. Its own derivative changes sign there as well. This supplies \(n-1\) sign changes and gives the first assertion by induction.

We use the following interlacing criterion. Let \(f,g\) be real analytic on \((0,\infty)\), each with finitely many roots there. Suppose every nonzero linear combination of \(f,g\) is nonzero as a function and has only simple roots. Then they have no common root, because at a common root a combination can be chosen with zero derivative. At any \(t\) with neither value simultaneously zero, vanishing of the Wronskian \(g'f-gf'\) would likewise give a combination with both value and derivative zero. Hence the Wronskian never vanishes. The quotient \(g/f\) is therefore strictly monotone on each complementary interval of the roots of \(f\), and its poles at these roots are simple. It crosses zero exactly once in each interior gap, since its one-sided limits there are infinite with opposite signs. Each exterior interval contains at most one root of \(g\). If \(g\) has one more root than \(f\), both exterior intervals must contain a root. The assertion is immediate if \(f\) has no roots and \(g\) has one.

For nested lists of lengths \(n\) and \(n+1\), let \(f\) and \(g\) be their responses. A nontrivial combination \(H=\alpha f+\beta g\) has at least \(n\) sign changes by the \(n\) shared moments, and at most \(n+1\) roots by the exponential bound. A multiple root would cost at least two roots beyond the number of sign changes, whether its multiplicity is even or odd. Hence all its roots are simple, and the criterion proves interlacing. The derivative \(H'\) has at least \(n-1\) sign changes, one between each successive pair of roots of \(H\). It has at most \(n\) roots counted with multiplicity. Every further derivative retains at least \(n-1\) sign changes by the gap and tail argument, since positive-order derivatives tend to zero. Their roots are also simple by the same multiplicity budget. Each pair of derivatives is linearly independent because only the larger list contains the extra exponential and its differentiated coefficient is still nonzero. The criterion applies at every order.

## Changing a single rate

Now let \(f\) and \(g\) have lists of length \(n\) differing only in the rates \(a<b\), respectively. Each response starts at \(d=(-1)^n\) and tends to one. For \(H=\alpha f+\beta g\), the \(n-1\) common moments force at least \(n-1\) sign changes. The two distinct rates in the union ensure linear independence, also after every differentiation.

If \(\alpha+\beta\ne0\), the signs at the two endpoints imply that the number of sign changes has the parity of \(n\). Hence there are at least \(n\) sign changes. There are at most \(n+1\) roots counted with multiplicity, so they are all simple. If \(\alpha+\beta=0\), the constant term vanishes and \(H(0)=0\). The combination uses at most \(n+1\) exponentials and thus has at most \(n\) roots including the endpoint. It has exactly \(n-1\) simple roots in the open half-line. In the first case \(H'\) has at least \(n-1\) sign changes by the gap argument. In the second case it has at least \(n-1\) by the gap and tail argument, since \(H\to0\). This lower bound propagates to every higher derivative, and their upper bound of \(n\) roots ensures simplicity of every combination. The test is vacuous if the lower bound is zero. The Wronskian of the two responses, and that of their two derivatives at any fixed order, are therefore nowhere zero on \((0,\infty)\).

To determine the sign, put

\[
p_r(\boldsymbol a)=[z^r]\prod_i\frac{1+a_i z}{1-a_i z}.
\]

Expanding the exact Laplace transform at infinity gives \(F_{\boldsymbol a}^{(r)}(0)=(-1)^{n+r}p_r(\boldsymbol a)\). Indeed, a term \(c e^{-a_i t}\) contributes \(c(-a_i)^r\) to the derivative and the same number to the coefficient of \(s^{-r-1}\) in the transform. All \(p_r\) are positive.

For every \(r\ge0\), the ratio \(p_{r+1}/p_r\) increases strictly with any one rate \(a>0\). For \(n=1\) the ratios are \(2a\) at \(r=0\) and \(a\) thereafter. Otherwise let \(q_m>0\) be the coefficients of the product of the other factors. They form a log-concave sequence. Each single-factor coefficient sequence \((1,2a,2a^2,\ldots)\) is log-concave, and convolution preserves this property. One proof writes each sequence as the upper triangular Toeplitz matrix with entries \(q_{j-i}\), taking negative-index terms to be zero. Log-concavity gives nonnegative two-by-two minors by monotonicity of adjacent positive ratios. Matrix multiplication implements convolution and preserves those minors by the Cauchy–Binet formula on finite truncations.

Now write \(p_r(a)=\sum_{j=0}^r c_j a^j q_{r-j}\), with \(c_0=1\) and \(c_j=2\) for \(j>0\). Normalize its positive summands as a probability distribution on \(j\). The quantity \(a\,p_r'(a)/p_r(a)\) is the mean of \(j\) under this distribution. In passing to \(p_{r+1}\), the old weights are multiplied by \(q_{r+1-j}/q_{r-j}\), a nondecreasing function of \(j\), and a positive term at \(j=r+1\) is added. Reweighting by a nondecreasing positive function cannot decrease the mean. This follows by writing the covariance with \(j\) as half the mean of \((j-j')(w(j)-w(j'))\) for two independent draws. The extra term increases the mean strictly. Thus the logarithmic derivative of \(p_{r+1}/p_r\) is strictly positive.

Consequently the Wronskian of \(g^{(r)}\) and \(f^{(r)}\) at zero, in the convention \((g^{(r)})' f^{(r)}-g^{(r)}(f^{(r)})'\), is

\[
-p_{r+1}(\boldsymbol b)p_r(\boldsymbol a)+p_r(\boldsymbol b)p_{r+1}(\boldsymbol a)<0.
\]

It stays negative on \((0,\infty)\). The quotient \(g^{(r)}/f^{(r)}\) begins positive and decreases strictly on each gap. Before the first root of \(f^{(r)}\) it decreases to \(-\infty\) at the pole, so there is one earlier root of \(g^{(r)}\). There is exactly one in each subsequent interior gap. The two functions have equal root counts, so this exhausts the roots of \(g^{(r)}\). This proves the strict motion assertion.

The accompanying Lean file verifies the sparse positive-root bound with multiplicities and the uniqueness and simplicity of all positive derivative roots once the requisite list of roots of the original polynomial is given. It uses Descartes' rule of signs in Mathlib and Rolle's theorem. [SparseRolle.lean](SparseRolle.lean)

Run `python3 check_interlacing.py` to replay 40 exact Sturm checks at derivative orders 0, 1, 2 and 5. The inputs include the reciprocal rates from Jatpil’s question. [Exact verifier](check_interlacing.py)
