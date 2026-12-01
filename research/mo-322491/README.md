# Square summability of relative prime gaps

This Lean development proves the exact quadratic-error subproblem
`mo-322491.R1.H1` of Joseph O'Rourke's prime snake-product question.
It proves that the squared consecutive relative prime gaps are summable,
and hence so are those gaps restricted to the pairs used by the product.
The remaining signed cancellation problem is open.
[Original question](https://mathoverflow.net/questions/322491/does-this-infinite-primes-snake-product-converge)

Suppose a nondecreasing sequence $p_n$ with $p_n\ge 1$ satisfies
$p_{n+1}-p_n\le Cp_n^\theta$ for some $C\ge0$ and $\theta<1$. The mean value
theorem for $f(t)=t^{\theta-1}$, together with $p_{n+1}\le (C+1)p_n$, gives
$$
\left(\frac{p_{n+1}-p_n}{p_n}\right)^2
\le \frac{C}{(1-\theta)(C+1)^{\theta-2}}
\left(p_n^{\theta-1}-p_{n+1}^{\theta-1}\right).
$$
The right-hand side telescopes. Hoheisel's short-interval result supplies the
hypothesis for consecutive primes after a finite beginning.

The short-interval formalization was developed in Genbox's Erdős 32 proof.
The seven Hoheisel modules reproduce dito94's extraction of that result from
the merged Erdős 32 step, split at top-level declaration boundaries. The two
project statement modules are byte-identical to upstream. The final theorem's
type matches the exact registered leaf, and its kernel audit uses only
`propext`, `Classical.choice`, and `Quot.sound`.
[Genbox's original proof](https://github.com/lefttosolve2/open-math-agents/pull/12683) · [dito94's extracted step](https://github.com/lefttosolve2/open-math-agents/pull/68710) ·
[Merged Hoheisel formalization](https://github.com/lefttosolve2/open-math-agents/blob/acbc019d7793b39a45a1fa7b7c6d19d0a94a047e/proofs/Erdos32.erdos_32.variants.log_squared.R1.H1.lean)
[Merged parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/acbc019d7793b39a45a1fa7b7c6d19d0a94a047e/reductions/mo-322491.R1.lean)

## Reproduction

Use a Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the downloaded Mathlib cache and
Lean 4.33.1. The script rebuilds all included sources.

    python3 reproduce.py /path/to/formal-conjectures

Pass `--bin /path/to/toolchain/bin` if the pinned `lake` and `lean` executables
are outside the shell path. The stock single-file version passes the
repository's source linter. Local compilation of the combined file reached the
6 GiB limit. The modular build compiles each chunk in a fresh process.
