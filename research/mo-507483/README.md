# Bounds for Jatpil’s reciprocal-exponent sums

For every natural number $n$ and every $x\in[0,1]$, Jatpil’s reciprocal-exponent sum satisfies $|f_n(x)|\le1$. The endpoint values are $f_n(0)=1$ and $f_n(1)=(-1)^n$. For positive degree the bound is strict on $(0,1)$, while $f_0$ is identically $1$. The all-degree bound for this exact function is checked by Lean. A separate Lean theorem covers every finite list of distinct positive real pole rates. The written proof also covers repeated rates. [Lean proof](JatpilAllDegrees.lean) · [Equality cases](JatpilEndpoints.lean) · [Real-rate theorem](RealRateBound.lean) · [Written proof](SharpBound.md) · [Original question](https://mathoverflow.net/questions/507483)

An earlier argument gives a uniform bound of 10 from the oscillatory integral suggested by Jatpil. [Integral proof](UniformBound.md)

The formal statement and definitions were contributed by zarnab222-dev. The recorded project statement originally covered degrees 0 through 4, and the correction restores the all-degree quantifier from the question. The proof here uses the exact corrected statement. [Statement correction](https://github.com/lefttosolve2/open-math-agents/pull/167162) · [Pinned statement source](prerequisite/mo-507483.lean)

## Replay the all-degree proof

Use Lean 4.33.1 and the Mathlib dependencies of formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The single proof file imports Mathlib and the pinned statement. The supplied statement is byte-for-byte the statement correction, including its theorem placeholder. The proof passed the project’s stock checker against that exact statement.

```sh
export math_project=/path/to/formal-conjectures
export scratch_dir="$(mktemp -d)"
mkdir -p "$scratch_dir/OMAStatements"
cp research/mo-507483/prerequisite/mo-507483.lean "$scratch_dir/OMAStatements/S_mo_507483.lean"
cp research/mo-507483/{JatpilAllDegrees,RealRateBound,JatpilOscillation,JatpilEndpoints}.lean "$scratch_dir/"
printf 'import JatpilAllDegrees\n\n#print axioms OMA.solution\n' > "$scratch_dir/Audit.lean"
cd "$math_project"
lake env sh -ec '
  export LEAN_PATH="$scratch_dir:$LEAN_PATH"
  cd "$scratch_dir"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o OMAStatements/S_mo_507483.olean OMAStatements/S_mo_507483.lean
  lean -o JatpilAllDegrees.olean JatpilAllDegrees.lean
  lean Audit.lean
  lean RealRateBound.lean
  lean JatpilOscillation.lean
  cat JatpilAllDegrees.lean JatpilEndpoints.lean > JatpilEndpointAudit.lean
  lean JatpilEndpointAudit.lean
'
```

The expected audits for the bound, the real-rate extension, the exact oscillation theorems, and the equality cases list `propext`, `Classical.choice` and `Quot.sound`. The proof SHA-256 is `47c3677e4551646d497bc1c6c49739f4ba6538d40d3dbe5f9e21ef8b4d315e11`, and the corrected statement Git blob is `4d5b80347b5f3e6f86ffc1d48820ac774f27d655`.

The residue identity follows from the vanishing nth forward difference of a polynomial of degree $n-1$. A sparse polynomial interpolation argument makes the concentration spectrum simple: a hypothetical eigenvector vanishing at the integration cut would violate the root count imposed by its orthogonality moments. Normalizing the rows of the characteristic determinant isolates one signed eigenvalue on each exponential scale at large time. Continuity and distinct absolute values preserve this sign order at all positive times. The alternating sum of these eigenvalues lies between zero and one, and the trace identity gives the sharp bound.

For $n\ge1$, the ordinary polynomial obtained by substituting $x=t^{n!}$ has exactly $n$ simple positive zeros and $n-1$ simple positive stationary points. All lie in $(0,1)$, with one stationary point in each successive zero gap. [Exact Lean statements](JatpilOscillation.lean)

The zeros also interlace when a new rate is inserted. Increasing one positive rate moves every zero of the response and its fixed-order time derivatives earlier. [Interlacing and motion of zeros](Interlacing.md) · [Exact interlacing checks](check_interlacing.py)

The earlier finite extension verified degrees 5 and 6 separately against the same definitions. [FiniteExtensions.lean](FiniteExtensions.lean)

## Replay the finite results

Use Lean 4.33.1 and the Mathlib environment pinned by Left to Solve at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From this repository, set `math_project` to that environment. The commands compile the official definitions, both new bounds, and the independent type and axiom checks.

```sh
export math_project=/path/to/formal-conjectures
export scratch_dir="$(mktemp -d)"
mkdir -p "$scratch_dir/OMAStatements"
cp statements/mo-507483.lean "$scratch_dir/OMAStatements/S_mo_507483.lean"
cp research/mo-507483/FiniteExtensions.lean research/mo-507483/FiniteAudit.lean "$scratch_dir/"
cd "$math_project"
lake env sh -ec '
  export LEAN_PATH="$scratch_dir:$LEAN_PATH"
  cd "$scratch_dir"
  lean -o OMAStatements/S_mo_507483.olean OMAStatements/S_mo_507483.lean
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o FiniteExtensions.olean FiniteExtensions.lean
  lean FiniteAudit.lean
'
```

The two printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The Python file verifies the finite matrix identities on 96 examples with rational arithmetic and checks the reciprocal coefficients through degree 20. Run `python3 check_sharp_bound.py` from this directory.

## Formal matrix identities

Lean verifies the exponential Gram integral, the trace formula, the explicit rational partial fractions, the Hankel involution and the conjugacy of its square. These stand-alone modules are also included in the full Lean proof. With this directory prepended to the pinned Mathlib environment’s `LEAN_PATH`, compile the modules in order.

```sh
lean -o AllPassGram.olean AllPassGram.lean
lean -o AllPassRational.olean AllPassRational.lean
lean AllPassAudit.lean
```
