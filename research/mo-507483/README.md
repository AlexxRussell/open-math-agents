# Bounds for Jatpil’s reciprocal-exponent sums

For every degree, the absolute value of Jatpil’s reciprocal-exponent sum is at most 1 on the unit interval. Equality holds at both endpoints. The proof treats arbitrary positive real pole rates through a finite-dimensional Hankel operator and its ordered eigenvalues. [All-degree proof](SharpBound.md) · [Original question](https://mathoverflow.net/questions/507483)

An earlier argument gives a uniform bound of 10 from the oscillatory integral suggested by Jatpil. [Integral proof](UniformBound.md)

[FiniteExtensions.lean](FiniteExtensions.lean) proves the sharper bound of 1 at degrees 5 and 6. It uses the exact function from the project statement contributed by zarnab222-dev. The source theorem there covers degrees 0 through 4. [Project statement](../../statements/mo-507483.lean)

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

The two printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The all-degree proof is written mathematics. The Python file verifies the finite matrix identities on 96 examples with rational arithmetic and checks the reciprocal coefficients through degree 20. Run `python3 check_sharp_bound.py` from this directory.

## Formal matrix identities

Lean verifies the exponential Gram integral, the trace formula, the explicit rational partial fractions, the Hankel involution and the conjugacy of its square. The proof of simplicity and sign alternation is in the written all-degree argument. With this directory prepended to the pinned Mathlib environment’s `LEAN_PATH`, compile the modules in order.

```sh
lean -o AllPassGram.olean AllPassGram.lean
lean -o AllPassRational.olean AllPassRational.lean
lean AllPassAudit.lean
```
