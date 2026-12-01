# Bounds for Jatpil’s reciprocal-exponent sums

[UniformBound.md](UniformBound.md) proves that the absolute value of the sum stays below 10 throughout the unit interval for every degree. This is a written analytic proof, starting from the oscillatory integral proposed by F. Jatpil. [Original question](https://mathoverflow.net/questions/507483)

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

The two printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The sharp all-degree bound of 1 remains open in this work.
