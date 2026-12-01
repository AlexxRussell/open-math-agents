# Erdős 982 balanced-cap refutation

This certificate proves `Erdos982.erdos_982.R1.H2.R1.H1.R1.H4`, the statement `(caseCnf 4 8).Unsat` in the merged balanced-cap reduction. The three cap chords divide the twelve cyclic positions into arcs of four edges each.

The certificate uses 3,887 geometry clauses from the exact reduction and 6,536 learned clauses. Each learned clause follows by reverse unit propagation from earlier clauses. The final learned clause is empty.

- [RupCore.lean](RupCore.lean) proves that a checked input code selects a clause of the exact formula, using the merged reduction's `block_sound` lemma. It applies strong induction to the learned clauses.
- [RupLogic.lean](RupLogic.lean) proves that a successful unit propagation refutes the assumption that all literals of the new clause are false. The kernel checks each finite computation with `decide +kernel`.
- [RupData.lean](RupData.lean) contains the numeral tables for clauses, ordered hints, variable numbering and geometry codes. [generate_data.py](generate_data.py) reproduces the identical Lean source from [certificate.json.gz](certificate.json.gz).
- [RupShared.lean](RupShared.lean) joins adjacent checked intervals. [audit.py](audit.py) generates and checks each interval module, then compiles the exact theorem and prints its axioms.

The SAT solver was used to find the initial refutation. Reproduction needs only the stored data, Python and Lean. The geometry check, each learned addition, and the exact theorem are all independently checkable.

## Reproduction

Run the reproducer from a Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib cache and Lean 4.33.1.

```sh
lake env python3 /path/to/erdos982-balanced-cap/reproduce.py \
  --oma /path/to/open-math-agents --work /path/to/new-audit-directory
```

Use an Open Math Agents checkout containing commit `5eb1973eae6feb75ec6bbc6dce457d39b2b52078`. The reproducer checks the three reduction source hashes and rebuilds the dependencies with their pinned Lean options. Dependency builds run serially and default to an 8,192 MiB Lean allocator limit. Use `--dependency-memory-mib` to change that limit. The certificate audit runs one Lean process at a time with a 6,144 MiB allocator cap and an overall 1,800-second wall limit. Both phases write their outputs in the requested work directory.

The proof is preserved as a modular research artifact. The Left to Solve submission for this target has a 512 KiB single-file limit. The current data and verification need multiple modules.

## Recorded verification

The local audit recompiled all 10,423 clauses and then checked the exact type of `OMA.solution`.
The final result took 830.45 seconds. The axiom audit reported `Classical.choice`, `Quot.sound`, `propext`.

The run used Lean's `-M 6144` allocator limit. macOS reported a peak child RSS of 6,509,559,808 bytes.
These measurements describe the local modular verification.

- [RupComplete.lean](RupComplete.lean)
- [Audit report](audit-report.json)
- [Final Lean output](audit-output.txt)
- [Interval verification log](audit-journal.txt)

## Clean reproduction

The corrected entry point rebuilt all 285 pinned dependencies in a new directory and produced the same exact axiom audit.
It regenerated the same certificate data byte for byte. All 3,887 geometry clauses and 6,536 learned clauses passed again.
The certificate phase took 1050.08 seconds with a peak child RSS of 6,509,461,504 bytes.
[Clean reproduction report](clean-audit-report.json)
