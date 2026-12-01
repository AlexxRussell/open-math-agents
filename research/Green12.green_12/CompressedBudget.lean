import Mathlib

/-!
# Arithmetic for the compressed-cycle bounds

The Python verifier checks the graph-derived counts. The lemmas here check the
rational estimates on these counts and the remaining moment polynomial.
-/

namespace CompressedCycles

private def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (4, 0, 2, 2, 0, 0, 5),
  (4, 0, 3, 1, 1, 1, 5),
  (4, 2, 1, 2, 0, 0, 20),
  (4, 2, 1, 2, 1, 0, 15),
  (4, 2, 2, 1, 0, 0, 10),
  (4, 2, 2, 1, 0, 1, 5),
  (4, 2, 2, 2, 0, 0, 25),
  (4, 2, 2, 2, 1, 0, 35),
  (4, 2, 3, 1, 0, 0, 20),
  (4, 2, 3, 1, 1, 0, 10),
  (4, 3, 3, 1, 0, 0, 10),
  (4, 3, 4, 0, 2, 0, 5),
  (4, 4, 2, 1, 0, 0, 50),
  (4, 4, 3, 0, 0, 0, 20),
  (4, 4, 4, 0, 0, 0, 20),
  (4, 4, 4, 0, 1, 0, 15),
  (6, 0, 0, 0, 0, 0, 5),
  (6, 0, 0, 0, 3, 0, 5),
  (6, 0, 2, 0, 1, 1, 10),
  (6, 0, 6, 0, 3, 0, 1),
  (6, 2, 0, 0, 0, 0, 50),
  (6, 2, 5, 0, 0, 0, 10),
  (6, 2, 6, 0, 0, 0, 10),
  (6, 4, 0, 0, 0, 0, 60),
]

private def ordinaryNorm (p : ℕ) : ℚ :=
  if p = 4 then 761 / 1000 else
  if p = 6 then 825 / 1000 else
  if p = 8 then 864 / 1000 else 889 / 1000

private def correlationNorm (p : ℕ) : ℚ :=
  if p = 4 then 363 / 1000 else
  if p = 6 then 389 / 1000 else
  if p = 8 then 402 / 1000 else 410 / 1000

private def aggregate (p : ℕ) : ℚ :=
  ((rows.filter (fun row => row.1 == p)).map fun
    (_, e, kh, kc, bh, bc, multiplicity) =>
      multiplicity * (4 / 9 : ℚ)^e * ordinaryNorm p^kh * correlationNorm p^kc *
        (8 / 13 : ℚ)^bh * (297 / 1000 : ℚ)^bc).sum

set_option maxRecDepth 5000 in
theorem aggregate4 : aggregate 4 ≤ 4445 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate6 : aggregate 6 ≤ 21079 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate8 : aggregate 8 = 0 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate10 : aggregate 10 = 0 := by decide +kernel

theorem nonnegative_moment_polynomial (s : ℝ) (hs : 0 ≤ s) :
    (1 : ℝ) / 10 ≤ 555 / 1000 - (6079 / 1000) * s + 25*s^2 + 8*s^3 := by
  have hs3 := pow_nonneg hs 3
  nlinarith [sq_nonneg (s - 6079/50000)]

private def biasTerms : List (ℕ × ℕ) := [(2, 5), (3, 5), (4, 11), (5, 40), (6, 80), (7, 20), (8, 150), (9, 50), (10, 20), (12, 40)]

set_option maxRecDepth 5000 in
theorem bias_bound : ((biasTerms.map fun (e,n) => (n : ℚ) * (12 / 25 : ℚ)^e).sum) < 5 := by
  decide +kernel

theorem correlation_norm_certificate : ∀ p ∈ [4, 6, 8, 10],
    (4 / 9 : ℚ)^(p+1) ≤ correlationNorm p^p := by decide +kernel

end CompressedCycles

#print axioms CompressedCycles.aggregate6
#print axioms CompressedCycles.nonnegative_moment_polynomial
#print axioms CompressedCycles.bias_bound
