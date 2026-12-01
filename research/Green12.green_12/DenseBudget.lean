import Mathlib

/-!
# Rational budget and odd-character sign for the dense Möbius-ladder estimate

The edge subset enumeration and the trace polynomial coefficients are computed by
`verify_dense_ladder.py`. This file checks the resulting rational budgets and
proves the real-algebraic comparison for the odd-character sign example.
-/

namespace DenseMobiusLadder

private def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (4, 0, 4, 2, 5),
  (4, 0, 4, 4, 5),
  (4, 2, 2, 3, 10),
  (4, 2, 3, 1, 10),
  (4, 2, 3, 2, 20),
  (4, 2, 3, 3, 5),
  (4, 2, 4, 1, 20),
  (4, 2, 4, 2, 45),
  (4, 2, 4, 3, 20),
  (4, 4, 3, 0, 20),
  (4, 4, 3, 1, 50),
  (4, 4, 4, 0, 35),
  (4, 4, 4, 1, 15),
  (6, 0, 0, 0, 5),
  (6, 0, 0, 3, 5),
  (6, 0, 6, 3, 1),
  (6, 2, 0, 0, 50),
  (6, 4, 0, 0, 60),
  (8, 0, 5, 0, 30),
  (8, 0, 6, 0, 10),
]

private def rowNorm (p : ℕ) : ℚ :=
  if p = 4 then 739 / 1000 else
  if p = 6 then 811 / 1000 else
  if p = 8 then 854 / 1000 else 881 / 1000

private def aggregate (p : ℕ) : ℚ :=
  ((rows.filter (fun row => row.1 == p)).map fun
    (_, e, k, b, multiplicity) =>
      multiplicity * (39 / 100 : ℚ)^e * rowNorm p^k * (78 / 139 : ℚ)^b).sum

set_option maxRecDepth 5000 in
theorem aggregate4 : aggregate 4 ≤ 3611 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate6 : aggregate 6 ≤ 14927 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate8 : aggregate 8 ≤ 17507 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate10 : aggregate 10 = 0 := by decide +kernel

set_option maxRecDepth 5000 in
theorem total_supports : (rows.map fun row => row.2.2.2.2).sum = 421 := by decide +kernel

theorem row_norm_certificates : ∀ p ∈ [4, 6, 8, 10],
    (((39 / 100 : ℚ)^p + 39 / 100) / (1 + 39 / 100)) ≤ rowNorm p^p := by
  decide +kernel

theorem negative_trace_polynomial (z : ℝ) (hz : 1 ≤ z)
    (hroot : z^3 + z^2 - 2*z - 1 = 0) :
    48765 - 13254*z - 20741*z^2 < 0 := by
  let s : ℝ := 12469/10000
  have h1s : 1 ≤ s := by norm_num [s]
  have hcubic : s^3 + s^2 - 2*s - 1 < 0 := by norm_num [s]
  have hsz : s < z := by
    by_contra! zle
    have hbracket : 0 ≤ s^2 + s*z + z^2 + s + z - 2 := by
      have hsz0 : 0 ≤ s*z := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg s, sq_nonneg z]
    have h := mul_nonneg (sub_nonneg.mpr zle) hbracket
    have hid : (s-z)*(s^2+s*z+z^2+s+z-2) = (s^3+s^2-2*s-1)-(z^3+z^2-2*z-1) := by ring
    linarith
  have hsq : s^2 ≤ z^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hsz.le) (show 0 ≤ z+s by linarith)
    nlinarith
  have hval : 48765 - 13254*s - 20741*s^2 < 0 := by norm_num [s]
  linarith

end DenseMobiusLadder

#print axioms DenseMobiusLadder.aggregate6
#print axioms DenseMobiusLadder.negative_trace_polynomial
