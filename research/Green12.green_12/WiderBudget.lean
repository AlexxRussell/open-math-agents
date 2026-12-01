import Mathlib

/-!
# Arithmetic certificates for the wider Möbius-ladder ranges

The Python enumeration verifies the graph-derived lists. This file checks the
rational moment budgets and the Bernstein coefficients of the two polynomials.
-/

namespace WiderMobiusLadder

private def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (4, 0, 4, 2, 5),
  (4, 0, 4, 4, 5),
  (4, 2, 3, 1, 10),
  (4, 2, 3, 2, 20),
  (4, 2, 3, 3, 5),
  (4, 2, 4, 1, 20),
  (4, 2, 4, 2, 35),
  (4, 2, 4, 3, 15),
  (4, 4, 3, 0, 20),
  (4, 4, 3, 1, 50),
  (4, 4, 4, 0, 35),
  (4, 4, 4, 1, 15),
  (6, 0, 0, 0, 5),
  (6, 0, 0, 3, 5),
  (6, 0, 2, 3, 10),
  (6, 0, 5, 2, 10),
  (6, 0, 5, 3, 5),
  (6, 0, 6, 3, 1),
  (6, 2, 0, 0, 50),
  (6, 2, 5, 0, 30),
  (6, 2, 6, 0, 10),
  (6, 4, 0, 0, 60),
]

private def rowNorm (p : ℕ) : ℚ :=
  if p = 4 then 751 / 1000 else
  if p = 6 then 819 / 1000 else
  if p = 8 then 860 / 1000 else 886 / 1000

private def aggregate (p : ℕ) : ℚ :=
  ((rows.filter (fun row => row.1 == p)).map fun
    (_, e, k, b, multiplicity) =>
      multiplicity * (21 / 50 : ℚ)^e * rowNorm p^k * (42 / 71 : ℚ)^b).sum

set_option maxRecDepth 5000 in
theorem aggregate4 : aggregate 4 ≤ 4407 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate6 : aggregate 6 ≤ 22327 / 1000 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate8 : aggregate 8 = 0 := by decide +kernel

set_option maxRecDepth 5000 in
theorem aggregate10 : aggregate 10 = 0 := by decide +kernel

theorem nonnegative_moment_polynomial (s : ℝ) (hs : 0 ≤ s) :
    (1 : ℝ) / 20 ≤ 593 / 1000 - (7327 / 1000) * s + 25*s^2 + 8*s^3 := by
  have hs3 := pow_nonneg hs 3
  nlinarith [sq_nonneg (s - 7327/50000)]

private def labelCounts (q : ℕ) : Fin 16 → ℕ :=
  if q = 2 then ![2, 0, 0, 20, 40, 80, 160, 210, 210, 160, 80, 40, 20, 0, 0, 2]
  else ![306, 930, 3300, 7590, 11430, 12960, 10860, 6750, 3060, 1350, 330, 120, 60, 0, 0, 3]

private def cutoff (q : ℕ) : ℚ := (100 : ℚ)*q/139 - q + 1

private def monomial (q : ℕ) (i : Fin 16) : ℚ :=
  ((if i.val < 15 then (q : ℚ)^5 * labelCounts q i else (0 : ℚ)) -
    (Nat.choose 15 i.val : ℚ) * ((q : ℚ) - 1)^(15 - i.val)) * cutoff q ^ i.val

private def coefficient (q : ℕ) (j : Fin 16) : ℚ :=
  ∑ i : Fin 16, monomial q i * (Nat.choose j.val i.val : ℚ) / (Nat.choose 15 i.val : ℚ)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem quotient2_floors : ∀ j : Fin 16, 43 < coefficient 2 j := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem quotient3_floors : ∀ j : Fin 16, 36000 < coefficient 3 j := by decide +kernel

end WiderMobiusLadder

#print axioms WiderMobiusLadder.aggregate6
#print axioms WiderMobiusLadder.nonnegative_moment_polynomial
#print axioms WiderMobiusLadder.quotient3_floors
