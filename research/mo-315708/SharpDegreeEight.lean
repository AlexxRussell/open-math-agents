import GeneralLowerBound
import LittlewoodBoundEight

/-!
# The exact Littlewood field-degree minimum in degree eight

The ratio set below allows the two roots to satisfy different signed polynomials
of the specified degree. The construction happens to use one polynomial for both.

Source: https://mathoverflow.net/questions/315708
-/

namespace LittlewoodFieldDegree

open Polynomial IntermediateField

noncomputable def degreeRatio (a b : ℂ) : ℚ :=
  (Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) : ℚ) /
  ((Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) : ℚ) *
   (Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) : ℚ))

def signedRoot (d : ℕ) (a : ℂ) : Prop :=
  ∃ p : ℤ[X], p.natDegree = d ∧ (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
    p.eval₂ (Int.castRingHom ℂ) a = 0

def ratios (d : ℕ) : Set ℚ :=
  {r | ∃ a b : ℂ, signedRoot d a ∧ signedRoot d b ∧ a ≠ 0 ∧ b ≠ 0 ∧
    (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧ r = degreeRatio a b}

/-- The same ratio occurs in every degree at least eight. -/
theorem one_eighth_mem (d : ℕ) (hd : 8 ≤ d) : (1 / 8 : ℚ) ∈ ratios d := by
  obtain ⟨a, b, p, haz, hbz, hi, hp, hc, ha, hb, hda, hdb, hdab⟩ :=
    LittlewoodBoundEight.witness d hd
  refine ⟨a, b, ⟨p, hp, hc, ha⟩, ⟨p, hp, hc, hb⟩, haz, hbz, hi, ?_⟩
  norm_num [degreeRatio, hda, hdb, hdab]

/-- The infimum is attained, and its value is exactly one eighth. -/
theorem exact_degree_eight : IsLeast (ratios 8) (1 / 8 : ℚ) := by
  refine ⟨one_eighth_mem 8 le_rfl, ?_⟩
  rintro _ ⟨a, b, ⟨p, hp, _, ha⟩, ⟨q, hq, _, hb⟩, _, _, _, rfl⟩
  have hd : 0 < (8 : ℕ) := by decide
  have hda := simple_degree_pos hd hp ha
  have hdb := simple_degree_pos hd hq hb
  unfold degreeRatio
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  rw [one_mul, mul_comm _ 8]
  exact_mod_cast lower_bound hd a b p q hp hq ha hb

end LittlewoodFieldDegree
