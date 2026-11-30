import Mathlib

/-!
# A degree lower bound for the field-degree ratio

If two complex numbers satisfy positive-degree integer polynomials of degree d,
the product of their individual degrees is at most d times their joint degree.
The result also applies without a coefficient bound or a multiplicative-independence hypothesis.

Source: https://mathoverflow.net/questions/315708
-/

namespace LittlewoodFieldDegree
open Polynomial IntermediateField

private theorem root_degree {d : ℕ} (hd : 0 < d) {a : ℂ} {p : ℤ[X]}
    (hp : p.natDegree = d) (ha : p.eval₂ (Int.castRingHom ℂ) a = 0) :
    IsIntegral ℚ a ∧ Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) ≤ d := by
  let q := p.map (Int.castRingHom ℚ)
  have hdeg : q.natDegree = d := (natDegree_map_eq_of_injective Int.cast_injective p).trans hp
  have hn : q ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hdeg
    omega
  have hr : aeval a q = 0 := by
    rw [aeval_def, eval₂_map]
    simpa only [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from Subsingleton.elim _ _] using ha
  have hi : IsIntegral ℚ a := (show IsAlgebraic ℚ a from ⟨q, hn, hr⟩).isIntegral
  exact ⟨hi, (adjoin.finrank hi).trans_le ((natDegree_le_of_dvd (minpoly.dvd ℚ a hr) hn).trans_eq hdeg)⟩

/-- A root of a positive-degree integer polynomial spans a nonzero finite-dimensional field. -/
theorem simple_degree_pos {d : ℕ} (hd : 0 < d) {a : ℂ} {p : ℤ[X]} (hp : p.natDegree = d)
    (ha : p.eval₂ (Int.castRingHom ℂ) a = 0) :
    0 < Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) := by
  let _ := adjoin.finiteDimensional (root_degree hd hp ha).1
  exact Module.finrank_pos

/-- The field-degree ratio of any such pair is at least the reciprocal of d. -/
theorem lower_bound {d : ℕ} (hd : 0 < d) (a b : ℂ) (p q : ℤ[X])
    (hp : p.natDegree = d) (hq : q.natDegree = d)
    (ha : p.eval₂ (Int.castRingHom ℂ) a = 0)
    (hb : q.eval₂ (Int.castRingHom ℂ) b = 0) :
    Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) * Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) ≤
      d * Module.finrank ℚ (adjoin ℚ ({a,b} : Set ℂ)) := by
  obtain ⟨hia, hda⟩ := root_degree hd hp ha
  have hib := (root_degree hd hq hb).1
  let _ := finiteDimensional_adjoin_pair hia hib
  have hle : adjoin ℚ ({b} : Set ℂ) ≤ adjoin ℚ ({a,b} : Set ℂ) := by
    apply adjoin.mono
    exact Set.subset_insert _ _
  exact Nat.mul_le_mul hda (finrank_le_of_le_right hle)

end LittlewoodFieldDegree
