import OMAStatements.S_mo_369515
import VerifiedBooleanTrial

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

/-- The real form of the actual rational matrix in the problem. -/
theorem official_matrix_eq (n : ℕ) :
    (OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) = setBoolean n := by
  ext i j
  simp only [OMA.S_mo_369515.M, OMA.S_mo_369515.C, setBoolean, setZeta, Matrix.map_apply,
    Matrix.add_apply, Matrix.transpose_apply, map_add]
  split_ifs <;> norm_num

theorem official_abs_eigenvalue_le (n : ℕ) {x : Finset (Fin n) → ℝ} {eigenvalue : ℝ}
    (hx : x ≠ 0)
    (heig : (OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ x = eigenvalue • x) :
    |eigenvalue| ≤ 2 * golden ^ n := by
  rw [official_matrix_eq] at heig
  exact abs_set_eigenvalue_le n hx heig

theorem exists_official_antisymmetric_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ ((OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ w)) / (w ⬝ᵥ w) <
        -2 * golden ^ (n - 2) := by
  rw [official_matrix_eq]
  exact exists_set_antisymmetric_rayleigh_lt hn

theorem exists_official_symmetric_rayleigh_gt (n : ℕ) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = w s) ∧
      golden ^ n < (w ⬝ᵥ ((OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ w)) / (w ⬝ᵥ w) := by
  rw [official_matrix_eq]
  exact exists_set_symmetric_rayleigh_gt n

#print axioms official_abs_eigenvalue_le
#print axioms exists_official_antisymmetric_rayleigh_lt
#print axioms exists_official_symmetric_rayleigh_gt

end BooleanZeta.Antisym
