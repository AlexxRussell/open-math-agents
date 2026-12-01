import Mathlib

/-!
# Small compositum ratios force the two root fields to coincide

If the individual algebraic degrees are at most d, a field-degree ratio strictly
below 2/d requires both simple fields to equal their compositum. The threshold
and conclusion are expressed in natural numbers, with the denominators cleared.
-/

namespace LittlewoodFieldDegree

open IntermediateField Module

private theorem eq_of_degree_lt_twice {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K M : IntermediateField F E} [FiniteDimensional F M] (hle : K ≤ M)
    (hlt : finrank F M < 2 * finrank F K) : K = M := by
  obtain ⟨k, hk⟩ := finrank_dvd_of_le_right hle
  have hpos : 0 < finrank F M := finrank_pos
  rcases k with _ | k
  · simp [hk] at hpos
  rcases k with _ | k
  · apply eq_of_le_of_finrank_eq hle
    simpa using hk.symm
  · have hge : 2 * finrank F K ≤ finrank F M := by
      rw [hk, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- A ratio below 2/d is possible exactly in a common field of degree above d/2. -/
theorem degree_gap {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K L M : IntermediateField F E} [FiniteDimensional F M] {d : ℕ}
    (hKM : K ≤ M) (hLM : L ≤ M) (hr : finrank F K ≤ d) (hs : finrank F L ≤ d) :
    finrank F M * d < 2 * finrank F K * finrank F L ↔
      K = M ∧ L = M ∧ d < 2 * finrank F M := by
  constructor
  · intro h
    have ha : finrank F M * finrank F L < (2 * finrank F K) * finrank F L :=
      (Nat.mul_le_mul_left _ hs).trans_lt h
    have hb : finrank F M * finrank F K < (2 * finrank F L) * finrank F K := by
      rw [mul_right_comm 2]
      exact (Nat.mul_le_mul_left _ hr).trans_lt h
    have e₁ := eq_of_degree_lt_twice hKM (Nat.lt_of_mul_lt_mul_right ha)
    have e₂ := eq_of_degree_lt_twice hLM (Nat.lt_of_mul_lt_mul_right hb)
    refine ⟨e₁, e₂, ?_⟩
    rw [e₁, e₂, mul_comm (finrank F M) d] at h
    exact Nat.lt_of_mul_lt_mul_right h
  · rintro ⟨hK, hL, h⟩
    rw [hK, hL]
    rw [mul_comm (finrank F M) d]
    exact Nat.mul_lt_mul_of_pos_right h finrank_pos

end LittlewoodFieldDegree
