import Mathlib

namespace OMA.PositiveEquidGrid

noncomputable def gridPoint (m j : ℕ) : ℝ := ((j : ℝ) + 1) / ((m : ℝ) + 1)

theorem grid_pos_lt_one {m j : ℕ} (hj : j < m) :
    0 < gridPoint m j ∧ gridPoint m j < 1 := by
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hcast : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
  unfold gridPoint
  exact ⟨by positivity, (div_lt_iff₀ hden).2 (by linarith)⟩

theorem left_count_close {m : ℕ} {b : ℝ} (_hm : 0 < m) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(((Finset.range m).filter fun j => gridPoint m j < b).card : ℝ) - (m : ℝ) * b| ≤ 1 := by
  let s := (Finset.range m).filter fun j => gridPoint m j < b
  let n := s.card
  let t : ℝ := ((m : ℝ) + 1) * b
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have ht0 : 0 ≤ t := mul_nonneg hden.le hb0
  have ht1 : t ≤ (m : ℝ) + 1 := by
    simpa [t] using mul_le_mul_of_nonneg_left hb1 hden.le
  have hscaled (j : ℕ) : gridPoint m j < b ↔ (j : ℝ) + 1 < t := by
    rw [gridPoint, div_lt_iff₀ hden, mul_comm b]
  have hnm : n ≤ m := by
    have hsubset : s ⊆ Finset.range m := fun _ hj => (Finset.mem_filter.mp hj).1
    simpa [n] using Finset.card_le_card hsubset
  have hlow : (n : ℝ) ≤ t := by
    by_contra! ht
    have hn0 : 0 < n := by
      by_contra! hn
      have hz : n = 0 := by omega
      simp [hz] at ht
      linarith
    have hsubset : s ⊆ Finset.range (n - 1) := by
      intro j hj
      have hjt := (hscaled j).mp (Finset.mem_filter.mp hj).2
      have hjn : j + 1 < n := by
        exact_mod_cast (lt_trans hjt ht)
      exact Finset.mem_range.mpr (by omega)
    have hc : n ≤ n - 1 := by simpa [n] using Finset.card_le_card hsubset
    omega
  have hhigh : t ≤ (n : ℝ) + 1 := by
    by_contra! ht
    have hnm' : n < m := by
      by_contra! hn
      have heq : n = m := by omega
      simp [heq] at ht
      linarith
    have hsubset : Finset.range (n + 1) ⊆ s := by
      intro j hj
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      have hjm : j < m := by omega
      have hjcast : (j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show j ≤ n by omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hjm, (hscaled j).2 (by linarith)⟩
    have hc : n + 1 ≤ n := by simpa [n] using Finset.card_le_card hsubset
    omega
  change |(n : ℝ) - (m : ℝ) * b| ≤ 1
  rw [abs_le]
  dsimp [t] at hlow hhigh
  constructor <;> linarith

private theorem grid_reflect {m j : ℕ} (hj : j < m) :
    gridPoint m (m - 1 - j) = 1 - gridPoint m j := by
  have hsumNat : (m - 1 - j) + 1 + (j + 1) = m + 1 := by omega
  have hsum : ((m - 1 - j : ℕ) : ℝ) + 1 + ((j : ℝ) + 1) = (m : ℝ) + 1 := by
    exact_mod_cast hsumNat
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold gridPoint
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div, hsum, div_self hden]

theorem right_count_close {m : ℕ} {b : ℝ} (hm : 0 < m) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(((Finset.range m).filter fun j => 1 - b < gridPoint m j).card : ℝ) - (m : ℝ) * b| ≤ 1 := by
  have hcard :
      ((Finset.range m).filter fun j => 1 - b < gridPoint m j).card =
        ((Finset.range m).filter fun j => gridPoint m j < b).card := by
    refine Finset.card_nbij' (fun j => m - 1 - j) (fun j => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, hjb⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hjr
      have hr : m - 1 - j < m := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr, by rw [grid_reflect hjm]; linarith⟩
    · intro j hj
      obtain ⟨hjr, hjb⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hjr
      have hr : m - 1 - j < m := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr, by rw [grid_reflect hjm]; linarith⟩
    · intro j hj
      have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp
      omega
    · intro j hj
      have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp
      omega
  rw [hcard]
  exact left_count_close hm hb0 hb1

end OMA.PositiveEquidGrid
