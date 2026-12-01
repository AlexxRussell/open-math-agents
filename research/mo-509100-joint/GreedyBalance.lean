import Mathlib

/-!
# Choosing a finite centered increment with bounded increase in squared discrepancy
-/

namespace BoundedRatios.Greedy
open Finset

def energy {I : Type*} [Fintype I] (s : I → ℝ) : ℝ := ∑ i, (s i)^2

theorem choose_step {I C : Type*} [Fintype I] [Fintype C] [Nonempty C]
    (s : I → ℝ) (d : C → I → ℝ)
    (centered : ∀ i, ∑ c, d c i = 0) (bounded : ∀ c i, |d c i| ≤ 2) :
    ∃ c, energy (fun i => s i + d c i) ≤ energy s + 4 * Fintype.card I := by
  classical
  let dot (c : C) := ∑ i, s i * d c i
  have total : ∑ c, dot c = 0 := by
    unfold dot
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, centered, mul_zero]
    simp
  have exists_good : ∃ c, dot c ≤ 0 := by
    by_contra! h
    have hpos : 0 < ∑ c, dot c := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    linarith
  obtain ⟨c, hc⟩ := exists_good
  have hd : ∑ i, (d c i)^2 ≤ 4 * Fintype.card I := calc
    ∑ i, (d c i)^2 ≤ ∑ _i : I, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hr := abs_le.mp (bounded c i)
      nlinarith [mul_nonneg (show 0 ≤ 2 - d c i by linarith [hr.2])
        (show 0 ≤ 2 + d c i by linarith [hr.1])]
    _ = _ := by simp [mul_comm]
  refine ⟨c, ?_⟩
  have expand : energy (fun i => s i + d c i) =
      energy s + 2 * dot c + ∑ i, (d c i)^2 := by
    unfold energy dot
    simp_rw [add_sq, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

end BoundedRatios.Greedy
#print axioms BoundedRatios.Greedy.choose_step
