import Mathlib

/-!
# A binomial divisor from an equivariant family of subsets

If a finite set indexes k-subsets equivariantly and the group is transitive
on all k-subsets, every k-subset occurs with the same multiplicity.
-/

namespace LittlewoodFieldDegree

open Finset
open scoped Pointwise

theorem choose_dvd_index_card {G X Y : Type*} [Group G] [Fintype X] [Fintype Y]
    [Nonempty Y] [DecidableEq X] [MulAction G X] [MulAction G Y]
    {k : ℕ} (neighbors : Y → Finset X) (hcard : ∀ y, (neighbors y).card = k)
    (hequiv : ∀ (g : G) (y : Y), neighbors (g • y) = g • neighbors y)
    (htrans : ∀ S T : Finset X, S.card = k → T.card = k → ∃ g : G, g • S = T) :
    (Fintype.card X).choose k ∣ Fintype.card Y := by
  classical
  let S₀ := neighbors (Classical.choice (inferInstance : Nonempty Y))
  let P := (univ : Finset X).powersetCard k
  let fiber (S : Finset X) := (univ : Finset Y).filter (fun y => neighbors y = S)
  have hequal (S : Finset X) (hS : S ∈ P) : (fiber S).card = (fiber S₀).card := by
    obtain ⟨g, hg⟩ := htrans S S₀ (mem_powersetCard.mp hS).2 (hcard _)
    refine Finset.card_bij' (fun y _ => g • y) (fun z _ => g⁻¹ • z) ?_ ?_ ?_ ?_
    · intro y hy
      have hyS : neighbors y = S := (mem_filter.mp hy).2
      unfold fiber
      exact mem_filter.mpr ⟨mem_univ _, (hequiv g y).trans ((congrArg (g • ·) hyS).trans hg)⟩
    · intro z hz
      have hzS : neighbors z = S₀ := (mem_filter.mp hz).2
      unfold fiber
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [hequiv, hzS, ← hg, inv_smul_smul]
    · intro y _
      exact inv_smul_smul g y
    · intro z _
      exact smul_inv_smul g z
  have hmaps : (Set.univ : Set Y).MapsTo neighbors P := by
    intro y _
    exact mem_powersetCard.mpr ⟨subset_univ _, hcard y⟩
  refine ⟨(fiber S₀).card, ?_⟩
  calc
    Fintype.card Y = ∑ S ∈ P, (fiber S).card := by
      simpa only [card_univ, fiber] using Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset Y)) (t := P) (f := neighbors) (by simpa using hmaps)
    _ = ∑ _S ∈ P, (fiber S₀).card := sum_congr rfl hequal
    _ = (Fintype.card X).choose k * (fiber S₀).card := by
      simp [P, card_powersetCard]

end LittlewoodFieldDegree
