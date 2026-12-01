import Mathlib

/-!
# Sun's endpoint conjecture for cyclic permutations with distinct distances

Source: https://oeis.org/A228728

For a strictly increasing list of real numbers, suppose some cyclic permutation has
pairwise distinct absolute differences between consecutive entries. The conjecture says
there is such a permutation whose first entry is the minimum and whose last entry is
the maximum. Addition in `Fin (n + 1)` includes the edge from the last entry to the first.
-/

namespace OMA.S_oeis_a228728

def DistinctCycle {n : ℕ} (a : Fin (n + 1) → ℝ) (p : Equiv.Perm (Fin (n + 1))) : Prop :=
  Function.Injective (fun i : Fin (n + 1) => |a (p (i + 1)) - a (p i)|)

def EndpointConjecture : Prop := ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), StrictMono a →
    (∃ p, DistinctCycle a p) →
      ∃ p, p 0 = 0 ∧ p (Fin.last n) = Fin.last n ∧ DistinctCycle a p

end OMA.S_oeis_a228728


namespace OMA.A228728

open OMA.S_oeis_a228728

private def points : Fin 7 → ℕ := ![0, 1, 2, 3, 4, 5, 8]

private def pointReals (i : Fin 7) : ℝ := points i

private def distance (i j : Fin 7) : ℕ :=
  max (points i) (points j) - min (points i) (points j)

private theorem cast_distance (i j : Fin 7) :
    (distance i j : ℝ) = |pointReals j - pointReals i| := by
  unfold distance pointReals
  rcases le_total (points i) (points j) with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem sameCycle (p : Equiv.Perm (Fin 7)) :
    DistinctCycle pointReals p ↔ Function.Injective (fun i : Fin 7 => distance (p i) (p (i + 1))) := by
  unfold DistinctCycle Function.Injective
  simp only [← cast_distance, Nat.cast_inj]

private def cycleValues : Fin 7 → Fin 7 := ![0, 3, 4, 2, 6, 1, 5]

private noncomputable def cycle : Equiv.Perm (Fin 7) := Equiv.ofBijective cycleValues (by decide)

private theorem points_strict : StrictMono pointReals := by
  have h : StrictMono points := by decide
  exact fun _ _ hij => Nat.cast_lt.mpr (h hij)

private theorem cycle_distinct : DistinctCycle pointReals cycle := by
  apply (sameCycle cycle).mpr
  decide

private local instance : Fintype (Equiv.Perm (Fin 7)) := fintypePerm

set_option maxRecDepth 20000 in
private theorem impossible : ∀ q : Equiv.Perm (Fin 7), q 0 = 0 → q 6 = 6 →
    ¬ Function.Injective (fun i : Fin 7 => distance (q i) (q (i + 1))) := by
  decide +kernel

theorem disproof : ¬ OMA.S_oeis_a228728.EndpointConjecture := by
  intro h
  obtain ⟨p, hfirst, hlast, hcycle⟩ := h 6 pointReals points_strict ⟨cycle, cycle_distinct⟩
  exact impossible p hfirst hlast ((sameCycle p).mp hcycle)

end OMA.A228728

theorem OMA.disproof : ¬ OMA.S_oeis_a228728.EndpointConjecture := OMA.A228728.disproof

#print axioms OMA.disproof
