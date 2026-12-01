import Mathlib

/-!
# Counterexample to Sun's Conjecture 3.10(ii)

Source: https://arxiv.org/pdf/1309.1679#page=13

The conjecture asks for a cyclic ordering with distinct signed adjacent differences and distinct
adjacent products. The sole excluded case is a four-element set of the form `{s, -s, t, -t}`.
-/

namespace SunSignedProducts

def Good {n : ℕ} (a : Fin (n + 1) → ℝ) (p : Equiv.Perm (Fin (n + 1))) : Prop :=
  Function.Injective (fun i : Fin (n + 1) => a (p i) - a (p (i + 1))) ∧
    Function.Injective (fun i : Fin (n + 1) => a (p i) * a (p (i + 1)))

def Conjecture : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), 3 < n + 1 → StrictMono a → (∀ i, a i ≠ 0) →
    ¬ (n + 1 = 4 ∧ ∃ s t : ℝ, Set.range a = {s, -s, t, -t}) →
      ∃ p, Good a p

private def points : Fin 4 → ℤ := ![2, 3, 4, 6]

private def pointReals (i : Fin 4) : ℝ := points i

private theorem increasing : StrictMono pointReals := by
  have h : StrictMono points := by decide
  exact fun _ _ hij => Int.cast_lt.mpr (h hij)

private theorem nonzero (i : Fin 4) : pointReals i ≠ 0 := by
  have h : ∀ i : Fin 4, points i ≠ 0 := by decide
  change (points i : ℝ) ≠ 0
  exact_mod_cast h i

private theorem not_excluded : ¬ (3 + 1 = 4 ∧ ∃ s t : ℝ, Set.range pointReals = {s, -s, t, -t}) := by
  rintro ⟨_, s, t, he⟩
  have hm : pointReals 0 ∈ Set.range pointReals := ⟨0, rfl⟩
  rw [he] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hn : -pointReals 0 ∈ Set.range pointReals := by
    rw [he]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hm with h | h | h | h
    · exact Or.inr (Or.inl (congrArg Neg.neg h))
    · exact Or.inl (by simpa using congrArg Neg.neg h)
    · exact Or.inr (Or.inr (Or.inr (congrArg Neg.neg h)))
    · exact Or.inr (Or.inr (Or.inl (by simpa using congrArg Neg.neg h)))
  obtain ⟨j, hj⟩ := hn
  fin_cases j <;> norm_num [pointReals, points] at hj

private local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private theorem no_integer_cycle : ∀ p : Equiv.Perm (Fin 4),
    ¬ (Function.Injective (fun i : Fin 4 => points (p i) - points (p (i + 1))) ∧
      Function.Injective (fun i : Fin 4 => points (p i) * points (p (i + 1)))) := by
  decide

theorem disproof : ¬ Conjecture := by
  intro h
  obtain ⟨p, hp⟩ := h 3 pointReals (by decide) increasing nonzero not_excluded
  apply no_integer_cycle p
  simpa only [Good, Function.Injective, pointReals, ← Int.cast_sub, ← Int.cast_mul,
    Int.cast_inj] using hp

#print axioms disproof

end SunSignedProducts
