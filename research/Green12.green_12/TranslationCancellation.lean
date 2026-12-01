import Mathlib

/-!
# Centered edge products with a sign-reversing translation

A single vertex translation annihilates the signed configuration sum at every
vertex of odd incidence. In a cubic bipartite graph this leaves only disjoint
even cycles and isolated vertices in the centered expansion.
-/

namespace TranslationCancellation

noncomputable section

open scoped BigOperators

variable {V : Type*} {G : Type*} [Fintype V] [DecidableEq V]
  [AddCommGroup G] [Fintype G]

private def shift (v : V) (t : G) : (V → G) ≃ (V → G) where
  toFun x := Function.update x v (x v + t)
  invFun x := Function.update x v (x v - t)
  left_inv x := by
    funext w
    by_cases hw : w = v
    · subst w
      simp
    · simp [Function.update_of_ne hw]
  right_inv x := by
    funext w
    by_cases hw : w = v
    · subst w
      simp
    · simp [Function.update_of_ne hw]

/-- Every signed edge product with an odd-incidence vertex sums to zero. -/
theorem sum_edge_products_eq_zero_of_odd_incidence
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (v : V) (t : G) (h : G → ℝ) (hflip : ∀ x, h (x+t) = -h x)
    (hodd : Odd (E.filter fun e => e.1 = v ∨ e.2 = v).card) :
    (∑ x : V → G, ∏ e ∈ E, h (x e.1 - x e.2)) = 0 := by
  classical
  let incident (e : V × V) : Prop := e.1 = v ∨ e.2 = v
  let f (x : V → G) := ∏ e ∈ E, h (x e.1 - x e.2)
  have hflip_sub (a : G) : h (a-t) = -h a := by
    have hf := hflip (a-t)
    rw [sub_add_cancel] at hf
    linarith
  have hs (x : V → G) (e : V × V) (he : e ∈ E) :
      h ((shift v t x) e.1 - (shift v t x) e.2) =
        (if incident e then (-1 : ℝ) else 1) * h (x e.1 - x e.2) := by
    change h (Function.update x v (x v+t) e.1 - Function.update x v (x v+t) e.2) = _
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
    · exact False.elim (hloop e he (h1.trans h2.symm))
    · simp only [Function.update_of_ne h2, h1, Function.update_self, incident, true_or, if_true,
        neg_one_mul]
      rw [show x v + t - x e.2 = (x v - x e.2) + t by abel, hflip]
    · simp only [Function.update_of_ne h1, h2, Function.update_self, incident, or_true, if_true,
        neg_one_mul]
      rw [show x e.1 - (x v + t) = (x e.1 - x v) - t by abel, hflip_sub]
    · simp [incident, h1, h2]
  have hproduct (x : V → G) : f (shift v t x) = -f x := by
    change (∏ e ∈ E, h ((shift v t x) e.1 - (shift v t x) e.2)) = _
    rw [Finset.prod_congr rfl (fun e he => hs x e he), Finset.prod_mul_distrib]
    rw [← Finset.prod_filter, Finset.prod_const]
    change (-1 : ℝ) ^ (E.filter fun e => e.1 = v ∨ e.2 = v).card * f x = -f x
    simp [hodd.neg_one_pow]
  have heq := Equiv.sum_comp (shift v t) f
  simp only [hproduct, Finset.sum_neg_distrib] at heq
  change (∑ x : V → G, f x) = 0
  linarith

end

end TranslationCancellation

#print axioms TranslationCancellation.sum_edge_products_eq_zero_of_odd_incidence
