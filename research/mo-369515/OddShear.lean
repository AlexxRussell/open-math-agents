import Mathlib

namespace BooleanZeta

open Polynomial

private theorem periodic_polynomial_constant (p : ℝ[X]) (y : ℝ) (hy : y ≠ 0)
    (period : ∀ x : ℝ, p.eval (x + y) = p.eval x) : ∀ x : ℝ, p.eval x = p.eval 0 := by
  have hseq : ∀ n : ℕ, p.eval ((n : ℝ) * y) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, period, ih]
  have hInj : Function.Injective (fun n : ℕ => (n : ℝ) * y) := by
    intro n m h
    exact Nat.cast_injective (mul_right_cancel₀ hy h)
  have hp : p = C (p.eval 0) := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hInj).mono ?_
    rintro _ ⟨n,rfl⟩
    simpa only [Set.mem_ofPred_eq, eval_C] using hseq n
  intro x
  nth_rw 1 [hp]
  simp

private theorem periodic_on_polynomial_slice (f : ℝ → ℝ) (y : ℝ) (hy : y ≠ 0)
    (hpoly : ∃ p : ℝ[X], ∀ x, p.eval x = f x)
    (period : ∀ x, f (x + y) = f x) : ∀ x, f x = f 0 := by
  obtain ⟨p,hp⟩ := hpoly
  have h := periodic_polynomial_constant p y hy (fun x => by simpa only [hp] using period x)
  simpa only [hp] using h

private theorem polynomial_slice_eq_zero (f : ℝ → ℝ)
    (hpoly : ∃ p : ℝ[X], ∀ x, p.eval x = f x)
    (hzero : ∀ x, x ≠ 0 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨p,hp⟩ := hpoly
  have hInf : ({0}ᶜ : Set ℝ).Infinite := Set.Finite.infinite_compl (Set.finite_singleton 0)
  have hpzero : p = 0 := by
    apply eq_of_infinite_eval_eq
    exact hInf.mono fun x hx => by simp [hp, hzero x (by simpa using hx)]
  intro x
  simpa [hpzero] using (hp x).symm

/-- An odd polynomial with symmetric coordinates cannot have shear eigenvalue one. -/
theorem odd_symmetric_shear_one_absent (f : ℝ → ℝ → ℝ)
    (hpoly : ∀ y, ∃ p : ℝ[X], ∀ x, p.eval x = f x y)
    (hsym : ∀ x y, f x y = f y x) (hodd : ∀ x y, f (-x) (-y) = -f x y)
    (heig : ∀ x y, f (x + y) y + f x (x + y) = f x y) : ∀ x y, f x y = 0 := by
  have hony : ∀ x y, y ≠ 0 → f x (-y) = -f x y := by
    intro x y hy
    obtain ⟨p,hp⟩ := hpoly y
    obtain ⟨q,hq⟩ := hpoly (-y)
    have h := periodic_on_polynomial_slice (fun t => f t (-y) + f t y) y hy
      ⟨q+p, fun t => by simp [hp,hq]⟩ (fun t => by
        have h' := heig (t+y) (-y)
        rw [show t+y+-y = t by ring, hsym (t+y) t] at h'
        linear_combination (heig t y) - h') x
    have hbase : f 0 (-y) = -f 0 y := by simpa only [neg_zero] using hodd 0 y
    linarith
  have hline : ∀ y, y ≠ 0 → ∀ x, f x y = 0 := by
    intro y hy
    apply polynomial_slice_eq_zero (fun x => f x y) (hpoly y)
    intro x hx
    have hxodd : f (-x) y = -f x y := by
      rw [hsym (-x) y, hony y x hx, hsym y x]
    linarith [hony (-x) y hy, hodd x y]
  intro x y
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · subst x
      have h := hodd 0 0
      norm_num at h
      linarith
    · exact (hsym x 0).trans (hline x hx 0)
  · exact hline y hy x

/-- In the antisymmetric odd sector, an eigenfunction at one is determined by its axes. -/
theorem odd_antisymmetric_shear_one (f : ℝ → ℝ → ℝ)
    (hpoly : ∀ y, ∃ p : ℝ[X], ∀ x, p.eval x = f x y)
    (hanti : ∀ x y, f x y = -f y x) (hodd : ∀ x y, f (-x) (-y) = -f x y)
    (heig : ∀ x y, f (x + y) y + f x (x + y) = f x y) :
    ∀ x y, f x y = f 0 y - f 0 x := by
  have hony : ∀ x y, f x (-y) - f x y = -2 * f 0 y := by
    intro x y
    by_cases hy : y = 0
    · subst y
      have h := hodd 0 0
      norm_num at h
      simp only [neg_zero, sub_self]
      linarith
    · obtain ⟨p,hp⟩ := hpoly y
      obtain ⟨q,hq⟩ := hpoly (-y)
      have h := periodic_on_polynomial_slice (fun t => f t (-y) - f t y) y hy
        ⟨q-p, fun t => by simp [hp,hq]⟩ (fun t => by
          have h' := heig (t+y) (-y)
          rw [show t+y+-y = t by ring, hanti (t+y) t] at h'
          linear_combination -(heig t y) - h') x
      have hbase : f 0 (-y) = -f 0 y := by simpa only [neg_zero] using hodd 0 y
      linarith
  intro x y
  have hxpart : f (-x) y - f x y = 2 * f 0 x := by
    rw [hanti (-x) y, hanti x y]
    linarith [hony y x]
  have htotal : f (-x) y = -f x (-y) := by simpa only [neg_neg] using hodd x (-y)
  linarith [hony x y]

/-- An odd polynomial with either reversal sign cannot have shear eigenvalue minus one. -/
theorem odd_shear_neg_one_absent (f : ℝ → ℝ → ℝ) (ε : ℝ) (hε : ε * ε = 1)
    (hpoly : ∀ y, ∃ p : ℝ[X], ∀ x, p.eval x = f x y)
    (hswap : ∀ x y, f y x = ε * f x y) (hodd : ∀ x y, f (-x) (-y) = -f x y)
    (heig : ∀ x y, f (x + y) y + f x (x + y) = -f x y) : ∀ x y, f x y = 0 := by
  have hony : ∀ x y, y ≠ 0 → f x (-y) = ε * f x y := by
    intro x y hy
    let g : ℝ → ℝ := fun t => f t (-y) - ε * f t y
    have hanti : ∀ t, g (t+y) = -g t := by
      intro t
      have h' := heig (t+y) (-y)
      rw [show t+y+-y = t by ring, hswap t (t+y)] at h'
      dsimp [g]
      linear_combination h' - ε * (heig t y)
    have hperiod : ∀ t, g (t + (y+y)) = g t := by
      intro t
      rw [← add_assoc, hanti, hanti, neg_neg]
    obtain ⟨p,hp⟩ := hpoly y
    obtain ⟨q,hq⟩ := hpoly (-y)
    have hconst := periodic_on_polynomial_slice g (y+y) (by intro hz; exact hy (by linarith))
      ⟨q-C ε*p, fun t => by simp [g,hp,hq]⟩ hperiod
    have hz : g 0 = 0 := by linarith [hanti 0, hconst (0+y)]
    have hx : g x = 0 := (hconst x).trans hz
    exact sub_eq_zero.mp hx
  have hline : ∀ y, y ≠ 0 → ∀ x, f x y = 0 := by
    intro y hy
    apply polynomial_slice_eq_zero (fun x => f x y) (hpoly y)
    intro x hx
    have hxparity : f (-x) y = ε * f x y := by
      rw [hswap y (-x), hony y x hx, ← mul_assoc, hε, one_mul, hswap x y]
    have hboth := hony (-x) y hy
    rw [hxparity, ← mul_assoc, hε, one_mul] at hboth
    linarith [hodd x y]
  intro x y
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · subst x
      have h := hodd 0 0
      norm_num at h
      linarith
    · rw [hswap 0 x, hline x hx 0, mul_zero]
  · exact hline y hy x

#print axioms odd_symmetric_shear_one_absent
#print axioms odd_antisymmetric_shear_one
#print axioms odd_shear_neg_one_absent

end BooleanZeta
