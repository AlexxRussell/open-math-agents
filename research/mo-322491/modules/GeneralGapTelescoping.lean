import Mathlib

open Finset Filter Set
open scoped BigOperators

namespace GeneralGapTelescoping

/-- A power-saving upper bound for the gaps gives a summable squared relative gap sequence. -/
theorem summable_relative_gaps_sq {p : ℕ → ℝ} (hp : ∀ n, 1 ≤ p n) (hmono : Monotone p)
    {θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hgap : ∀ n, p (n + 1) - p n ≤ C * (p n) ^ θ) :
    Summable (fun n : ℕ => ((p (n + 1) - p n) / p n) ^ 2) := by
  let K := C / ((1 - θ) * (C + 1) ^ (θ - 2))
  let f : ℝ → ℝ := fun x => x ^ (θ - 1)
  have hK : 0 ≤ K := by
    exact div_nonneg hC (mul_nonneg (sub_nonneg.mpr hθ.le) (Real.rpow_nonneg (by linarith) _))
  have hterm (n : ℕ) : ((p (n + 1) - p n) / p n) ^ 2 ≤ K * (f (p n) - f (p (n + 1))) := by
    set x := p n with hx
    set y := p (n + 1) with hy
    have hx1 : 1 ≤ x := hp n
    have hx0 : 0 < x := by linarith
    have hxy : x ≤ y := hmono (Nat.le_succ n)
    rcases hxy.eq_or_lt with heq | hxy'
    · simp [heq]
    have hd : 0 < y - x := sub_pos.mpr hxy'
    have hgap' : y - x ≤ C * x ^ θ := hgap n
    have hy' : y ≤ (C + 1) * x := by
      have hxp : x ^ θ ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ.le
      nlinarith [mul_le_mul_of_nonneg_left hxp hC]
    have hderiv (t : ℝ) (ht : 0 < t) :
        HasDerivAt f ((θ - 1) * t ^ (θ - 2)) t := by
      have he : θ - 1 - 1 = θ - 2 := by ring
      simpa only [f, he] using Real.hasDerivAt_rpow_const
        (x := t) (p := θ - 1) (Or.inl ht.ne')
    have hcont : ContinuousOn f (Icc x y) :=
      fun t ht => (hderiv t (hx0.trans_le ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Ioo x y) :=
      fun t ht => (hderiv t (hx0.trans ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope f hxy' hcont hdiff
    rw [(hderiv c (hx0.trans hc.1)).deriv] at hcder
    have heq : f x - f y = (1 - θ) * (y - x) * c ^ (θ - 2) := by
      have he := (eq_div_iff hd.ne').1 hcder
      linarith [show (θ - 1) * c ^ (θ - 2) * (y - x) =
        -((1 - θ) * (y - x) * c ^ (θ - 2)) by ring]
    have hpow : (C + 1) ^ (θ - 2) * x ^ (θ - 2) ≤ c ^ (θ - 2) := by
      rw [← Real.mul_rpow (by linarith : 0 ≤ C + 1) hx0.le]
      exact Real.rpow_le_rpow_of_nonpos (hx0.trans hc.1)
        (hc.2.le.trans hy') (by linarith)
    have hpos : 0 < (1 - θ) * (C + 1) ^ (θ - 2) :=
      mul_pos (sub_pos.mpr hθ) (Real.rpow_pos_of_pos (by linarith) _)
    have hg2 : (y - x) ^ 2 ≤ C * x ^ θ * (y - x) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hgap' hd.le
    calc
      _ = (y - x) ^ 2 / x ^ 2 := by rw [div_pow]
      _ ≤ (C * x ^ θ * (y - x)) / x ^ 2 := div_le_div_of_nonneg_right hg2 (sq_nonneg x)
      _ = C * (y - x) * x ^ (θ - 2) := by
        rw [Real.rpow_sub hx0, show x ^ (2 : ℝ) = x ^ (2 : ℕ) by norm_cast]
        ring
      _ ≤ K * (f x - f y) := by
        rw [heq]
        dsimp [K]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hpos).2
        have hmult := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ C * (1 - θ) * (y - x) from by positivity)
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hmult
  refine summable_of_sum_range_le (c := K * f (p 0)) (fun _ => sq_nonneg _) (fun m => ?_)
  calc
    _ ≤ ∑ n ∈ range m, K * (f (p n) - f (p (n + 1))) := sum_le_sum (fun n _ => hterm n)
    _ = K * (f (p 0) - f (p m)) := by
      rw [← mul_sum]
      congr 1
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (zero_le_one.trans (hp m)) _)) hK

end GeneralGapTelescoping

#print axioms GeneralGapTelescoping.summable_relative_gaps_sq
