import OMAStatements.S_mo_507483
import Mathlib

/-!
Jatpil’s reciprocal-exponent sum becomes an ordinary polynomial after writing
x = t^(n!). Its two endpoint values are 1 and (-1)^n; the second identity
follows from the nth forward difference of a binomial coefficient. The
remaining upper and lower estimates are required only at interior stationary
points. For n>0 the derivative has at most n nonzero monomials, hence at
most n-1 positive roots (successively remove the smallest power and apply
Rolle’s theorem). The formal implication below needs only the extremum test.

The definitions of the original coefficients and sum are due to zarnab222-dev.
-/

namespace JatpilCritical

open OMA.S_mo_507483
open scoped BigOperators

theorem at_root {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * (x ^ (1 / (n.factorial : ℝ))) ^ (n.factorial / j) = f n x := by
  unfold f
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj0,hjn⟩ := Finset.mem_Icc.mp hj
  have hd := Nat.dvd_factorial hj0 hjn
  have he : ((n.factorial / j : ℕ) : ℝ) * (j : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hn' : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  congr 1
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  field_simp
  nlinarith

private theorem full_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), k n j = -1 := by
  have diff := congrFun (fwdDiff_iter_choose 0 n) n
  rw [fwdDiff_iter_eq_sum_shift] at diff
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, nsmul_eq_mul,
    mul_one, zsmul_eq_mul, Int.cast_id, Nat.cast_id] at diff
  calc
    ∑ j ∈ Finset.range (n+1), k n j =
        ∑ j ∈ Finset.range (n+1), -(((-1:ℤ)^(n-j) * (n.choose j : ℤ)) * ((n+j).choose n : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : j ≤ n := by simpa using Finset.mem_range.mp hj
      have ex : n+j+1 = (n-j)+2*j+1 := by omega
      have sym : (n+j).choose j = (n+j).choose n := by
        simpa using (Nat.choose_symm (show j ≤ n+j by omega)).symm
      simp [k, ex, pow_add, pow_mul, sym]
    _ = -1 := by rw [Finset.sum_neg_distrib, diff]

theorem endpoint_one (n : ℕ) : f n 1 = (-1:ℝ)^n := by
  have range_eq : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext j; simp
  have sumk : ∑ j ∈ Finset.Icc 1 n, k n j = -1 - k n 0 := by
    rw [range_eq, Finset.sum_Ico_eq_sub _ (by omega), full_sum]
    simp
  simp only [f, Real.one_rpow, mul_one, ← Int.cast_sum, sumk]
  simp [k, pow_succ]

theorem endpoint_zero (n : ℕ) : f n 0 = 1 := by
  unfold f
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  have h : (0:ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [Real.zero_rpow (by positivity : (1:ℝ)/(j:ℝ) ≠ 0), mul_zero]

private theorem interval_extrema (P : ℝ → ℝ) (cont : Continuous P)
    (zero : |P 0| ≤ 1) (one : |P 1| ≤ 1)
    (upper : ∀ t : ℝ, 0<t → t<1 → deriv P t = 0 → P t ≤ 1)
    (lower : ∀ t : ℝ, 0<t → t<1 → deriv P t = 0 → -1 ≤ P t)
    {t : ℝ} (hmem : t ∈ Set.Icc (0:ℝ) 1) : |P t| ≤ 1 := by
  have inside (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) (he : IsExtrOn P (Set.Icc 0 1) y) :
      |P y| ≤ 1 := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · exact h ▸ zero
    rcases eq_or_lt_of_le hy.2 with e | e
    · exact e.symm ▸ one
    have dc := (he.isLocalExtr (Icc_mem_nhds h e)).deriv_eq_zero
    exact abs_le.mpr ⟨lower _ h e dc, upper _ h e dc⟩
  have ne : (Set.Icc (0:ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨u,hu,umax⟩ := isCompact_Icc.exists_isMaxOn ne cont.continuousOn
  obtain ⟨v,hv,vmin⟩ := isCompact_Icc.exists_isMinOn ne cont.continuousOn
  exact abs_le.mpr ⟨(abs_le.mp (inside v hv (.inl vmin))).1.trans (vmin hmem),
    (umax hmem).trans (abs_le.mp (inside u hu (.inr umax))).2⟩


end JatpilCritical

namespace OMA.R_mo_507483_R1

open OMA.S_mo_507483

/-- Upper values at interior stationary points of the polynomial with integer coefficients. -/
def H1 : Prop := ∀ n : ℕ, 0<n →
  let P : ℝ → ℝ := fun t => 1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * t ^ (n.factorial / j)
  ∀ t : ℝ, 0<t → t<1 → deriv P t = 0 → P t ≤ 1

/-- Lower values at interior stationary points of the same polynomial. -/
def H2 : Prop := ∀ n : ℕ, 0<n →
  let P : ℝ → ℝ := fun t => 1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * t ^ (n.factorial / j)
  ∀ t : ℝ, 0<t → t<1 → deriv P t = 0 → -1 ≤ P t

theorem main : H1 → H2 → type_of% @OMA.S_mo_507483.main := by
  intro upper lower n x hx hx1
  by_cases hn : n = 0
  · subst n
    simp [f]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let P : ℝ → ℝ := fun t => 1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * t ^ (n.factorial / j)
  have clean (y : ℝ) (hy : 0 ≤ y) :
      P (y ^ (1 / (n.factorial : ℝ))) = f n y := JatpilCritical.at_root hy n
  have positive : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have atZero := clean 0 (by norm_num)
  rw [Real.zero_rpow (by positivity : 1/(n.factorial:ℝ) ≠ 0), JatpilCritical.endpoint_zero] at atZero
  have atOne := clean 1 (by norm_num)
  rw [Real.one_rpow, JatpilCritical.endpoint_one] at atOne
  have z : |P 0| ≤ 1 := by rw [atZero]; norm_num
  have o : |P 1| ≤ 1 := by rw [atOne, abs_pow]; norm_num
  rw [← clean x hx]
  apply JatpilCritical.interval_extrema P (by dsimp [P]; fun_prop) z o (upper n hnpos) (lower n hnpos)
  exact ⟨Real.rpow_nonneg hx _, Real.rpow_le_one hx hx1 (by positivity)⟩

end OMA.R_mo_507483_R1
