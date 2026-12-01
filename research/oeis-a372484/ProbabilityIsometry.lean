import OMAReductions.R_oeis_a372484_R1

/- The exact geometric series and weighted binomial identity are due to @minimumnz
in the registered A372484 reduction. The finite expansion is also given in
that contributor’s public desk note #505334. -/
namespace DyadicLaw
open OMA.S_oeis_a372484 OMA.R_oeis_a372484_R1

def term (n k : ℕ) : ℚ :=
  (n.choose (k+1):ℚ) * (k+1) * (-1)^k * 2^k / (2^(k+1)-1)

theorem expansion (n : ℕ) : p n = ∑ k ∈ Finset.range n, term n k := by
  let a := fun k : ℕ => (n.choose (k+1):ℝ) * ((k:ℝ)+1) * (-1)^k / 2
  let r := fun k : ℕ => (1/2:ℝ)^(k+1)
  have hr (k : ℕ) : 0 ≤ r k ∧ r k < 1 := by
    exact ⟨by dsimp [r]; positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  have geom (k : ℕ) : Summable (fun j : ℕ => a k * (r k)^j) :=
    (summable_geometric_of_lt_one (hr k).1 (hr k).2).mul_left _
  have e (j : ℕ) : (n:ℝ)/2*(1/2:ℝ)^j*(1-(1/2:ℝ)^j)^(n-1)
      = ∑ k ∈ Finset.range n, a k * r k^j := by
    let y := (1/2:ℝ)^j
    have w := weighted_binomial n (-y)
    rw [Finset.sum_range_succ'] at w
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] at w
    change (n:ℝ)/2*y*(1-y)^(n-1) = _
    have lhs : (n:ℝ)/2*y*(1-y)^(n-1) = (y/2)*((n:ℝ)*(-y+1)^(n-1)) := by
      rw [show -y+1=1-y by ring]; ring
    rw [lhs, ←w, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have powers : r k ^ j = y^(k+1) := by
      dsimp [r,y]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [powers, pow_succ, show -y=(-1)*y by ring, mul_pow]
    dsimp [a]; ring
  have val (k : ℕ) : ∑' j : ℕ, a k * r k^j = (term n k:ℝ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (hr k).1 (hr k).2]
    dsimp [a, r, term]
    push_cast
    have h : (2:ℝ)^(k+1)-1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
    rw [div_pow, one_pow]
    field_simp [h]
    ring
  have fin : (p n:ℝ) = ∑ k ∈ Finset.range n, (term n k:ℝ) := calc
    _ = _ := success_law n
    _ = ∑' j : ℕ, ∑ k ∈ Finset.range n, a k * r k^j := tsum_congr e
    _ = ∑ k ∈ Finset.range n, ∑' j : ℕ, a k * r k^j :=
      Summable.tsum_finsetSum (fun k _ => geom k)
    _ = _ := Finset.sum_congr rfl (fun k _ => val k)
  exact_mod_cast fin


def coeff (k : ℕ) : ℚ := (-1)^k * (2^k / (k.factorial:ℚ)) / (2^(k+1)-1)

theorem coeff_lt_one (k : ℕ) (hk : k ≠ 0) : padicNorm 2 (coeff k) < 1 := by
  have sign (j : ℕ) : padicNorm 2 ((-1:ℚ)^j) = 1 := by simp
  have den : padicNorm 2 ((2:ℚ)^(k+1)-1) = 1 := by
    have nd : ¬(2:ℤ) ∣ 2^(k+1)-1 := by rw [pow_succ]; omega
    have h := (padicNorm.int_eq_one_iff (p:=2) ((2:ℤ)^(k+1)-1)).mpr nd
    push_cast at h
    exact h
  unfold coeff
  rw [padicNorm.div, padicNorm.mul, sign, den, one_mul, div_one]
  have v := padicValNat_factorial_lt_of_ne_zero 2 hk
  have ne : (2:ℚ)^k / (k.factorial:ℚ) ≠ 0 := by positivity
  rw [padicNorm.eq_zpow_of_nonzero ne]
  apply zpow_lt_one_of_neg₀ (by norm_num : (1:ℚ)<2)
  rw [padicValRat.div (by positivity) (by positivity), padicValRat.pow, padicValRat.of_nat]
  have s : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
  rw [s]
  omega

theorem descend_dvd (n m k : ℕ) :
    ((n:ℤ) - m) ∣ ((n.descFactorial k:ℤ) - m.descFactorial k) := by
  simpa only [descPochhammer_eval_eq_descFactorial] using
    Polynomial.sub_dvd_eval_sub (n:ℤ) (m:ℤ) (descPochhammer ℤ k)


theorem term_as_polynomial (n k : ℕ) :
    term n k = coeff k * (n.descFactorial (k+1):ℚ) := by
  unfold term coeff
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  push_cast
  have h : (k.factorial:ℚ) ≠ 0 := by positivity
  field_simp

theorem term_contracts (n m k : ℕ) (hne : n ≠ m) (hk : k ≠ 0) :
    padicNorm 2 (term n k - term m k) < padicNorm 2 ((n:ℚ) - m) := by
  rw [term_as_polynomial n, term_as_polynomial m, ←mul_sub]
  obtain ⟨t, ht⟩ := descend_dvd n m (k+1)
  have hc : (n.descFactorial (k+1):ℚ) - (m.descFactorial (k+1):ℚ) =
      ((n:ℚ)-m) * (t:ℚ) := by exact_mod_cast ht
  rw [hc, padicNorm.mul, padicNorm.mul]
  have dpos : 0 < padicNorm 2 ((n:ℚ)-m) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (sub_ne_zero.mpr (by exact_mod_cast hne))))
  have bound := mul_le_mul_of_nonneg_left (padicNorm.of_int (p:=2) t) dpos.le
  rw [mul_one] at bound
  exact (mul_le_mul_of_nonneg_left bound (padicNorm.nonneg _)).trans_lt
    (by simpa using mul_lt_mul_of_pos_right (coeff_lt_one k hk) dpos)

theorem expansion_extended (n N : ℕ) (hn : n ≤ N) :
    p n = ∑ k ∈ Finset.range N, term n k := by
  rw [expansion]
  apply Finset.sum_subset (fun k hk => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hn))
  intro k _ hkn
  simp only [Finset.mem_range, not_lt] at hkn
  simp [term, Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

/-- The success probability preserves the 2-adic distance between sample sizes. -/
theorem probability_isometry (n m : ℕ) :
    padicNorm 2 (p n - p m) = padicNorm 2 ((n:ℚ)-m) := by
  by_cases h : n = m
  · subst m; simp
  let d := padicNorm 2 ((n:ℚ)-m)
  have dpos : 0 < d :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero (sub_ne_zero.mpr (by exact_mod_cast h))))
  have tail (N : ℕ) : padicNorm 2 (∑ k ∈ Finset.range N, (term n (k+1) - term m (k+1))) < d := by
    induction N with
    | zero => simpa using dpos
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact lt_of_le_of_lt padicNorm.nonarchimedean <| max_lt ih (term_contracts _ _ _ h (by omega))
  let N := max n m
  have hn : n ≤ N+1 := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hm : m ≤ N+1 := le_trans (le_max_right _ _) (Nat.le_succ _)
  rw [expansion_extended n (N+1) hn, expansion_extended m (N+1) hm, ←Finset.sum_sub_distrib,
      Finset.sum_range_succ']
  have t0 (j : ℕ) : term j 0 = (j:ℚ) := by simp [term]; ring
  rw [t0, t0]
  exact (padicNorm.add_eq_max_of_ne (tail N).ne).trans (max_eq_right (tail N).le)

/-- Two different initial group sizes always have different success probabilities. -/
theorem probability_injective : Function.Injective p := by
  intro n m h
  have s := probability_isometry n m
  rw [h, sub_self, padicNorm.zero] at s
  have eq := sub_eq_zero.mp (padicNorm.zero_of_padicNorm_eq_zero s.symm)
  exact_mod_cast eq

#print axioms probability_isometry
#print axioms probability_injective
end DyadicLaw
