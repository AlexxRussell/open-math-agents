import Mathlib

/-!
# Factorial congruences for rounding a growing sequence

A single residue chosen at each index suffices to make the whole sequence
periodic modulo every positive integer, starting at index zero.
-/

namespace BoundedRatios

theorem factorial_period {z : ℕ → ℕ}
    (step : ∀ n : ℕ, 0 < n →
      z n ≡ z (n % 2 ^ n.log2) [MOD n.log2.factorial]) (m n : ℕ) :
    z n ≡ z (n % 2 ^ m) [MOD m.factorial] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2 ^ m
    · rw [Nat.mod_eq_of_lt small]
    · have hmn : 2 ^ m ≤ n := Nat.le_of_not_gt small
      have hn : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 ^ m) hmn
      have hm : m ≤ n.log2 := (Nat.le_log2 hn.ne').2 hmn
      have hpow : 2 ^ n.log2 ≤ n := (Nat.le_log2 hn.ne').1 le_rfl
      have hrem : n % 2 ^ n.log2 < n :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
      have hdiv : 2 ^ m ∣ 2 ^ n.log2 := pow_dvd_pow 2 hm
      have hrec := ih (n % 2 ^ n.log2) hrem
      rw [Nat.mod_mod_of_dvd _ hdiv] at hrec
      exact (Nat.ModEq.of_dvd (Nat.factorial_dvd_factorial hm) (step n hn)).trans hrec

theorem periodic_mod_every_integer {z : ℕ → ℕ}
    (step : ∀ n : ℕ, 0 < n →
      z n ≡ z (n % 2 ^ n.log2) [MOD n.log2.factorial]) (m : ℕ) (hm : 0 < m)
    (n : ℕ) : z (n + 2 ^ m) ≡ z n [MOD m] := by
  have h₁ := factorial_period step m (n + 2 ^ m)
  have h₂ := factorial_period step m n
  rw [Nat.add_mod_right] at h₁
  exact Nat.ModEq.of_dvd (Nat.dvd_factorial hm le_rfl) (h₁.trans h₂.symm)


/-- Round above an integer threshold into the residue class of a representative. -/
def liftResidue (threshold modulus representative : ℕ) : ℕ :=
  (threshold / modulus + 1) * modulus + representative % modulus

theorem liftResidue_congr (threshold modulus representative : ℕ) :
    liftResidue threshold modulus representative ≡ representative [MOD modulus] := by
  simp [liftResidue, Nat.ModEq, Nat.add_mod]

theorem liftResidue_bounds (threshold modulus representative : ℕ) (hm : 0 < modulus) :
    threshold < liftResidue threshold modulus representative ∧
      liftResidue threshold modulus representative ≤ threshold + 2 * modulus := by
  have hdecomp := Nat.div_add_mod threshold modulus
  have hleft := Nat.mod_lt threshold hm
  have hright := Nat.mod_lt representative hm
  simp only [liftResidue, Nat.add_mul, one_mul, Nat.mul_comm (threshold / modulus) modulus]
  omega

/-- The threshold at step n can be chosen from n and the preceding term. -/
def roundSequence (threshold : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : n = 0 then 1 else
    liftResidue (threshold n (roundSequence threshold (n - 1))) n.log2.factorial
      (roundSequence threshold (n % 2 ^ n.log2))
termination_by n
decreasing_by
  · omega
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) ((Nat.le_log2 h).1 le_rfl)

theorem roundSequence_step (threshold : ℕ → ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    roundSequence threshold n ≡ roundSequence threshold (n % 2 ^ n.log2)
        [MOD n.log2.factorial] ∧
    threshold n (roundSequence threshold (n - 1)) < roundSequence threshold n ∧
    roundSequence threshold n ≤ threshold n (roundSequence threshold (n - 1)) +
        2 * n.log2.factorial := by
  have heq : roundSequence threshold n =
      liftResidue (threshold n (roundSequence threshold (n - 1))) n.log2.factorial
        (roundSequence threshold (n % 2 ^ n.log2)) := by
    rw [roundSequence, dif_neg hn.ne']
  rw [heq]
  exact ⟨liftResidue_congr _ _ _, liftResidue_bounds _ _ _ (Nat.factorial_pos _)⟩

theorem roundSequence_period (threshold : ℕ → ℕ → ℕ) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    roundSequence threshold (n + 2 ^ m) ≡ roundSequence threshold n [MOD m] :=
  periodic_mod_every_integer (fun k hk => (roundSequence_step threshold k hk).1) m hm n


/-- A concrete sequence adapting the thresholds to a desired real ratio at each index. -/
noncomputable def integersFor (r : ℕ → ℝ) : ℕ → ℕ :=
  roundSequence (fun n previous => ⌊r (n - 1) * previous⌋₊)

theorem integersFor_period (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    integersFor r (n + 2 ^ m) ≡ integersFor r n [MOD m] :=
  roundSequence_period _ m hm n

theorem integersFor_growth_error (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) :
    2 ^ n ≤ integersFor r n ∧
    0 ≤ (integersFor r (n + 1) : ℝ) - r n * integersFor r n ∧
    (integersFor r (n + 1) : ℝ) - r n * integersFor r n ≤
       2 * ((n + 1).log2.factorial : ℝ) := by
  have localStep (k : ℕ) :
      0 ≤ (integersFor r (k + 1) : ℝ) - r k * integersFor r k ∧
      (integersFor r (k + 1) : ℝ) - r k * integersFor r k ≤
        2 * ((k + 1).log2.factorial : ℝ) := by
    have bounds := (roundSequence_step (fun j previous => ⌊r (j - 1) * previous⌋₊)
      (k + 1) (Nat.succ_pos _)).2
    change _ < integersFor r (k + 1) ∧ integersFor r (k + 1) ≤ _ at bounds
    simp only [Nat.add_sub_cancel] at bounds
    change ⌊r k * (integersFor r k : ℝ)⌋₊ < integersFor r (k + 1) ∧
      integersFor r (k + 1) ≤ ⌊r k * (integersFor r k : ℝ)⌋₊ +
        2 * (k + 1).log2.factorial at bounds
    have h₁ : (⌊r k * (integersFor r k : ℝ)⌋₊ : ℝ) + 1 ≤ (integersFor r (k+1) : ℝ) := by
      exact_mod_cast bounds.1
    have h₂ : (integersFor r (k+1) : ℝ) ≤ (⌊r k * (integersFor r k : ℝ)⌋₊ : ℝ) +
        2 * ((k+1).log2.factorial : ℝ) := by exact_mod_cast bounds.2
    have hp : 0 ≤ r k * (integersFor r k : ℝ) := mul_nonneg (by linarith [hr k]) (by positivity)
    constructor
    · linarith [Nat.lt_floor_add_one (r k * (integersFor r k : ℝ))]
    · linarith [Nat.floor_le hp]
  refine ⟨?_, localStep n⟩
  induction n with
  | zero => simp [integersFor, roundSequence]
  | succ k ih =>
    have hh := (localStep k).1
    have hw := mul_le_mul_of_nonneg_right (hr k) (Nat.cast_nonneg (α := ℝ) (integersFor r k))
    have he : 2 * (integersFor r k : ℝ) ≤ (integersFor r (k+1) : ℝ) := by linarith
    have hz : 2 * integersFor r k ≤ integersFor r (k+1) := by exact_mod_cast he
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans hz


private theorem twice_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      omega

private theorem factorial_sq_le (j : ℕ) : j.factorial ^ 2 ≤ 2 ^ (2 ^ j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hs : (j + 1) ^ 2 ≤ 2 ^ (2 ^ j) := calc
      (j + 1) ^ 2 ≤ (2 ^ j) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)) _
      _ = 2 ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm j 2]
      _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by decide) (twice_le_two_pow j)
    rw [Nat.factorial_succ, mul_pow]
    calc
      (j + 1) ^ 2 * j.factorial ^ 2 ≤ (2 ^ (2 ^ j)) * (2 ^ (2 ^ j)) := Nat.mul_le_mul hs ih
      _ = 2 ^ (2 ^ (j+1)) := by rw [← pow_add, pow_succ 2 j]; congr 1; omega

theorem ratio_error_tendsTo_zero (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) :
    Filter.Tendsto (fun n => (integersFor r (n+1) : ℝ) / integersFor r n - r n)
      Filter.atTop (nhds 0) := by
  let e (n : ℕ) := (integersFor r (n+1) : ℝ) / integersFor r n - r n
  have estimate (n : ℕ) : 0 ≤ e n ∧ (e n)^2 ≤ 8 * (1/2 : ℝ)^n := by
    obtain ⟨hg,hn,he⟩ := integersFor_growth_error r hr n
    let P : ℝ := 2 ^ n
    let Z : ℝ := integersFor r n
    let F : ℝ := (n+1).log2.factorial
    have hP : 0 < P := by dsimp [P]; positivity
    have hPZ : P ≤ Z := by dsimp [P,Z]; exact_mod_cast hg
    have hZ : 0 < Z := hP.trans_le hPZ
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have h : 2 ^ (n+1).log2 ≤ n+1 := (Nat.le_log2 (by omega)).1 le_rfl
    have hsq : F^2 ≤ 2 * P := by
      have hh := (factorial_sq_le (n+1).log2).trans (Nat.pow_le_pow_right (by decide) h)
      dsimp [F, P]
      rw [pow_succ 2 n, mul_comm (2 ^ n) 2] at hh
      exact_mod_cast hh
    have heq : e n = ((integersFor r (n+1) : ℝ) - r n * Z)/Z := by
      dsimp [e,Z] at *
      field_simp
    have hpos : 0 ≤ e n := by rw [heq]; exact div_nonneg hn hZ.le
    have hupper : e n ≤ (2*F)/P := by
      rw [heq]
      exact div_le_div₀ (by positivity) he hP hPZ
    refine ⟨hpos, (pow_le_pow_left₀ hpos hupper 2).trans ?_⟩
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_pow]
    change (2*F)^2 / P^2 ≤ 8/P
    rw [div_le_div_iff₀ (sq_pos_of_pos hP) hP]
    have hm := mul_le_mul_of_nonneg_right hsq hP.le
    nlinarith
  have lim : Filter.Tendsto (fun n => (e n)^2) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => (estimate n).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).const_mul 8
  have hlim := (Real.continuous_sqrt.tendsto 0).comp lim
  change Filter.Tendsto (fun n => Real.sqrt ((e n)^2)) Filter.atTop (nhds (Real.sqrt 0)) at hlim
  have heq : (fun n => Real.sqrt ((e n)^2)) = e := funext (fun n => Real.sqrt_sq (estimate n).1)
  rw [heq, Real.sqrt_zero] at hlim
  exact hlim


theorem two_step_error_tendsTo_zero (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n)
    {B : ℝ} (bounded : ∀ n, r n ≤ B) :
    Filter.Tendsto (fun n => (integersFor r (n+2) : ℝ) / integersFor r n - r n * r (n+1))
      Filter.atTop (nhds 0) := by
  let q (n : ℕ) : ℝ := (integersFor r (n+1) : ℝ) / integersFor r n
  let e (n : ℕ) := q n - r n
  have hz (n : ℕ) : 0 < (integersFor r n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^n) (integersFor_growth_error r hr n).1)
  have he (n : ℕ) : 0 ≤ e n := by
    change 0 ≤ (integersFor r (n+1) : ℝ) / integersFor r n - r n
    rw [sub_nonneg, le_div_iff₀ (hz n)]
    exact sub_nonneg.mp (integersFor_growth_error r hr n).2.1
  have hq (n : ℕ) : q n = r n + e n := by dsimp [e]; ring
  have hboth (n : ℕ) : (integersFor r (n+2) : ℝ) / integersFor r n =
      q n * q (n+1) := by
    dsimp [q]
    field_simp [(hz n).ne', (hz (n+1)).ne']
  have limit : Filter.Tendsto e Filter.atTop (nhds 0) := ratio_error_tendsTo_zero r hr
  have next : Filter.Tendsto (fun n => e (n+1)) Filter.atTop (nhds 0) :=
    limit.comp (Filter.tendsto_add_atTop_nat 1)
  have upper := ((limit.add next).const_mul B).add (limit.mul next)
  apply squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using upper)
  · rw [hboth, hq n, hq (n+1)]
    have h₁ := mul_nonneg (show 0 ≤ r n by linarith [hr n]) (he (n+1))
    have h₂ := mul_nonneg (show 0 ≤ r (n+1) by linarith [hr (n+1)]) (he n)
    nlinarith [mul_nonneg (he n) (he (n+1))]
  · rw [hboth, hq n, hq (n+1)]
    have h₁ := mul_le_mul_of_nonneg_right (bounded n) (he (n+1))
    have h₂ := mul_le_mul_of_nonneg_right (bounded (n+1)) (he n)
    change _ ≤ B * (e n + e (n+1)) + e n * e (n+1)
    nlinarith

end BoundedRatios

#print axioms BoundedRatios.periodic_mod_every_integer
#print axioms BoundedRatios.roundSequence_period
#print axioms BoundedRatios.integersFor_growth_error
#print axioms BoundedRatios.ratio_error_tendsTo_zero
#print axioms BoundedRatios.two_step_error_tendsTo_zero
