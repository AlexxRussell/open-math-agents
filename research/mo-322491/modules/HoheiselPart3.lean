import HoheiselPart2

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel


/-- [HM] Mean value of prime Dirichlet polynomials at well-spaced points (log-free). -/
theorem mean_value : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ N0 N1 : ℕ, (T + 3) ^ 10 ≤ (N0 : ℝ) →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n) →
    ∀ P : Finset ℝ, (∀ t ∈ P, |t| ≤ T) →
    (∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → 1 / Real.log (T + 3) ≤ |t - t'|) →
    ∑ t ∈ P, ‖∑ n ∈ Finset.Ioc N0 N1, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
      C * Real.log N1 ^ 2 := by
  obtain ⟨CL, hCL, hL2⟩ := HM.L2
  refine ⟨3 * CL, by positivity, ?_⟩
  intro T hT N0 N1 hN0 a ha P hPT hPsep
  have hrw : ∀ t : ℝ, ∑ n ∈ Finset.Ioc N0 N1, a n * (n : ℂ) ^ (-((t : ℂ) * I)) =
      HM.Dp (Finset.Ioc N0 N1) a t := by
    intro t
    unfold HM.Dp
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    rw [HM.cpow_eq_ee n hn0 t]
  simp_rw [hrw]
  rcases Nat.lt_or_ge N0 N1 with h01 | h01
  · exact HM.mv_core CL hCL hL2 T hT N0 N1 hN0 h01 a ha P hPT hPsep
  · have hE : Finset.Ioc N0 N1 = ∅ := Finset.Ioc_eq_empty (by omega)
    have h0 : ∀ t, HM.Dp (Finset.Ioc N0 N1) a t = 0 := by
      intro t
      rw [hE]
      simp [HM.Dp]
    simp only [h0, norm_zero]
    norm_num
    positivity



-- ===== from EM.lean =====


namespace EM

/-! ### Complex powers of positive reals -/

theorem cpow_exp {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℝ) : ℂ) ^ s = Complex.exp ((Real.log a : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), Complex.ofReal_log ha.le]

theorem cpow_div' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ((a / b : ℝ) : ℂ) ^ s = ((a : ℝ) : ℂ) ^ s / ((b : ℝ) : ℂ) ^ s := by
  rw [cpow_exp (div_pos ha hb), cpow_exp ha, cpow_exp hb, Real.log_div ha.ne' hb.ne',
    ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem inv_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = ((y : ℝ) : ℂ) ^ s := by
  rw [cpow_exp (inv_pos.mpr hy), cpow_exp hy, Real.log_inv]
  congr 1
  push_cast
  ring

/-! ### The bound for `Wk` -/

theorem norm_exp_sub_one_div_le {M : ℝ} (hM : 0 ≤ M) {s : ℂ} (hs : 0 < s.re) :
    ‖(Complex.exp ((M : ℂ) * s) - 1) / s‖ ≤ (Real.exp (M * s.re) - 1) / s.re := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have h1 : (Complex.exp ((M : ℂ) * s) - 1) / s = ∫ v in (0:ℝ)..M, Complex.exp (s * v) := by
    rw [integral_exp_mul_complex hs0]
    simp [mul_comm]
  have h2 : ∫ v in (0:ℝ)..M, Real.exp (s.re * v) = (Real.exp (M * s.re) - 1) / s.re := by
    rw [intervalIntegral.integral_comp_mul_left (fun v => Real.exp v) hs.ne', integral_exp]
    simp only [smul_eq_mul, mul_zero, Real.exp_zero]
    rw [mul_comm s.re M, div_eq_inv_mul]
  rw [h1, ← h2]
  refine intervalIntegral.norm_integral_le_of_norm_le hM ?_ ?_
  · refine Filter.Eventually.of_forall (fun v _ => ?_)
    rw [Complex.norm_exp]
    simp
  · exact (by fun_prop : Continuous fun v : ℝ => Real.exp (s.re * v)).intervalIntegrable _ _

theorem exp_mul_le {M σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (Real.exp (M * σ) - 1) / σ ≤ Real.exp M - 1 := by
  have h := rpow_one_add_le_one_add_mul_self (s := Real.exp M - 1)
    (by linarith [Real.exp_pos M]) hσ.le hσ1
  have e : (1 + (Real.exp M - 1)) = Real.exp M := by ring
  rw [e, ← Real.exp_mul] at h
  rw [div_le_iff₀ hσ]
  nlinarith

theorem Wk_eq (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) (s : ℂ) :
    Wk x δ s = Complex.exp ((Real.log x : ℂ) * s) *
      ((Complex.exp ((Real.log (1 + δ) : ℂ) * s) - 1) / s) *
      ((Complex.exp (((3 * Real.log (1 + δ) : ℝ) : ℂ) * s) - 1) / s) := by
  have h1 : (0:ℝ) < 1 + δ := by linarith
  have p : ∀ k : ℕ, ((x * (1 + δ) ^ k : ℝ) : ℂ) ^ s =
      Complex.exp ((Real.log x : ℂ) * s) * Complex.exp ((Real.log (1 + δ) : ℂ) * s) ^ k := by
    intro k
    rw [cpow_exp (by positivity), Real.log_mul hx.ne' (by positivity), Real.log_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have p1 : ((x * (1 + δ) : ℝ) : ℂ) ^ s =
      Complex.exp ((Real.log x : ℂ) * s) * Complex.exp ((Real.log (1 + δ) : ℂ) * s) := by
    simpa only [pow_one] using p 1
  have p0 : ((x : ℝ) : ℂ) ^ s = Complex.exp ((Real.log x : ℂ) * s) := by
    simpa only [pow_zero, mul_one] using p 0
  have e3 : Complex.exp (((3 * Real.log (1 + δ) : ℝ) : ℂ) * s) =
      Complex.exp ((Real.log (1 + δ) : ℂ) * s) ^ 3 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold Wk
  rw [p 4, p 3, p1, p0, e3]
  ring

end EM

theorem Wk_bound : ∀ x δ : ℝ, 0 < x → 0 < δ → ∀ s : ℂ, 0 < s.re → s.re ≤ 1 →
    ‖Wk x δ s‖ ≤ x ^ (s.re - 1) * (δ * x * ((1 + δ) ^ 3 - 1)) := by
  intro x δ hx hδ s hs hs1
  have h1 : (0:ℝ) < 1 + δ := by linarith
  have hL : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  rw [EM.Wk_eq x δ hx hδ s, norm_mul, norm_mul]
  have A := EM.norm_exp_sub_one_div_le hL hs
  have B := EM.norm_exp_sub_one_div_le (by linarith : 0 ≤ 3 * Real.log (1 + δ)) hs
  have A' := EM.exp_mul_le (M := Real.log (1 + δ)) hs hs1
  have B' := EM.exp_mul_le (M := 3 * Real.log (1 + δ)) hs hs1
  have e3 : Real.exp (3 * Real.log (1 + δ)) = (1 + δ) ^ 3 := by
    rw [show (3:ℝ) * Real.log (1 + δ) = ((3:ℕ):ℝ) * Real.log (1 + δ) by norm_num,
      Real.exp_nat_mul, Real.exp_log h1]
  rw [Real.exp_log h1] at A'
  rw [e3] at B'
  have hE : ‖Complex.exp ((Real.log x : ℂ) * s)‖ = x ^ s.re := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.rpow_def_of_pos hx]
  have hN1 : ‖(Complex.exp ((Real.log (1 + δ) : ℂ) * s) - 1) / s‖ ≤ δ := by
    linarith
  have hN2 : ‖(Complex.exp (((3 * Real.log (1 + δ) : ℝ) : ℂ) * s) - 1) / s‖ ≤
      (1 + δ) ^ 3 - 1 := by
    linarith
  rw [hE]
  have hxs : 0 ≤ x ^ s.re := Real.rpow_nonneg hx.le _
  calc x ^ s.re * ‖(Complex.exp ((Real.log (1 + δ) : ℂ) * s) - 1) / s‖ *
        ‖(Complex.exp (((3 * Real.log (1 + δ) : ℝ) : ℂ) * s) - 1) / s‖
      ≤ x ^ s.re * δ * ((1 + δ) ^ 3 - 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hN1 hxs) hN2 (norm_nonneg _)
        positivity
    _ = x ^ (s.re - 1) * (δ * x * ((1 + δ) ^ 3 - 1)) := by
        rw [Real.rpow_sub_one hx.ne']
        field_simp

namespace EM

/-! ### Mellin transform of `log⁺(1/u)` -/

/-- indicator of `(0,1]`. -/
def f1 : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (fun _ => (1 : ℂ))

/-- `u ↦ log⁺ (1/u)`. -/
def gl : ℝ → ℂ := fun t => ((lp t⁻¹ : ℝ) : ℂ)

theorem mellin_log_f1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t => Real.log t • f1 t) s ∧
      mellin (fun t => Real.log t • f1 t) s = -(s ^ 2)⁻¹ := by
  have hint : Integrable f1 :=
    (integrableOn_const (s := Set.Ioc (0:ℝ) 1) (C := (1:ℂ)) measure_Ioc_lt_top.ne).integrable_indicator
      measurableSet_Ioc
  have hloc : LocallyIntegrableOn f1 (Set.Ioi 0) := hint.locallyIntegrable.locallyIntegrableOn _
  have hzero : ∀ t : ℝ, 1 < t → f1 t = 0 := fun t ht =>
    Set.indicator_of_notMem (fun h => by linarith [h.2]) _
  have hle : ∀ t, ‖f1 t‖ ≤ 1 := by
    intro t
    unfold f1
    by_cases h : t ∈ Set.Ioc (0:ℝ) 1 <;> simp [h]
  have hf_top : f1 =O[atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    exact (hzero t ht).symm
  have hf_bot : f1 =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0:ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hle t
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc hf_top (by linarith) hf_bot hs
  refine ⟨hconv, ?_⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hev : (fun z : ℂ => z⁻¹) =ᶠ[𝓝 s] mellin f1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have := (hasMellin_one_Ioc hz).2
    rw [one_div] at this
    exact this.symm
  exact (hder.congr_of_eventuallyEq hev).unique (hasDerivAt_inv hs0)

theorem gl_eq {t : ℝ} (ht : 0 < t) : gl t = -(Real.log t • f1 t) := by
  unfold gl f1 lp
  by_cases h : t ≤ 1
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0:ℝ) 1 from ⟨ht, h⟩), Real.log_inv,
      max_eq_left (by linarith [Real.log_nonpos ht.le h])]
    simp
  · push Not at h
    rw [Set.indicator_of_notMem (fun hh => by linarith [hh.2]), Real.log_inv,
      max_eq_right (by linarith [Real.log_pos h])]
    simp

theorem mellin_gl {s : ℂ} (hs : 0 < s.re) : MellinConvergent gl s ∧ mellin gl s = 1 / s ^ 2 := by
  obtain ⟨hc, hm⟩ := mellin_log_f1 hs
  constructor
  · unfold MellinConvergent at hc ⊢
    refine hc.neg.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, gl_eq ht, smul_neg]
  · have h1 : mellin gl s = mellin (fun t => -(Real.log t • f1 t)) s := by
      unfold mellin
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [gl_eq ht])
    have h2 : mellin (fun t => -(Real.log t • f1 t)) s = -mellin (fun t => Real.log t • f1 t) s := by
      unfold mellin
      simp only [smul_neg, integral_neg]
    rw [h1, h2, hm, neg_neg, one_div]

/-! ### The kernel `y^s / s^2` on a vertical line -/

/-- `y^(c+it) / (c+it)^2`. -/
def K (y c t : ℝ) : ℂ := ((y : ℝ) : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) ^ 2

theorem normSq_s (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

theorem s_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem norm_K {y : ℝ} (c : ℝ) (hy : 0 < y) (t : ℝ) : ‖K y c t‖ = y ^ c / (c ^ 2 + t ^ 2) := by
  unfold K
  rw [norm_div, norm_pow, normSq_s, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

theorem K_cont {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : Continuous (K y c) := by
  unfold K
  refine Continuous.div ?_ (by fun_prop) (fun t => pow_ne_zero 2 (s_ne_zero hc t))
  exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy.ne'))

theorem int_inv (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) ∧ ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = Real.pi / a := by
  have heq : (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) = fun t => (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
    funext t
    field_simp
  rw [heq]
  refine ⟨(integrable_inv_one_add_sq.comp_div ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp

theorem K_int {y c : ℝ} (hy : 0 < y) (hc : 0 < c) : Integrable (K y c) := by
  refine Integrable.mono' ((int_inv c hc).1.const_mul (y ^ c)) (K_cont hy hc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_K c hy]
  exact le_of_eq (div_eq_mul_inv _ _)

theorem K_integral {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, K y c t = ((2 * Real.pi * lp y : ℝ) : ℂ) := by
  have hcs : 0 < ((c : ℂ)).re := by simpa using hc
  obtain ⟨hconv, -⟩ := mellin_gl hcs
  have hvert : Complex.VerticalIntegrable (mellin gl) c := by
    unfold Complex.VerticalIntegrable
    refine (K_int one_pos hc).congr (Filter.Eventually.of_forall fun t => ?_)
    have hre : 0 < ((c : ℂ) + t * I).re := by simpa using hc
    show K 1 c t = mellin gl ((c : ℂ) + t * I)
    rw [(mellin_gl hre).2]
    unfold K
    rw [Complex.ofReal_one, Complex.one_cpow]
  have hcont : ContinuousAt gl y⁻¹ := by
    unfold gl lp
    have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy.ne'
    have : ContinuousAt (fun t : ℝ => max (Real.log t⁻¹) 0) y⁻¹ :=
      ((Real.continuousAt_log (inv_ne_zero hy')).comp (continuousAt_inv₀ hy')).max
        continuousAt_const
    exact Complex.continuous_ofReal.continuousAt.comp this
  have h := mellinInv_mellin_eq c gl (inv_pos.mpr hy) hconv hvert hcont
  unfold mellinInv at h
  have hint : (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin gl ((c : ℂ) + t * I)) =
      ∫ t : ℝ, K y c t := by
    congr 1
    funext t
    have hre : 0 < ((c : ℂ) + t * I).re := by simpa using hc
    rw [(mellin_gl hre).2, inv_cpow_neg hy, smul_eq_mul]
    unfold K
    ring
  rw [hint] at h
  have hgl : gl y⁻¹ = ((lp y : ℝ) : ℂ) := by
    unfold gl
    rw [inv_inv]
  rw [hgl, Complex.real_smul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at h ⊢
  rw [← h]
  field_simp

theorem K4_integral {a b d e c : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hc : 0 < c) :
    Integrable (fun t => K a c t - K b c t - K d c t + K e c t) ∧
      ∫ t : ℝ, (K a c t - K b c t - K d c t + K e c t) =
        ((2 * Real.pi * (lp a - lp b - lp d + lp e) : ℝ) : ℂ) := by
  have ia := K_int ha hc
  have ib := K_int hb hc
  have id := K_int hd hc
  have ie := K_int he hc
  have i1 : Integrable (fun t => K a c t - K b c t) := ia.sub ib
  have i2 : Integrable (fun t => K a c t - K b c t - K d c t) := i1.sub id
  refine ⟨i2.add ie, ?_⟩
  rw [integral_add i2 ie, integral_sub i1 id, integral_sub ia ib, K_integral ha hc,
    K_integral hb hc, K_integral hd hc, K_integral he hc]
  push_cast
  ring

theorem Wk_K (x δ c t : ℝ) : Wk x δ ((c : ℂ) + t * I) =
    K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t - K (x * (1 + δ)) c t + K x c t := by
  unfold Wk K
  ring

theorem norm_Wk_le {x δ c : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hc : 0 < c) (t : ℝ) :
    ‖Wk x δ ((c : ℂ) + t * I)‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) := by
  have h1 : (1:ℝ) ≤ 1 + δ := by linarith
  have l1 : x ≤ x * (1 + δ) := le_mul_of_one_le_right hx.le h1
  have l2 : x * (1 + δ) ≤ x * (1 + δ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)) hx.le
  have l3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have hD : 0 < c ^ 2 + t ^ 2 := by positivity
  have b : ∀ y : ℝ, 0 < y → y ≤ x * (1 + δ) ^ 4 →
      ‖K y c t‖ ≤ (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) := by
    intro y hy hyx
    rw [norm_K c hy]
    gcongr
  rw [Wk_K]
  have n1 := norm_add_le (K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t - K (x * (1 + δ)) c t)
    (K x c t)
  have n2 := norm_sub_le (K (x * (1 + δ) ^ 4) c t - K (x * (1 + δ) ^ 3) c t) (K (x * (1 + δ)) c t)
  have n3 := norm_sub_le (K (x * (1 + δ) ^ 4) c t) (K (x * (1 + δ) ^ 3) c t)
  have b3 := b (x * (1 + δ) ^ 4) (by positivity) le_rfl
  have b2 := b (x * (1 + δ) ^ 3) (by positivity) l3
  have b1 := b (x * (1 + δ)) (by positivity) (l2.trans l3)
  have b0 := b x hx (l1.trans (l2.trans l3))
  have : 4 * (x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2) =
      4 * ((x * (1 + δ) ^ 4) ^ c / (c ^ 2 + t ^ 2)) := by ring
  rw [this]
  linarith

end EM

namespace EM

/-! ### Summation over `n` -/

theorem term_n_eq (x δ c : ℝ) (hx : 0 < x) (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        (K (x * (1 + δ) ^ 4 / n) c t - K (x * (1 + δ) ^ 3 / n) c t
          - K (x * (1 + δ) / n) c t + K (x / n) c t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn]
  unfold K Wk
  rw [cpow_div' (by positivity) hn', cpow_div' (by positivity) hn', cpow_div' (by positivity) hn',
    cpow_div' hx hn', Complex.ofReal_natCast]
  ring

theorem F_integral (x δ c : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hc : 0 < c) (n : ℕ) :
    Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n) ∧
    ∫ t : ℝ, Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n =
      ((2 * Real.pi * ((ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n) =
      fun t => (ArithmeticFunction.vonMangoldt n : ℂ) *
        (K (x * (1 + δ) ^ 4 / n) c t - K (x * (1 + δ) ^ 3 / n) c t
          - K (x * (1 + δ) / n) c t + K (x / n) c t) :=
    funext (term_n_eq x δ c hx hδ hn)
  obtain ⟨hi, hv⟩ := K4_integral (a := x * (1 + δ) ^ 4 / n) (b := x * (1 + δ) ^ 3 / n)
    (d := x * (1 + δ) / n) (e := x / n) (by positivity) (by positivity) (by positivity)
    (by positivity) hc
  rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv]
  unfold gw
  push_cast
  ring

theorem gw_zero (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (u : ℝ) (hu : 2 * x < u) :
    gw x δ u = 0 := by
  have hu0 : 0 < u := by linarith
  have h4 : (1 + δ) ^ 4 ≤ 2 := by
    have : (1 + δ) ^ 4 ≤ (1 + 1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith [show (1 + 1 / 10 : ℝ) ^ 4 ≤ 2 by norm_num]
  have h1 : (1:ℝ) ≤ 1 + δ := by linarith
  have key : ∀ a : ℝ, 0 < a → a ≤ 2 * x → lp (a / u) = 0 := by
    intro a ha hax
    unfold lp
    apply max_eq_right
    apply Real.log_nonpos (div_pos ha hu0).le
    rw [div_le_one hu0]
    linarith
  have l3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have l2 : x * (1 + δ) ≤ x * (1 + δ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 3)) hx.le
  have l1 : x ≤ x * (1 + δ) := le_mul_of_one_le_right hx.le h1
  have hb : x * (1 + δ) ^ 4 ≤ 2 * x := by nlinarith
  unfold gw
  rw [key _ (by positivity) hb, key _ (by positivity) (l3.trans hb),
    key _ (by positivity) (l2.trans (l3.trans hb)), key _ hx (l1.trans (l2.trans (l3.trans hb)))]
  ring

theorem sum_identity (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (c : ℝ) (hc : 1 < c) :
    ∫ t : ℝ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) =
      ((2 * Real.pi * ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n : ℝ) : ℂ) := by
  have hc0 : 0 < c := by linarith
  have hF := fun n => F_integral x δ c hx hδ hc0 n
  have hW : Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) := by
    have := (K4_integral (a := x * (1 + δ) ^ 4) (b := x * (1 + δ) ^ 3) (d := x * (1 + δ)) (e := x)
      (by positivity) (by positivity) (by positivity) hx hc0).1
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Wk_K]
  have hnorm : ∀ n : ℕ, (fun t : ℝ => ‖Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) =
      fun t : ℝ => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ *
        ‖Wk x δ ((c : ℂ) + t * I)‖ := by
    intro n
    funext t
    rw [norm_mul, mul_comm, LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) := by
    refine ((summable_norm_iff.mpr hsumm).mul_right (∫ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I)‖)).congr
      (fun n => ?_)
    rw [hnorm n, integral_const_mul]
  have key := integral_tsum_of_summable_integral_norm (fun n => (hF n).1) hsum
  have hG : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) =
      fun t : ℝ => ∑' n : ℕ, Wk x δ ((c : ℂ) + t * I) *
        LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n := by
    funext t
    rw [LSeries, tsum_mul_left]
  rw [hG, ← key, tsum_congr (fun n => (hF n).2)]
  rw [tsum_eq_sum (s := Finset.range (⌊2 * x⌋₊ + 1)) (fun n hn => ?_)]
  · push_cast
    rw [Finset.mul_sum]
  · have hn2 : 2 * x < n := by
      rw [Finset.mem_range, not_lt] at hn
      exact Nat.lt_of_floor_lt (Nat.lt_of_succ_le hn)
    rw [gw_zero x δ hx hδ hδ1 n hn2]
    simp

/-! ### Bounds near `s = 1` -/

theorem Mbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 →
    ‖deriv Z (σ : ℂ) / Z (σ : ℂ)‖ ≤ M := by
  have hZ : ∀ σ : ℝ, 1 ≤ σ → Z (σ : ℂ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ with h | h
    · rw [← h, Complex.ofReal_one, Z_one]
      exact one_ne_zero
    · have hne : (σ : ℂ) ≠ 1 := by
        intro h'
        have := congrArg Complex.re h'
        simp at this
        linarith
      rw [Z_eq hne]
      refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re ?_)
      simp
      linarith
  have hd : Continuous (deriv Z) := (Z_diff.contDiff (n := 1)).continuous_deriv le_rfl
  have hcont : ContinuousOn (fun σ : ℝ => deriv Z (σ : ℂ) / Z (σ : ℂ)) (Set.Icc 1 3) :=
    ((hd.comp Complex.continuous_ofReal).continuousOn).div
      ((Z_diff.continuous.comp Complex.continuous_ofReal).continuousOn)
      (fun σ hσ => hZ σ hσ.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨max M 0, le_max_right _ _, fun σ h1 h3 => (hM σ ⟨h1, h3⟩).trans (le_max_left _ _)⟩

theorem term_real (c : ℝ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n =
      ((‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have e : LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n =
      (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [e, Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))]

theorem R_bound {M : ℝ} (hM : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 3 → ‖deriv Z (σ : ℂ) / Z (σ : ℂ)‖ ≤ M)
    {c : ℝ} (hc : 1 < c) (hc3 : c ≤ 3) :
    ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ ≤
      M + 1 / (c - 1) := by
  have hLf := Lf_eq_LSeries (s := (c : ℂ)) (by simpa using hc)
  have hLS : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) =
      ((∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold LSeries
    exact tsum_congr (fun n => term_real c n)
  have hR0 : 0 ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ :=
    tsum_nonneg (fun n => norm_nonneg _)
  have h1 : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ)‖ =
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
    rw [hLS, Complex.norm_of_nonneg hR0]
  rw [← h1, ← hLf]
  unfold Lf
  have hc1 : 0 < c - 1 := by linarith
  have e : (1 : ℂ) / ((c : ℂ) - 1) = ((1 / (c - 1) : ℝ) : ℂ) := by push_cast; ring
  calc ‖-deriv Z (c : ℂ) / Z (c : ℂ) + 1 / ((c : ℂ) - 1)‖
      ≤ ‖-deriv Z (c : ℂ) / Z (c : ℂ)‖ + ‖1 / ((c : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ M + 1 / (c - 1) := by
      apply add_le_add
      · rw [neg_div, norm_neg]
        exact hM c hc.le hc3
      · rw [e, Complex.norm_of_nonneg (by positivity)]

theorem X3_pow (x δ : ℝ) (hx : 2 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    (x * (1 + δ) ^ 4) ^ (1 + 1 / Real.log x) ≤ 18 * x := by
  have hx0 : 0 < x := by linarith
  have hX : 0 < x * (1 + δ) ^ 4 := by positivity
  have h4 : (1 + δ) ^ 4 ≤ 2 := by
    have : (1 + δ) ^ 4 ≤ (1 + 1 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith [show (1 + 1 / 10 : ℝ) ^ 4 ≤ 2 by norm_num]
  have hb : x * (1 + δ) ^ 4 ≤ 2 * x := by nlinarith
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos (by norm_num)) hl2
  have hlog : Real.log (x * (1 + δ) ^ 4) ≤ 2 * Real.log x := by
    calc Real.log (x * (1 + δ) ^ 4) ≤ Real.log (2 * x) := Real.log_le_log hX hb
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 * Real.log x := by linarith
  rw [Real.rpow_add hX, Real.rpow_one, Real.rpow_def_of_pos hX]
  have he : Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x)) ≤ 9 := by
    have h2 : Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hlx]
      linarith
    calc Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x)) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr h2
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 9 := by
          have := Real.exp_one_lt_d9
          nlinarith [Real.exp_pos 1]
  calc x * (1 + δ) ^ 4 * Real.exp (Real.log (x * (1 + δ) ^ 4) * (1 / Real.log x))
      ≤ (2 * x) * 9 := mul_le_mul hb he (Real.exp_pos _).le (by positivity)
    _ = 18 * x := by ring

end EM

namespace EM

theorem LS_cont {c : ℝ} (hc : 1 < c) :
    Continuous (fun t : ℝ => LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      ((c : ℂ) + t * I)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ≤
      ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy))
  refine (LSeries_differentiableOn _).continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
  show LSeries.abscissaOfAbsConv _ < (((c : ℂ) + (t : ℂ) * I).re : EReal)
  rw [hre]
  exact habs.trans_lt (by exact_mod_cast hc)

theorem LS_bound {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
  have hsumm : Summable (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
  have heq : (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖) =
      fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
    funext n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp
  unfold LSeries
  calc ‖∑' n, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) n‖
      ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          ((c : ℂ) + t * I) n‖ := norm_tsum_le_tsum_norm (by rw [heq]; exact hsumm)
    _ = _ := by rw [heq]

end EM

theorem perron_trunc : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ T : ℝ, 1 ≤ T →
    ‖((∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n : ℝ) : ℂ) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-T)..T,
        Wk x δ (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
            (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)‖ ≤ C * x * Real.log x / T := by
  obtain ⟨M, hM0, hM⟩ := EM.Mbound
  refine ⟨72 * (M / Real.log 2 + 1), ?_⟩
  intro x hx δ hδ hδ1 T hT
  have hx0 : 0 < x := by linarith
  have hl2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlx : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hXc : (x * (1 + δ) ^ 4) ^ (1 + 1 / Real.log x) ≤ 18 * x := EM.X3_pow x δ hx hδ hδ1
  have hfull := EM.sum_identity x δ hx0 hδ hδ1 (1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  have hRb := EM.R_bound hM (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
    (by have : 1 / Real.log x ≤ 2 := by rw [div_le_iff₀ hlx]; linarith
        linarith)
  have hcont := EM.LS_cont (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  have hLSb := EM.LS_bound (c := 1 + 1 / Real.log x)
    (by have : 0 < 1 / Real.log x := by positivity
        linarith)
  generalize hc : 1 + 1 / Real.log x = c at hXc hfull hRb hcont hLSb ⊢
  have hc1 : 1 < c := by
    rw [← hc]
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hc0 : 0 < c := by linarith
  have e1 : 1 / (c - 1) = Real.log x := by rw [← hc, add_sub_cancel_left, one_div_one_div]
  rw [e1] at hRb
  generalize hR : ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
    (c : ℂ) n‖ = R at hRb hLSb
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hLSb 0)
  generalize hS : (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
    (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n) = S at hfull ⊢
  generalize hX : x * (1 + δ) ^ 4 = X at hXc
  have hX0 : 0 < X := by rw [← hX]; positivity
  -- continuity and bounds of the integrand
  have hWc : Continuous (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) := by
    have : (fun t : ℝ => Wk x δ ((c : ℂ) + t * I)) = fun t => EM.K (x * (1 + δ) ^ 4) c t -
        EM.K (x * (1 + δ) ^ 3) c t - EM.K (x * (1 + δ)) c t + EM.K x c t :=
      funext (fun t => EM.Wk_K x δ c t)
    rw [this]
    exact (((EM.K_cont (by positivity) hc0).sub (EM.K_cont (by positivity) hc0)).sub
      (EM.K_cont (by positivity) hc0)).add (EM.K_cont hx0 hc0)
  have hGc : Continuous (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) :=
    hWc.mul hcont
  have hGb : ∀ t : ℝ, ‖Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [norm_mul]
    have h1 := EM.norm_Wk_le hx0 hδ hc0 t
    rw [hX] at h1
    calc ‖Wk x δ ((c : ℂ) + t * I)‖ *
          ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖
        ≤ 4 * X ^ c / (c ^ 2 + t ^ 2) * R :=
          mul_le_mul h1 (hLSb t) (norm_nonneg _) (by positivity)
      _ = 4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := by ring
  have hGint : Integrable (fun t : ℝ => Wk x δ ((c : ℂ) + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) :=
    Integrable.mono' ((EM.int_inv c hc0).1.const_mul (4 * X ^ c * R)) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall hGb)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hsplit := integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hGint
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ((S : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ in Set.Ioc (-T) T, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I) := by
    rw [← hsplit] at hfull
    have hS' : ((S : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ t : ℝ in Set.Ioc (-T) T, Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) +
        ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)) := by
      rw [hfull]
      push_cast
      field_simp
    rw [hS']
    ring
  rw [key, norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hBint := (EM.int_inv T hT0).1.const_mul (8 * X ^ c * R)
  have hB : ‖∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ ≤
      8 * X ^ c * R * (Real.pi / T) := by
    calc _ ≤ ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, ‖Wk x δ ((c : ℂ) + t * I) *
          LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ := by
          refine setIntegral_mono_on hGint.norm.integrableOn hBint.integrableOn
            measurableSet_Ioc.compl (fun t ht => ?_)
          have ht2 : T ^ 2 ≤ t ^ 2 := by
            simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with h | h <;> nlinarith
          have hi : (c ^ 2 + t ^ 2)⁻¹ ≤ 2 * (T ^ 2 + t ^ 2)⁻¹ := by
            have := inv_anti₀ (by positivity : 0 < (T ^ 2 + t ^ 2) / 2)
              (by nlinarith : (T ^ 2 + t ^ 2) / 2 ≤ c ^ 2 + t ^ 2)
            rwa [inv_div, div_eq_mul_inv] at this
          have hA : 0 ≤ 4 * X ^ c * R := by positivity
          calc _ ≤ 4 * X ^ c * R * (c ^ 2 + t ^ 2)⁻¹ := hGb t
            _ ≤ 4 * X ^ c * R * (2 * (T ^ 2 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hi hA
            _ = 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ := by ring
      _ ≤ ∫ t : ℝ, 8 * X ^ c * R * (T ^ 2 + t ^ 2)⁻¹ :=
          setIntegral_le_integral hBint (Filter.Eventually.of_forall fun t => by positivity)
      _ = 8 * X ^ c * R * (Real.pi / T) := by
          rw [integral_const_mul, (EM.int_inv T hT0).2]
  have hR' : R ≤ (M / Real.log 2 + 1) * Real.log x := by
    have : M ≤ M / Real.log 2 * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hl2 hM0
    linarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, Wk x δ ((c : ℂ) + t * I) *
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((c : ℂ) + t * I)‖
      ≤ 1 / (2 * Real.pi) * (8 * X ^ c * R * (Real.pi / T)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 4 * X ^ c * R / T := by
        field_simp
        ring
    _ ≤ 4 * (18 * x) * ((M / Real.log 2 + 1) * Real.log x) / T := by
        gcongr
    _ = 72 * (M / Real.log 2 + 1) * x * Real.log x / T := by ring


-- ===== from ER.lean =====


namespace ER

theorem bdry_mem {z : ℂ} {x0 x1 y0 y1 : ℝ} (hz : OnBdry z x0 x1 y0 y1) :
    z ∈ [[x0, x1]] ×ℂ [[y0, y1]] := by
  rw [mem_reProdIm]
  rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc]

theorem RI_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {x0 x1 y0 y1 : ℝ}
    (h : ∀ i ∈ F, RIable (f i) x0 x1 y0 y1) :
    RI (fun z => ∑ i ∈ F, f i z) x0 x1 y0 y1 = ∑ i ∈ F, RI (f i) x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem RIable_add' {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) : RIable (fun z => f z + g z) x0 x1 y0 y1 :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem contAt_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ F, ContinuousAt (f i) z) : ContinuousAt (fun w => ∑ i ∈ F, f i w) z :=
  tendsto_finsetSum F h

/-- Zeros in `zbox` lie strictly inside the rectangle. -/
theorem zbox_inside {σ1 c T' : ℝ} (hc : 1 < c)
    (hbd : ∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) {u : ℂ} (hu : u ∈ zbox σ1 T') :
    σ1 < u.re ∧ u.re < c ∧ -T' < u.im ∧ u.im < T' := by
  obtain ⟨hZ, hre, him⟩ := mem_zbox.1 hu
  have hlt := Z_re_lt_one hZ
  have hT : -T' ≤ u.im ∧ u.im ≤ T' := abs_le.1 him
  refine ⟨?_, by linarith, ?_, ?_⟩
  · rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inr ⟨mem_uIcc.2 (Or.inl hT), Or.inl h.symm⟩))
  · rcases hT.1.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, by linarith⟩), Or.inl h.symm⟩))
  · rcases hT.2.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, by linarith⟩), Or.inr h⟩))

end ER

theorem rect_residue : ∀ (H : ℂ → ℂ) (V : Set ℂ), IsOpen V → ∀ σ1 c T' : ℝ, σ1 < 1 → 1 < c →
    0 < T' → [[σ1, c]] ×ℂ [[-T', T']] ⊆ V → DifferentiableOn ℂ H V →
    (∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) →
    RI (fun s => H s * Lf s) σ1 c (-T') T' =
      2 * Real.pi * I * (H 1 - ∑ ρ ∈ zbox σ1 T', (mult ρ : ℂ) * H ρ) := by
  intro H V hV σ1 c T' hσ1 hc hT hRV hH hbd
  set F := zbox σ1 T' with hF
  obtain ⟨g, hg, hgF, hfac⟩ := factor F Z Z_diff (fun u _ => Z_order_ne_top u)
  have hZ : (fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z) = Z := funext fun s => (hfac s).symm
  -- g ≠ 0 on the closed rectangle
  have hgR : ∀ s ∈ [[σ1, c]] ×ℂ [[-T', T']], g s ≠ 0 := by
    intro s hs hgs
    rw [mem_reProdIm, uIcc_of_le (by linarith : σ1 ≤ c), uIcc_of_le (by linarith : -T' ≤ T')]
      at hs
    have hZs : Z s = 0 := by rw [hfac s, hgs, mul_zero]
    have hsF : s ∈ F := mem_zbox.2 ⟨hZs, hs.1.1, abs_le.2 hs.2⟩
    exact hgF s hsF hgs
  have hdg : Differentiable ℂ (deriv g) := fun z => ((hg.analyticAt z).deriv).differentiableAt
  have hHat : ∀ z ∈ [[σ1, c]] ×ℂ [[-T', T']], DifferentiableAt ℂ H z :=
    fun z hz => hH.differentiableAt (hV.mem_nhds (hRV hz))
  -- boundary facts
  have hneu : ∀ z, OnBdry z σ1 c (-T') T' → ∀ u ∈ F, z ≠ u := by
    intro z hz u hu hzu
    exact hbd z hz (hzu ▸ (mem_zbox.1 hu).1)
  have hne1 : ∀ z, OnBdry z σ1 c (-T') T' → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
  -- pointwise identity on the boundary
  set G : ℂ → ℂ := fun z => H z / (z - 1) -
    ((∑ u ∈ F, (mult u : ℂ) * (H z / (z - u))) + H z * (deriv g z / g z)) with hG
  have hpt : ∀ z, OnBdry z σ1 c (-T') T' → H z * Lf z = G z := by
    intro z hz
    have hl := logDeriv_factor hg F mult (hneu z hz) (hgR z (ER.bdry_mem hz))
    rw [hZ, logDeriv_apply] at hl
    have hs : ∑ u ∈ F, (mult u : ℂ) * (H z / (z - u)) = H z * ∑ u ∈ F, (mult u : ℂ) / (z - u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    simp only [hG, Lf]
    rw [hs, neg_div, hl]
    ring
  -- integrability
  have hHc : ∀ z, OnBdry z σ1 c (-T') T' → ContinuousAt H z :=
    fun z hz => (hHat z (ER.bdry_mem hz)).continuousAt
  have hpole : ∀ u : ℂ, (∀ z, OnBdry z σ1 c (-T') T' → z ≠ u) →
      RIable (fun z => H z / (z - u)) σ1 c (-T') T' := fun u hu =>
    RIable_of_bdry fun z hz =>
      (hHc z hz).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hu z hz))
  have hRu : ∀ u ∈ F, RIable (fun z => (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' :=
    fun u hu => RIable_of_bdry fun z hz =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRsum : RIable (fun z => ∑ u ∈ F, (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => ER.contAt_sum F _ fun u hu =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRg : RIable (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => (hHc z hz).mul ((hdg z).continuousAt.div
      (hg z).continuousAt (hgR z (ER.bdry_mem hz)))
  -- holomorphic part integrates to zero
  have hzero : RI (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' = 0 := by
    apply RI_eq_zero
    intro z hz
    exact ((hHat z hz).mul ((hdg z).div (hg z) (hgR z hz))).differentiableWithinAt
  -- residues
  have h1 : RI (fun z => H z / (z - 1)) σ1 c (-T') T' = 2 * Real.pi * I * H 1 :=
    RI_pole_gen (by simpa using hσ1) (by simpa using hc) (by simpa using hT)
      (by simpa using hT) hV hRV hH
  have hu : ∀ u ∈ F, RI (fun z => (mult u : ℂ) * (H z / (z - u))) σ1 c (-T') T' =
      (mult u : ℂ) * (2 * Real.pi * I * H u) := by
    intro u huF
    obtain ⟨a1, a2, a3, a4⟩ := ER.zbox_inside hc hbd huF
    rw [RI_const_mul, RI_pole_gen a1 a2 a3 a4 hV hRV hH]
  rw [RI_congr_bdry hpt, hG, RI_sub (hpole 1 hne1) (ER.RIable_add' hRsum hRg), RI_add hRsum hRg,
    ER.RI_sum F _ hRu, Finset.sum_congr rfl hu, h1, hzero, add_zero, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by ring



-- ===== from HD1.lean =====


namespace HD1

open ArithmeticFunction

/-- Real Dirichlet terms `Λ(n) n^{-σ}`. -/
def D (σ : ℝ) (n : ℕ) : ℝ := (vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ)

/-- `∑ Λ(n) n^{-σ}`. -/
def Ssum (σ : ℝ) : ℝ := ∑' n, D σ n

lemma D_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ D σ n :=
  mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma D_zero (σ : ℝ) : D σ 0 = 0 := by simp [D]

lemma norm_term_eq_D (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) s n‖ = D s.re n := by
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D]
  · rw [if_neg hn.ne', D, Real.rpow_neg (Nat.cast_nonneg _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, div_eq_mul_inv]

lemma term_eq_D (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n => (vonMangoldt n : ℂ)) (σ : ℂ) n = ((D σ n : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D]
  · rw [LSeries.term_of_ne_zero hn.ne']
    have : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ofReal_cpow (Nat.cast_nonneg _)]
    rw [this, D, Real.rpow_neg (Nat.cast_nonneg _)]
    push_cast
    rw [div_eq_mul_inv]

lemma D_summable {σ : ℝ} (hσ : 1 < σ) : Summable (D σ) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  have h2 : Summable (fun n => ((D σ n : ℝ) : ℂ)) := h.congr (term_eq_D σ)
  exact Complex.summable_ofReal.mp h2

lemma LS_real {σ : ℝ} (_hσ : 1 < σ) :
    LSeries (fun n => (vonMangoldt n : ℂ)) (σ : ℂ) = ((Ssum σ : ℝ) : ℂ) := by
  rw [LSeries, Ssum, Complex.ofReal_tsum]
  simp_rw [term_eq_D]

lemma norm_LS_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => (vonMangoldt n : ℂ)) s‖ ≤ Ssum s.re := by
  rw [LSeries, Ssum]
  have hsum : Summable (fun n => ‖LSeries.term (fun n => (vonMangoldt n : ℂ)) s n‖) := by
    simp_rw [norm_term_eq_D]; exact D_summable hs
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  simp_rw [norm_term_eq_D]

lemma Ssum_nonneg (σ : ℝ) : 0 ≤ Ssum σ := tsum_nonneg (D_nonneg σ)

lemma Ssum_le_small {C : ℝ}
    (hland : ∀ t : ℝ, ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤ C * Real.log (|t| + 3))
    {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 11 / 10) :
    Ssum σ ≤ C * Real.log 3 + 1 / (σ - 1) := by
  have h := Lf_upper hland (t := 0) hσ hσ'
  have e : ((σ : ℂ) + ((0 : ℝ) : ℂ) * I) = (σ : ℂ) := by simp
  rw [e] at h
  have hsum : 0 ≤ (∑ u ∈ zball (ctr 0), (mult u : ℂ) / ((σ : ℂ) - u)).re := by
    rw [re_sum]
    refine Finset.sum_nonneg fun u hu => re_div_nonneg (Nat.cast_nonneg _) ?_
    have := Z_re_lt_one (mem_zball.1 hu).1
    simp; linarith
  have hpole : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, one_div, ← ofReal_inv, ofReal_re, one_div]
  have hL : (Lf (σ : ℂ)).re = Ssum σ := by
    rw [Lf_eq_LSeries (by simpa using hσ), LS_real hσ, ofReal_re]
  simp only [abs_zero, zero_add] at h
  linarith

lemma Ssum_mono {σ τ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) : Ssum τ ≤ Ssum σ := by
  refine Summable.tsum_le_tsum (fun n => ?_) (D_summable (by linarith)) (D_summable hσ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [D_zero]
  · unfold D
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

lemma Ssum_bound : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ σ : ℝ, 1 < σ → Ssum σ ≤ C' + 1 / (σ - 1) := by
  obtain ⟨C, hC, hland⟩ := landau
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl := fun t s hs hz => (hland t).2 s hs hz
  refine ⟨C * Real.log 3 + 10, by positivity, fun σ hσ => ?_⟩
  by_cases h : σ ≤ 11 / 10
  · have := Ssum_le_small hl hσ h
    linarith
  · push Not at h
    have h1 := Ssum_mono (by norm_num : (1 : ℝ) < 11 / 10) h.le
    have h2 := Ssum_le_small hl (by norm_num : (1 : ℝ) < 11 / 10) le_rfl
    have h3 : 0 ≤ 1 / (σ - 1) := by
      have : 0 < σ - 1 := by linarith
      positivity
    norm_num at h2
    linarith

lemma re_m_div (m : ℝ) (z : ℂ) : ((m : ℂ) / z).re = m * z.re / ‖z‖ ^ 2 := by
  rw [Complex.div_re, Complex.sq_norm]
  simp

end HD1

theorem local_sum : ∃ C2 : ℝ, 0 < C2 ∧ ∀ γ η : ℝ, 0 < η → η ≤ 1 / 10 →
    ∑ u ∈ zball (ctr γ), (mult u : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - u‖ ^ 2 ≤
      C2 * (Real.log (|γ| + 3) + 1 / η) / η := by
  obtain ⟨C, hC, hland⟩ := landau
  have hl := fun t s hs hz => (hland t).2 s hs hz
  refine ⟨2 * C + 2, by positivity, fun γ η hη hη' => ?_⟩
  have hσ : 1 < 1 + η := by linarith
  have hσ' : 1 + η ≤ 11 / 10 := by linarith
  set s0 : ℂ := ((1 + η : ℝ) : ℂ) + γ * I with hs0
  have h := Lf_upper hl (t := γ) hσ hσ'
  have hs0re : s0.re = 1 + η := by simp [hs0]
  -- the Lf term
  have hLf : -(Lf s0).re ≤ C * Real.log 3 + 1 / η := by
    rw [Lf_eq_LSeries (by rw [hs0re]; exact hσ)]
    have h1 := HD1.norm_LS_le (s := s0) (by rw [hs0re]; exact hσ)
    have h2 := HD1.Ssum_le_small hl (σ := s0.re) (by rw [hs0re]; exact hσ) (by rw [hs0re]; exact hσ')
    rw [hs0re, add_sub_cancel_left] at h2
    rw [hs0re] at h1
    have h3 := neg_le_abs (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s0).re
    have h4 := Complex.abs_re_le_norm (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s0)
    linarith
  -- the pole term
  have hpole : (1 / (s0 - 1)).re ≤ 1 / η := by
    have hz : (s0 - 1).re = η := by simp [hs0]
    have := HD1.re_m_div 1 (s0 - 1)
    push_cast at this
    rw [this, hz, one_mul]
    have hn : η ≤ ‖s0 - 1‖ := by
      have := Complex.abs_re_le_norm (s0 - 1)
      rw [hz, abs_of_pos hη] at this; exact this
    rw [div_le_div_iff₀ (by nlinarith) hη]
    nlinarith
  -- the zero sum
  have hsum : η * ∑ u ∈ zball (ctr γ), (mult u : ℝ) / ‖s0 - u‖ ^ 2 ≤
      (∑ u ∈ zball (ctr γ), (mult u : ℂ) / (s0 - u)).re := by
    rw [re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu1 := Z_re_lt_one (mem_zball.1 hu).1
    have hre : (s0 - u).re = 1 + η - u.re := by simp [hs0]
    have := HD1.re_m_div (mult u : ℝ) (s0 - u)
    push_cast at this
    rw [this, hre]
    have hpos : 0 < ‖s0 - u‖ := by
      apply norm_pos_iff.2; intro h0
      have := congrArg Complex.re h0; rw [hre] at this; simp at this; linarith
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have hm : (0 : ℝ) ≤ mult u := Nat.cast_nonneg _
    nlinarith
  have hlog : Real.log 3 ≤ Real.log (|γ| + 3) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg γ])
  have hl3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
  have hfin : η * ∑ u ∈ zball (ctr γ), (mult u : ℝ) / ‖s0 - u‖ ^ 2 ≤
      (2 * C + 2) * (Real.log (|γ| + 3) + 1 / η) := by
    have : C * Real.log 3 ≤ C * Real.log (|γ| + 3) := mul_le_mul_of_nonneg_left hlog hC.le
    have hi : 0 ≤ 1 / η := by positivity
    have hlg : 0 ≤ Real.log (|γ| + 3) := hl3.trans hlog
    nlinarith
  rw [le_div_iff₀ hη]
  linarith

namespace HD1

open ArithmeticFunction

lemma logMul_iter (f : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] f) n = (Complex.log n) ^ k * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show Complex.log n * (LSeries.logMul^[k] f) n = _
    rw [ih]; ring

lemma iD_inv (u s : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => (z - u)⁻¹) s = (-1) ^ k * k.factorial * ((s - u) ^ (k + 1))⁻¹ := by
  rw [iteratedDeriv_eq_iterate]
  have := iter_deriv_inv_linear_sub k (1 : ℂ) u
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]
  dsimp only
  rw [show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

lemma s0_sub_ctr (γ η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 20) :
    ‖((1 + η : ℝ) : ℂ) + γ * I - ctr γ‖ = 1 / 5 - η := by
  have : ((1 + η : ℝ) : ℂ) + γ * I - ctr γ = ((η - 1 / 5 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ctr] <;> ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

lemma abscissa_lt (s : ℂ) (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n => (vonMangoldt n : ℂ)) < s.re := by
  have h : LSeries.abscissaOfAbsConv (fun n => (vonMangoldt n : ℂ)) ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
  exact h.trans_lt (by exact_mod_cast hs)

/-- The detector identity (k-th derivative of Landau's expansion). -/
lemma ident {γ η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 20) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (ctr γ) (11 / 20)))
    (hrep : ∀ s ∈ ball (ctr γ) (11 / 20), Z s ≠ 0 →
      deriv Z s / Z s = ∑ u ∈ zball (ctr γ), (mult u : ℂ) / (s - u) + G s)
    (k : ℕ) {s0 : ℂ} (hs0 : s0 = ((1 + η : ℝ) : ℂ) + γ * I) :
    (-1) ^ k * LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 =
      (-1) ^ k * k.factorial * ((s0 - 1) ^ (k + 1))⁻¹ -
        ∑ u ∈ zball (ctr γ), (mult u : ℂ) * ((-1) ^ k * k.factorial * ((s0 - u) ^ (k + 1))⁻¹) -
        iteratedDeriv k G s0 := by
  have hs0re : s0.re = 1 + η := by simp [hs0]
  have hs0b : s0 ∈ ball (ctr γ) (11 / 20) := by
    rw [mem_ball, dist_eq_norm, hs0, s0_sub_ctr γ η hη hη']; linarith
  have hU : IsOpen (ball (ctr γ) (11 / 20) ∩ {s : ℂ | 1 < s.re}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hev : LSeries (fun n => (vonMangoldt n : ℂ)) =ᶠ[𝓝 s0]
      (fun s => (s - 1)⁻¹ - ∑ u ∈ zball (ctr γ), (mult u : ℂ) * (s - u)⁻¹ - G s) := by
    filter_upwards [hU.mem_nhds ⟨hs0b, by simp only [Set.mem_ofPred_eq, hs0re]; linarith⟩] with s hs
    have hs2 : 1 < s.re := hs.2
    have hZ : Z s ≠ 0 := fun h => by have := Z_re_lt_one h; linarith
    rw [← Lf_eq_LSeries hs2, Lf, neg_div, hrep s hs.1 hZ]
    simp only [div_eq_mul_inv, one_mul]
    ring
  have hne : ∀ u : ℂ, u.re < 1 → s0 - u ≠ 0 := fun u hu h => by
    have := congrArg Complex.re h; simp at this; linarith
  have c1 : ContDiffAt ℂ k (fun s : ℂ => (s - 1)⁻¹) s0 :=
    (contDiffAt_id.sub contDiffAt_const).inv (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)
  have c2 : ∀ u ∈ zball (ctr γ), ContDiffAt ℂ k (fun s : ℂ => (mult u : ℂ) * (s - u)⁻¹) s0 :=
    fun u hu => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv
      (by simpa using hne u (Z_re_lt_one (mem_zball.1 hu).1)))
  have c3 : ContDiffAt ℂ k G s0 := (hG.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs0b)
  have c12 : ContDiffAt ℂ k (fun s : ℂ => ∑ u ∈ zball (ctr γ), (mult u : ℂ) * (s - u)⁻¹) s0 :=
    ContDiffAt.sum c2
  have h1 := hev.iteratedDeriv_eq k
  rw [LSeries_iteratedDeriv k (abscissa_lt s0 (by rw [hs0re]; linarith))] at h1
  rw [h1, iteratedDeriv_fun_sub (c1.sub c12) c3, iteratedDeriv_fun_sub c1 c12,
    iteratedDeriv_fun_sum c2]
  simp only [iteratedDeriv_const_mul_field, iD_inv]

lemma cauchyG {γ η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 20) {G : ℂ → ℂ} {M : ℝ}
    (hG : DifferentiableOn ℂ G (ball (ctr γ) (11 / 20)))
    (hGb : ∀ s : ℂ, ‖s - ctr γ‖ ≤ 1 / 2 → ‖G s‖ ≤ M)
    (k : ℕ) {s0 : ℂ} (hs0 : s0 = ((1 + η : ℝ) : ℂ) + γ * I) :
    ‖iteratedDeriv k G s0‖ ≤ k.factorial * M / (3 / 10) ^ k := by
  have hd : ‖s0 - ctr γ‖ = 1 / 5 - η := by rw [hs0, s0_sub_ctr γ η hη hη']
  have key : ∀ z, ‖z - s0‖ ≤ 3 / 10 → ‖z - ctr γ‖ ≤ 1 / 2 := by
    intro z hz
    have := norm_add_le (z - s0) (s0 - ctr γ)
    rw [sub_add_sub_cancel] at this
    linarith
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    (hG.diffContOnCl_ball ?_) (fun z hz => hGb z (key z (le_of_eq ?_)))
  · intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    linarith [key z hz]
  · rw [mem_sphere, dist_eq_norm] at hz; exact hz

end HD1

namespace HD1

open ArithmeticFunction

/-- Real version of `wt`. -/
def wtr (η : ℝ) (k n : ℕ) : ℝ :=
  (vonMangoldt n : ℝ) / n * (η * Real.log n) ^ k * Real.exp (-(η * Real.log n)) /
    (k.factorial : ℝ)

lemma wt_eq (η : ℝ) (k n : ℕ) : wt η k n = ((wtr η k n : ℝ) : ℂ) := rfl

lemma wtr_nonneg {η : ℝ} (hη : 0 ≤ η) (k n : ℕ) : 0 ≤ wtr η k n := by
  unfold wtr
  have hl := Real.log_natCast_nonneg n
  exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    (pow_nonneg (mul_nonneg hη hl) _)) (Real.exp_pos _).le) (Nat.cast_nonneg _)

lemma wtr_zero (η : ℝ) (k : ℕ) : wtr η k 0 = 0 := by simp [wtr]

lemma norm_wt_phase {η : ℝ} (hη : 0 ≤ η) (γ : ℝ) (k n : ℕ) :
    ‖wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖ = wtr η k n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt_eq, wtr_zero]
  · rw [norm_mul, norm_natCast_cpow_of_pos hn, wt_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (wtr_nonneg hη k n)]
    simp

lemma term_wt {η : ℝ} (_hη : 0 < η) (γ : ℝ) (k n : ℕ) {s0 : ℂ}
    (hs0 : s0 = ((1 + η : ℝ) : ℂ) + γ * I) :
    ((η ^ (k + 1) / k.factorial : ℝ) : ℂ) *
        LSeries.term (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 n =
      (η : ℂ) * (wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt_eq, wtr_zero]
  have hn' : n ≠ 0 := hn.ne'
  rw [LSeries.term_of_ne_zero hn', logMul_iter, wt_eq, wtr]
  have hlog : Complex.log n = ((Real.log n : ℝ) : ℂ) := Complex.natCast_log.symm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℂ) ^ (((1 + η : ℝ)) : ℂ) = (((n : ℝ) * Real.exp (η * Real.log n) : ℝ) : ℂ) := by
    have : ((n : ℝ) ^ (1 + η) : ℝ) = (n : ℝ) * Real.exp (η * Real.log n) := by
      rw [Real.rpow_add hnR, Real.rpow_one, Real.rpow_def_of_pos hnR, mul_comm (Real.log _)]
    rw [← this, ofReal_cpow hnR.le]
    simp
  have hcp : (n : ℂ) ^ s0 = (((n : ℝ) * Real.exp (η * Real.log n) : ℝ) : ℂ) *
      (n : ℂ) ^ ((γ : ℂ) * I) := by
    rw [hs0, cpow_add _ _ (Nat.cast_ne_zero.2 hn'), h1]
  have hneg : (n : ℂ) ^ (-((γ : ℂ) * I)) = ((n : ℂ) ^ ((γ : ℂ) * I))⁻¹ := cpow_neg _ _
  have hne : (n : ℂ) ^ ((γ : ℂ) * I) ≠ 0 := by
    intro h
    have := norm_natCast_cpow_of_pos hn ((γ : ℂ) * I)
    rw [h] at this; simp at this
  have hex : Real.exp (η * Real.log n) ≠ 0 := (Real.exp_pos _).ne'
  rw [hlog, hcp, hneg, Real.exp_neg]
  push_cast
  have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn'
  have hexC : Complex.exp ((η : ℂ) * (Real.log n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma LS_wt {η : ℝ} (hη : 0 < η) (γ : ℝ) (k : ℕ) {s0 : ℂ}
    (hs0 : s0 = ((1 + η : ℝ) : ℂ) + γ * I) :
    Summable (fun n : ℕ => wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))) ∧
    ((η ^ (k + 1) / k.factorial : ℝ) : ℂ) *
        LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 =
      (η : ℂ) * ∑' n : ℕ, wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I)) := by
  have hs0re : s0.re = 1 + η := by simp [hs0]
  have hsum : LSeriesSummable (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      rw [LSeries.absicssaOfAbsConv_logPowMul]; exact abscissa_lt s0 (by rw [hs0re]; linarith))
  set c : ℂ := ((η ^ (k + 1) / k.factorial : ℝ) : ℂ)
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have h2 : ∀ n : ℕ, wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I)) =
      (η : ℂ)⁻¹ * (c * LSeries.term (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 n) := by
    intro n
    rw [term_wt hη γ k n hs0, ← mul_assoc, inv_mul_cancel₀ hηC, one_mul]
  refine ⟨((hsum.mul_left c).mul_left (η : ℂ)⁻¹).congr (fun n => (h2 n).symm), ?_⟩
  rw [LSeries, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext n
  rw [term_wt hη γ k n hs0]

/-- Splitting a convergent series into head, middle block and tail. -/
lemma split_bound (f : ℕ → ℂ) (hf : Summable f) {N0 N1 : ℕ} (h01 : N0 ≤ N1) :
    ‖∑' n, f n‖ ≤ ∑ n ∈ Finset.range (N0 + 1), ‖f n‖ + ‖∑ n ∈ Finset.Ioc N0 N1, f n‖ +
      ‖∑' m : ℕ, f (m + (N1 + 1))‖ := by
  rw [← hf.sum_add_tsum_nat_add (N1 + 1)]
  have hU : Finset.range (N1 + 1) = Finset.range (N0 + 1) ∪ Finset.Ioc N0 N1 := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hD : Disjoint (Finset.range (N0 + 1)) (Finset.Ioc N0 N1) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [hU, Finset.sum_union hD]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine (norm_add_le _ _).trans ?_
  gcongr
  exact norm_sum_le _ _

/-- `y^k e^{-y/2}` is decreasing for `y ≥ 2k`. -/
lemma mono_aux (k : ℕ) {Y y : ℝ} (h0 : 2 * k ≤ Y) (hY : Y ≤ y) :
    y ^ k * Real.exp (-(y / 2)) ≤ Y ^ k * Real.exp (-(Y / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hYp : 0 < Y := by linarith
  have h1 : y / Y ≤ Real.exp (y / Y - 1) := by
    have := Real.add_one_le_exp (y / Y - 1); linarith
  have h2 : (y / Y) ^ k ≤ Real.exp ((y - Y) / 2) := by
    calc (y / Y) ^ k ≤ Real.exp (y / Y - 1) ^ k :=
          pow_le_pow_left₀ (div_nonneg (by linarith) hYp.le) h1 k
      _ = Real.exp (k * (y / Y - 1)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp ((y - Y) / 2) := by
          apply Real.exp_le_exp.2
          have : y / Y - 1 = (y - Y) / Y := by field_simp
          rw [this, mul_div_assoc']
          rw [div_le_div_iff₀ hYp (by norm_num)]
          nlinarith
  have h3 : y ^ k = Y ^ k * (y / Y) ^ k := by
    rw [div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (pow_pos hYp k).ne']
  rw [h3]
  calc Y ^ k * (y / Y) ^ k * Real.exp (-(y / 2)) ≤
        Y ^ k * Real.exp ((y - Y) / 2) * Real.exp (-(y / 2)) := by
        gcongr
    _ = Y ^ k * Real.exp (-(Y / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Pointwise head bound. -/
lemma wtr_head {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (k n : ℕ) (hn : η * Real.log n ≤ A) :
    wtr η k n ≤ Real.exp 1 * A ^ k / k.factorial * D (1 + η / A) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [wtr_zero, D_zero]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hl := Real.log_natCast_nonneg n
  have hΛ := (vonMangoldt_nonneg : (0 : ℝ) ≤ vonMangoldt n)
  have hpow : (η * Real.log n) ^ k ≤ A ^ k := pow_le_pow_left₀ (by positivity) hn k
  have hex : Real.exp (-(η * Real.log n)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hη.le hl; linarith)
  have hinv : 1 / (n : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ (-(1 + η / A)) := by
    rw [Real.rpow_neg hnR.le, Real.rpow_add hnR, Real.rpow_one, Real.rpow_def_of_pos hnR]
    rw [div_le_iff₀ hnR]
    have : Real.exp (Real.log n * (η / A)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.2
      rw [mul_div_assoc', div_le_one hA]; linarith [mul_comm η (Real.log n)]
    have hp : 0 < (n : ℝ) * Real.exp (Real.log n * (η / A)) := by positivity
    rw [mul_inv, ← mul_assoc, mul_assoc (Real.exp 1)]
    rw [show (Real.exp 1 * (((n : ℝ))⁻¹ * (Real.exp (Real.log n * (η / A)))⁻¹) * n) =
      Real.exp 1 / Real.exp (Real.log n * (η / A)) by field_simp]
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith
  unfold wtr D
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfact]
  calc (vonMangoldt n : ℝ) / n * (η * Real.log n) ^ k * Real.exp (-(η * Real.log n))
      ≤ (vonMangoldt n : ℝ) * (1 / n) * A ^ k * 1 := by
        rw [div_eq_mul_one_div]
        gcongr
    _ ≤ (vonMangoldt n : ℝ) * (Real.exp 1 * (n : ℝ) ^ (-(1 + η / A))) * A ^ k * 1 := by
        gcongr
    _ = Real.exp 1 * A ^ k / k.factorial *
          ((vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 + η / A))) * k.factorial := by
        field_simp

/-- Pointwise tail bound. -/
lemma wtr_tail {η Y : ℝ} (_hη : 0 < η) (k n : ℕ) (hY : 2 * k ≤ Y) (hn : Y ≤ η * Real.log n) :
    wtr η k n ≤ Y ^ k * Real.exp (-(Y / 2)) / k.factorial * D (1 + η / 2) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [wtr_zero, D_zero]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hl := Real.log_natCast_nonneg n
  have hΛ := (vonMangoldt_nonneg : (0 : ℝ) ≤ vonMangoldt n)
  set y := η * Real.log n with hy
  have hm := mono_aux k hY hn
  have hsplit : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hD : (n : ℝ) ^ (-(1 + η / 2)) = 1 / n * Real.exp (-(y / 2)) := by
    rw [Real.rpow_neg hnR.le, Real.rpow_add hnR, Real.rpow_one, Real.rpow_def_of_pos hnR,
      Real.exp_neg, hy]
    rw [show Real.log n * (η / 2) = η * Real.log n / 2 by ring]
    field_simp
  unfold wtr D
  rw [hD, hsplit]
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfact]
  have e1 : (vonMangoldt n : ℝ) / n * y ^ k * (Real.exp (-(y / 2)) * Real.exp (-(y / 2))) =
      ((vonMangoldt n : ℝ) / n * Real.exp (-(y / 2))) * (y ^ k * Real.exp (-(y / 2))) := by ring
  have e2 : Y ^ k * Real.exp (-(Y / 2)) / k.factorial *
      ((vonMangoldt n : ℝ) * (1 / n * Real.exp (-(y / 2)))) * k.factorial =
      ((vonMangoldt n : ℝ) / n * Real.exp (-(y / 2))) * (Y ^ k * Real.exp (-(Y / 2))) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end HD1

namespace HD1

open ArithmeticFunction

lemma geomV {A q x : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hx : 0 ≤ x) (hxq : x ≤ q / (2 * (A + 1)))
    {N : ℕ} (hN : 1 ≤ N) : A * N * x ^ N ≤ q ^ N := by
  have h1 : x ^ N ≤ (q / (2 * (A + 1))) ^ N := pow_le_pow_left₀ hx hxq N
  have h2 : (q / (2 * (A + 1))) ^ N = q ^ N * ((1 / 2) ^ N * (1 / (A + 1)) ^ N) := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  have h3 : (1 / (A + 1)) ^ N ≤ 1 / (A + 1) :=
    pow_le_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; linarith) (by omega)
  have h4 : (N : ℝ) * (1 / 2) ^ N ≤ 1 := by
    have : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact this.le
  have h5 : A * (1 / (A + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  calc A * N * x ^ N ≤ A * N * (q ^ N * ((1 / 2) ^ N * (1 / (A + 1)) ^ N)) := by
        rw [← h2]; gcongr
    _ ≤ A * N * (q ^ N * ((1 / 2) ^ N * (1 / (A + 1)))) := by gcongr
    _ = q ^ N * (((N : ℝ) * (1 / 2) ^ N) * (A * (1 / (A + 1)))) := by ring
    _ ≤ q ^ N * (1 * 1) := by
        gcongr
    _ = q ^ N := by ring

lemma far_le {x A : ℝ} (hA : 0 < A) (hx : A < x) (ν : ℕ) (hν : 2 ≤ ν) :
    1 / x ^ ν ≤ 1 / A ^ (ν - 2) * (1 / x ^ 2) := by
  have hx0 : 0 < x := hA.trans hx
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  calc A ^ (ν - 2) * x ^ 2 ≤ x ^ (ν - 2) * x ^ 2 := by gcongr
    _ = x ^ ν := by rw [← pow_add, Nat.sub_add_cancel hν]

lemma turan_near {c : ℝ}
    (hT : ∀ (S : Finset ℂ) (b : ℂ → ℝ) (N : ℕ), S.card ≤ N →
      (∀ z ∈ S, ‖z‖ ≤ 1) → (∀ z ∈ S, 1 ≤ b z) → (∃ z ∈ S, ‖z‖ = 1) →
      ∃ ν : ℕ, N + 1 ≤ ν ∧ ν ≤ 2 * N ∧ c ^ N ≤ ‖∑ z ∈ S, (b z : ℂ) * z ^ ν‖)
    (F : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ u ∈ F, 1 ≤ m u) (s0 u1 : ℂ) (hu1 : u1 ∈ F)
    (hmin : ∀ u ∈ F, ‖s0 - u1‖ ≤ ‖s0 - u‖) (hpos : 0 < ‖s0 - u1‖) (N : ℕ)
    (hN : ∑ u ∈ F, m u ≤ N) :
    ∃ ν : ℕ, N + 1 ≤ ν ∧ ν ≤ 2 * N ∧
      c ^ N ≤ ‖s0 - u1‖ ^ ν * ‖∑ u ∈ F, (m u : ℂ) * ((s0 - u) ^ ν)⁻¹‖ := by
  classical
  set zf : ℂ → ℂ := fun u => (s0 - u1) / (s0 - u) with hzf
  set P := F.image zf
  set b : ℂ → ℝ := fun z => ∑ u ∈ F with zf u = z, m u with hb
  have hcard : P.card ≤ N := by
    have h1 : P.card ≤ F.card := Finset.card_image_le
    have h2 : (F.card : ℝ) ≤ ∑ u ∈ F, m u := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]; push_cast
      exact Finset.sum_le_sum hm
    have : (F.card : ℝ) ≤ N := h2.trans hN
    have : F.card ≤ N := by exact_mod_cast this
    omega
  have hnorm : ∀ u ∈ F, ‖zf u‖ ≤ 1 := by
    intro u hu
    simp only [hzf]
    rw [norm_div, div_le_one (hpos.trans_le (hmin u hu))]
    exact hmin u hu
  have hne : s0 - u1 ≠ 0 := norm_pos_iff.1 hpos
  obtain ⟨ν, h1, h2, h3⟩ := hT P b N hcard
    (by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      exact hnorm u hu)
    (by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      have := Finset.single_le_sum (f := m)
        (fun x hx => le_trans zero_le_one (hm x (Finset.mem_filter.1 hx).1))
        (Finset.mem_filter.2 ⟨hu, rfl⟩ : u ∈ F.filter (fun x => zf x = zf u))
      exact (hm u hu).trans this)
    ⟨zf u1, Finset.mem_image_of_mem _ hu1, by simp [hzf, div_self hne]⟩
  refine ⟨ν, h1, h2, ?_⟩
  have hsum : ∑ z ∈ P, (b z : ℂ) * z ^ ν = ∑ u ∈ F, (m u : ℂ) * (zf u) ^ ν := by
    apply Finset.sum_image'
    intro u hu
    simp only [hb]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]
  have hsum2 : ∑ u ∈ F, (m u : ℂ) * (zf u) ^ ν =
      (s0 - u1) ^ ν * ∑ u ∈ F, (m u : ℂ) * ((s0 - u) ^ ν)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [hzf]
    rw [div_pow, div_eq_mul_inv]
    ring
  rw [hsum, hsum2, norm_mul, norm_pow] at h3
  exact h3

lemma head_sum {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (k N0 : ℕ)
    (hN0 : (N0 : ℝ) ≤ Real.exp (A / η)) :
    ∑ n ∈ Finset.range (N0 + 1), wtr η k n ≤
      Real.exp 1 * A ^ k / k.factorial * Ssum (1 + η / A) := by
  have hσ : 1 < 1 + η / A := lt_add_of_pos_right 1 (by positivity)
  have hpt : ∀ n ∈ Finset.range (N0 + 1), wtr η k n ≤
      Real.exp 1 * A ^ k / k.factorial * D (1 + η / A) n := by
    intro n hn
    apply wtr_head hη hA
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; exact hA.le
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnN : (n : ℝ) ≤ N0 := by
      have := Finset.mem_range.1 hn; exact_mod_cast (by omega : n ≤ N0)
    have : Real.log n ≤ A / η := by
      rw [Real.log_le_iff_le_exp hnR]; linarith
    rw [le_div_iff₀ hη] at this; linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact Summable.sum_le_tsum _ (fun n _ => D_nonneg _ n) (D_summable hσ)

lemma tail_sum {η Y : ℝ} (hη : 0 < η) (k N1 : ℕ) (hY : 2 * k ≤ Y)
    (hN1 : Real.exp (Y / η) < N1 + 1) :
    Summable (fun m : ℕ => wtr η k (m + (N1 + 1))) ∧
      ∑' m : ℕ, wtr η k (m + (N1 + 1)) ≤
        Y ^ k * Real.exp (-(Y / 2)) / k.factorial * Ssum (1 + η / 2) := by
  have hσ : 1 < 1 + η / 2 := by linarith
  set K := Y ^ k * Real.exp (-(Y / 2)) / k.factorial
  have hK : 0 ≤ K := by
    have : 0 ≤ Y := le_trans (by positivity) hY
    positivity
  have hpt : ∀ m : ℕ, wtr η k (m + (N1 + 1)) ≤ K * D (1 + η / 2) (m + (N1 + 1)) := by
    intro m
    apply wtr_tail hη k _ hY
    have hnR : (0 : ℝ) < (m + (N1 + 1) : ℕ) := by positivity
    have hlt : Real.exp (Y / η) < ((m + (N1 + 1) : ℕ) : ℝ) := by push_cast; linarith
    have : Y / η < Real.log ((m + (N1 + 1) : ℕ) : ℝ) := by
      rw [Real.lt_log_iff_exp_lt hnR]; exact hlt
    rw [div_lt_iff₀ hη] at this; linarith
  have hDs : Summable (fun m : ℕ => D (1 + η / 2) (m + (N1 + 1))) :=
    (summable_nat_add_iff (N1 + 1)).2 (D_summable hσ)
  have hs : Summable (fun m : ℕ => wtr η k (m + (N1 + 1))) :=
    Summable.of_nonneg_of_le (fun m => wtr_nonneg hη.le k _) hpt (hDs.mul_left K)
  refine ⟨hs, ?_⟩
  calc ∑' m : ℕ, wtr η k (m + (N1 + 1)) ≤ ∑' m : ℕ, K * D (1 + η / 2) (m + (N1 + 1)) :=
        Summable.tsum_le_tsum hpt hs (hDs.mul_left K)
    _ = K * ∑' m : ℕ, D (1 + η / 2) (m + (N1 + 1)) := tsum_mul_left
    _ ≤ K * Ssum (1 + η / 2) := by
        gcongr
        exact tsum_comp_le_tsum_of_inj (f := D (1 + η / 2)) (D_summable hσ) (D_nonneg _)
          (i := fun m => m + (N1 + 1)) (fun x y h => by simpa using h)

lemma kpow_fact (k : ℕ) : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
  have := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [← Real.exp_nat_mul, mul_one]; exact this

end HD1

namespace HD1

open ArithmeticFunction

lemma exp_pow_split (b : ℝ) (k : ℕ) :
    b ^ k * Real.exp 1 ^ k * Real.exp (-(b * k / 2)) = (b * Real.exp (1 - b / 2)) ^ k := by
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Truncation of the Dirichlet series to the block `(N0, N1]`. -/
lemma trunc {η a b C' q : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (ha : 0 < a) (hae : a * Real.exp 1 ≤ 1)
    (hb : 2 ≤ b) (hbe : b * Real.exp (1 - b / 2) ≤ 1)
    (hC' : 0 ≤ C') (hS : ∀ σ : ℝ, 1 < σ → Ssum σ ≤ C' + 1 / (σ - 1))
    (hHa : ∀ N : ℕ, 1 ≤ N → 8 * (Real.exp 1 * (C' + 2)) * N * (a * Real.exp 1) ^ N ≤ q ^ N)
    (hHb : ∀ N : ℕ, 1 ≤ N → 8 * (C' + 2) * N * (b * Real.exp (1 - b / 2)) ^ N ≤ q ^ N)
    (γ : ℝ) (k N : ℕ) (hN : 1 ≤ N) (hNk : N ≤ k) (hk2 : k ≤ 2 * N)
    (hf : Summable (fun n : ℕ => wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))))
    (hmain : (5 / 8) * q ^ N ≤ η * ‖∑' n : ℕ, wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖) :
    (3 / 8) * q ^ N ≤ η * ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k / η)⌋₊ ⌊Real.exp (b * k / η)⌋₊,
      wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖ := by
  have hkpos : 0 < k := lt_of_lt_of_le hN hNk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
  have hk2R : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk2
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith
  have ha1 : a ≤ 1 := by nlinarith
  have hab : a < b := by linarith
  set f : ℕ → ℂ := fun n => wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I)) with hfdef
  have h01 : ⌊Real.exp (a * k / η)⌋₊ ≤ ⌊Real.exp (b * k / η)⌋₊ := by
    apply Nat.floor_le_floor
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ hη.le
    exact mul_le_mul_of_nonneg_right hab.le (by positivity)
  have hsplit := split_bound f hf h01
  -- head
  have hakp : 0 < a * k := by positivity
  have hhead0 : ∑ n ∈ Finset.range (⌊Real.exp (a * k / η)⌋₊ + 1), ‖f n‖ ≤
      Real.exp 1 * (a * k) ^ k / k.factorial * Ssum (1 + η / (a * k)) := by
    simp only [hfdef, norm_wt_phase hη.le]
    exact head_sum hη hakp k _ (Nat.floor_le (Real.exp_pos _).le)
  have hSh : η * Ssum (1 + η / (a * k)) ≤ C' + a * k := by
    have := hS (1 + η / (a * k)) (lt_add_of_pos_right 1 (by positivity))
    rw [add_sub_cancel_left, one_div_div] at this
    calc η * Ssum (1 + η / (a * k)) ≤ η * (C' + a * k / η) := by gcongr
      _ = η * C' + a * k := by field_simp
      _ ≤ C' + a * k := by nlinarith
  have hP := kpow_fact k
  have hP0 : 0 ≤ (k : ℝ) ^ k / k.factorial := by positivity
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hhead : η * ∑ n ∈ Finset.range (⌊Real.exp (a * k / η)⌋₊ + 1), ‖f n‖ ≤
      Real.exp 1 * (a * Real.exp 1) ^ N * ((C' + 2) * N) := by
    have hS0 : 0 ≤ Ssum (1 + η / (a * k)) := Ssum_nonneg _
    calc η * ∑ n ∈ Finset.range (⌊Real.exp (a * k / η)⌋₊ + 1), ‖f n‖
        ≤ η * (Real.exp 1 * (a * k) ^ k / k.factorial * Ssum (1 + η / (a * k))) := by gcongr
      _ = Real.exp 1 * (a ^ k * ((k : ℝ) ^ k / k.factorial)) * (η * Ssum (1 + η / (a * k))) := by
          rw [mul_pow]; ring
      _ ≤ Real.exp 1 * (a ^ k * Real.exp 1 ^ k) * (C' + a * k) := by gcongr
      _ = Real.exp 1 * (a * Real.exp 1) ^ k * (C' + a * k) := by rw [mul_pow]
      _ ≤ Real.exp 1 * (a * Real.exp 1) ^ N * ((C' + 2) * N) := by
          have h1 : (a * Real.exp 1) ^ k ≤ (a * Real.exp 1) ^ N :=
            pow_le_pow_of_le_one (by positivity) hae hNk
          have h2 : C' + a * k ≤ (C' + 2) * N := by nlinarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
            (by positivity)
  -- tail
  obtain ⟨hts, htl⟩ := tail_sum hη k ⌊Real.exp (b * k / η)⌋₊ (Y := b * k)
    (by nlinarith) (Nat.lt_floor_add_one _)
  have htail0 : ‖∑' m : ℕ, f (m + (⌊Real.exp (b * k / η)⌋₊ + 1))‖ ≤
      (b * k) ^ k * Real.exp (-(b * k / 2)) / k.factorial * Ssum (1 + η / 2) := by
    have hs' : Summable (fun m : ℕ => ‖f (m + (⌊Real.exp (b * k / η)⌋₊ + 1))‖) := by
      simp only [hfdef, norm_wt_phase hη.le]; exact hts
    refine (norm_tsum_le_tsum_norm hs').trans ?_
    simp only [hfdef, norm_wt_phase hη.le]
    exact htl
  have hSt : η * Ssum (1 + η / 2) ≤ C' + 2 := by
    have := hS (1 + η / 2) (by linarith)
    rw [add_sub_cancel_left, one_div_div] at this
    calc η * Ssum (1 + η / 2) ≤ η * (C' + 2 / η) := by gcongr
      _ = η * C' + 2 := by field_simp
      _ ≤ C' + 2 := by nlinarith
  have htail : η * ‖∑' m : ℕ, f (m + (⌊Real.exp (b * k / η)⌋₊ + 1))‖ ≤
      (b * Real.exp (1 - b / 2)) ^ N * ((C' + 2) * N) := by
    have hS0 : 0 ≤ Ssum (1 + η / 2) := Ssum_nonneg _
    have hbe0 : 0 ≤ b * Real.exp (1 - b / 2) := by positivity
    calc η * ‖∑' m : ℕ, f (m + (⌊Real.exp (b * k / η)⌋₊ + 1))‖
        ≤ η * ((b * k) ^ k * Real.exp (-(b * k / 2)) / k.factorial * Ssum (1 + η / 2)) := by
          gcongr
      _ = b ^ k * ((k : ℝ) ^ k / k.factorial) * Real.exp (-(b * k / 2)) *
            (η * Ssum (1 + η / 2)) := by rw [mul_pow]; ring
      _ ≤ b ^ k * Real.exp 1 ^ k * Real.exp (-(b * k / 2)) * (C' + 2) := by gcongr
      _ = (b * Real.exp (1 - b / 2)) ^ k * (C' + 2) := by rw [exp_pow_split]
      _ ≤ (b * Real.exp (1 - b / 2)) ^ N * ((C' + 2) * N) := by
          have h1 : (b * Real.exp (1 - b / 2)) ^ k ≤ (b * Real.exp (1 - b / 2)) ^ N :=
            pow_le_pow_of_le_one hbe0 hbe hNk
          have h2 : C' + 2 ≤ (C' + 2) * N := by nlinarith
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hA := hHa N hN
  have hB := hHb N hN
  have e1 : Real.exp 1 * (a * Real.exp 1) ^ N * ((C' + 2) * N) =
      (8 * (Real.exp 1 * (C' + 2)) * N * (a * Real.exp 1) ^ N) / 8 := by ring
  have e2 : (b * Real.exp (1 - b / 2)) ^ N * ((C' + 2) * N) =
      (8 * (C' + 2) * N * (b * Real.exp (1 - b / 2)) ^ N) / 8 := by ring
  have hs2 := mul_le_mul_of_nonneg_left hsplit hη.le
  rw [mul_add, mul_add] at hs2
  linarith

end HD1

namespace HD1

open ArithmeticFunction

/-- Norm form of the detector identity. -/
lemma ident_norm {γ η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 20) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (ctr γ) (11 / 20)))
    (hrep : ∀ s ∈ ball (ctr γ) (11 / 20), Z s ≠ 0 →
      deriv Z s / Z s = ∑ u ∈ zball (ctr γ), (mult u : ℂ) / (s - u) + G s)
    (k : ℕ) {s0 : ℂ} (hs0 : s0 = ((1 + η : ℝ) : ℂ) + γ * I) :
    (k.factorial : ℝ) * ‖∑ u ∈ zball (ctr γ), (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ ≤
      k.factorial * ‖((s0 - 1) ^ (k + 1))⁻¹‖ +
        ‖LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0‖ +
        ‖iteratedDeriv k G s0‖ := by
  have hid := ident hη hη' hG hrep k hs0
  set E : ℂ := (-1) ^ k * (k.factorial : ℂ)
  have hsum : ∑ u ∈ zball (ctr γ), (mult u : ℂ) * ((-1) ^ k * k.factorial * ((s0 - u) ^ (k + 1))⁻¹)
      = E * ∑ u ∈ zball (ctr γ), (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹ := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  have heq : E * ∑ u ∈ zball (ctr γ), (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹ =
      E * ((s0 - 1) ^ (k + 1))⁻¹ -
        (-1) ^ k * LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0 -
        iteratedDeriv k G s0 := by
    linear_combination hid - hsum
  have hE : ‖E‖ = k.factorial := by simp [E]
  have := congrArg norm heq
  rw [norm_mul, hE] at this
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hE, norm_mul]
  simp

set_option maxHeartbeats 1000000 in
lemma lower_LS {C C2 c q R K0 κ1 : ℝ} (hC : 0 < C) (hC2 : 0 < C2) (hq : 0 < q) (hqc : 4 * q ≤ c)
    (hT : ∀ (S : Finset ℂ) (b : ℂ → ℝ) (N : ℕ), S.card ≤ N →
      (∀ z ∈ S, ‖z‖ ≤ 1) → (∀ z ∈ S, 1 ≤ b z) → (∃ z ∈ S, ‖z‖ = 1) →
      ∃ ν : ℕ, N + 1 ≤ ν ∧ ν ≤ 2 * N ∧ c ^ N ≤ ‖∑ z ∈ S, (b z : ℂ) * z ^ ν‖)
    (hloc : ∀ γ η : ℝ, 0 < η → η ≤ 1 / 10 →
      ∑ u ∈ zball (ctr γ), (mult u : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - u‖ ^ 2 ≤
        C2 * (Real.log (|γ| + 3) + 1 / η) / η)
    (hR2 : 2 ≤ R) (hRg : ∀ M : ℕ, 1 ≤ M → (32 * C2 / q) * M * (1 / R) ^ M ≤ q ^ M)
    (hK0 : 2 * C2 * R ^ 2 ≤ K0) (hK02 : 2 ≤ K0)
    (hκ : κ1 ≤ 1 / 20) (hκA : ∀ N : ℕ, 1 ≤ N → 8 * N * κ1 ^ N ≤ q ^ N)
    (hκG : ∀ N : ℕ, 1 ≤ N → 8 * C * N * (10 * κ1 / 3) ^ N ≤ q ^ N) (hκ3 : 10 * κ1 / 3 ≤ 1)
    {γ η lam : ℝ} (hη : 0 < η) (hηκ : η ≤ κ1) (hlam : 1 ≤ lam) (hγ : 1 < |γ|)
    (hL : Real.log (|γ| + 3) ≤ lam / η)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (ctr γ) (11 / 20)))
    (hGb : ∀ s : ℂ, ‖s - ctr γ‖ ≤ 1 / 2 → ‖G s‖ ≤ C * Real.log (|γ| + 3))
    (hrep : ∀ s ∈ ball (ctr γ) (11 / 20), Z s ≠ 0 →
      deriv Z s / Z s = ∑ u ∈ zball (ctr γ), (mult u : ℂ) / (s - u) + G s)
    {ρ : ℂ} (hρ : Z ρ = 0) (hρim : ρ.im = γ) (hρre : 1 - η ≤ ρ.re) :
    ∃ k : ℕ, ⌈K0 * lam⌉₊ ≤ k ∧ k + 1 ≤ 2 * ⌈K0 * lam⌉₊ ∧
      (5 / 8) * q ^ ⌈K0 * lam⌉₊ ≤ η ^ (k + 1) / k.factorial *
        ‖LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ)))
          (((1 + η : ℝ) : ℂ) + γ * I)‖ := by
  classical
  set N := ⌈K0 * lam⌉₊ with hNdef
  have hNge : K0 * lam ≤ N := Nat.le_ceil _
  have hN2R : (2 : ℝ) ≤ N := by nlinarith
  have hN2 : 2 ≤ N := by exact_mod_cast hN2R
  have hlamN : lam ≤ N := by nlinarith
  have hη20 : η ≤ 1 / 20 := hηκ.trans hκ
  have hκ0 : 0 < κ1 := hη.trans_le hηκ
  set s0 : ℂ := ((1 + η : ℝ) : ℂ) + γ * I with hs0
  set F := zball (ctr γ) with hF
  have hs0re : s0.re = 1 + η := by simp [hs0]
  have hs0im : s0.im = γ := by simp [hs0]
  -- the weighted zero sum
  have hW : ∑ u ∈ F, (mult u : ℝ) / ‖s0 - u‖ ^ 2 ≤ 2 * C2 * lam / η ^ 2 := by
    refine (hloc γ η hη (by linarith)).trans ?_
    have h1 : 1 / η ≤ lam / η := div_le_div_of_nonneg_right hlam hη.le
    calc C2 * (Real.log (|γ| + 3) + 1 / η) / η ≤ C2 * (lam / η + lam / η) / η := by gcongr
      _ = 2 * C2 * lam / η ^ 2 := by field_simp; ring
  have hre_lt : ∀ u ∈ F, u.re < 1 := fun u hu => Z_re_lt_one (mem_zball.1 hu).1
  have hpos_u : ∀ u ∈ F, η < ‖s0 - u‖ := by
    intro u hu
    have h1 := Complex.abs_re_le_norm (s0 - u)
    have h2 : (s0 - u).re = 1 + η - u.re := by simp [hs0re]
    rw [h2] at h1
    have := hre_lt u hu
    rw [abs_of_pos (by linarith)] at h1
    linarith
  -- the zero ρ
  have hρ1 : ρ.re < 1 := Z_re_lt_one hρ
  have hρF : ρ ∈ F := by
    rw [hF, mem_zball]
    refine ⟨hρ, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have : ρ - ctr γ = ((ρ.re - 6 / 5 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ctr, hρim]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs0ρ : ‖s0 - ρ‖ ≤ 2 * η := by
    have : s0 - ρ = ((1 + η - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs0, hρim]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨u1, hu1F, hmin⟩ := Finset.exists_min_image F (fun u => ‖s0 - u‖) ⟨ρ, hρF⟩
  have hd2 : ‖s0 - u1‖ ≤ 2 * η := (hmin ρ hρF).trans hs0ρ
  have hdpos : 0 < ‖s0 - u1‖ := hη.trans (hpos_u u1 hu1F)
  -- near set
  set S0 := F.filter (fun u => ‖s0 - u‖ ≤ R * η) with hS0
  have hRη : 0 < R * η := by positivity
  have hu1S : u1 ∈ S0 := Finset.mem_filter.2 ⟨hu1F, by nlinarith⟩
  have hcard : ∑ u ∈ S0, (mult u : ℝ) ≤ N := by
    have h1 : ∑ u ∈ S0, (mult u : ℝ) ≤ ∑ u ∈ S0, (R * η) ^ 2 * ((mult u : ℝ) / ‖s0 - u‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huF, hun⟩ := Finset.mem_filter.1 hu
      have hp := hpos_u u huF
      have hm : (0 : ℝ) ≤ mult u := Nat.cast_nonneg _
      have hsq : ‖s0 - u‖ ^ 2 ≤ (R * η) ^ 2 := pow_le_pow_left₀ (by linarith) hun 2
      rw [mul_div_assoc', le_div_iff₀ (pow_pos (hη.trans hp) 2)]
      nlinarith
    have h2 : ∑ u ∈ S0, (mult u : ℝ) / ‖s0 - u‖ ^ 2 ≤ ∑ u ∈ F, (mult u : ℝ) / ‖s0 - u‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun u _ _ => by positivity)
    rw [← Finset.mul_sum] at h1
    calc ∑ u ∈ S0, (mult u : ℝ) ≤ (R * η) ^ 2 * (2 * C2 * lam / η ^ 2) := by
          refine h1.trans ?_
          gcongr
          exact h2.trans hW
      _ = 2 * C2 * R ^ 2 * lam := by field_simp
      _ ≤ K0 * lam := by gcongr
      _ ≤ N := hNge
  have hmS : ∀ u ∈ S0, (1 : ℝ) ≤ mult u := by
    intro u hu
    have := mult_pos (mem_zball.1 (Finset.mem_filter.1 hu).1).1
    exact_mod_cast this
  obtain ⟨ν, hν1, hν2, hνc⟩ := turan_near hT S0 (fun u => (mult u : ℝ)) hmS s0 u1 hu1S
    (fun u hu => hmin u (Finset.mem_filter.1 hu).1) hdpos N hcard
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  refine ⟨k, by omega, hν2, ?_⟩
  simp only [Complex.ofReal_natCast] at hνc
  set X := ‖∑ u ∈ S0, (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ with hX
  -- (i) main term
  have hmain : q ^ N ≤ η ^ (k + 1) * X := by
    have h1 : (4 * q) ^ N ≤ c ^ N := pow_le_pow_left₀ (by positivity) hqc N
    have h2 : ‖s0 - u1‖ ^ (k + 1) ≤ (2 * η) ^ (k + 1) := pow_le_pow_left₀ hdpos.le hd2 _
    have h3 : (2 : ℝ) ^ (k + 1) ≤ 4 ^ N := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hX0 : 0 ≤ X := norm_nonneg _
    have h4 : (4 * q) ^ N ≤ 2 ^ (k + 1) * (η ^ (k + 1) * X) := by
      calc (4 * q) ^ N ≤ ‖s0 - u1‖ ^ (k + 1) * X := h1.trans hνc
        _ ≤ (2 * η) ^ (k + 1) * X := by gcongr
        _ = 2 ^ (k + 1) * (η ^ (k + 1) * X) := by rw [mul_pow]; ring
    rw [mul_pow] at h4
    have h5 : (2 : ℝ) ^ (k + 1) * q ^ N ≤ 2 ^ (k + 1) * (η ^ (k + 1) * X) := by
      calc (2 : ℝ) ^ (k + 1) * q ^ N ≤ 4 ^ N * q ^ N := by gcongr
        _ ≤ _ := h4
    exact le_of_mul_le_mul_left h5 (by positivity)
  -- (ii) identity, split near/far
  set Fr := ∑ u ∈ F.filter (fun u => ¬ ‖s0 - u‖ ≤ R * η), (mult u : ℝ) * (1 / ‖s0 - u‖ ^ (k + 1))
    with hFr
  set Lv := ‖LSeries (LSeries.logMul^[k] (fun n => (vonMangoldt n : ℂ))) s0‖
  set Dv := ‖iteratedDeriv k G s0‖
  set Av := ‖((s0 - 1) ^ (k + 1))⁻¹‖
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hii : X ≤ Av + Lv / k.factorial + Dv / k.factorial + Fr := by
    have hI := ident_norm hη hη20 hG hrep k hs0
    have hsplit := Finset.sum_filter_add_sum_filter_not F (fun u => ‖s0 - u‖ ≤ R * η)
      (fun u => (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹)
    have hfar : ‖∑ u ∈ F.filter (fun u => ¬ ‖s0 - u‖ ≤ R * η),
        (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ ≤ Fr := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro u _
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, one_div]
    have hY : X ≤ ‖∑ u ∈ F, (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ + Fr := by
      rw [hX, eq_sub_of_add_eq hsplit]
      exact (norm_sub_le _ _).trans (by linarith [hfar])
    have hI' : ‖∑ u ∈ F, (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ ≤
        Av + Lv / k.factorial + Dv / k.factorial := by
      rw [← mul_le_mul_iff_of_pos_left hfact]
      calc (k.factorial : ℝ) * ‖∑ u ∈ F, (mult u : ℂ) * ((s0 - u) ^ (k + 1))⁻¹‖ ≤
          k.factorial * Av + Lv + Dv := hI
        _ = k.factorial * (Av + Lv / k.factorial + Dv / k.factorial) := by field_simp
    linarith
  -- (iii) pole term
  have hηk : η ^ (k + 1) ≤ κ1 ^ N := by
    calc η ^ (k + 1) ≤ κ1 ^ (k + 1) := pow_le_pow_left₀ hη.le hηκ _
      _ ≤ κ1 ^ N := pow_le_pow_of_le_one hκ0.le (by linarith) (by omega)
  have hiii : η ^ (k + 1) * Av ≤ q ^ N / 8 := by
    have hA1 : Av ≤ 1 := by
      have h1 : 1 ≤ ‖s0 - 1‖ := by
        have := Complex.abs_im_le_norm (s0 - 1)
        have h2 : (s0 - 1).im = γ := by simp [hs0im]
        rw [h2] at this; linarith
      simp only [Av, norm_inv, norm_pow]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    have := hκA N (by omega)
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h8 : 8 * κ1 ^ N ≤ 8 * N * κ1 ^ N := by
      have : 0 ≤ κ1 ^ N := by positivity
      nlinarith
    calc η ^ (k + 1) * Av ≤ κ1 ^ N * 1 := by
          gcongr
      _ ≤ q ^ N / 8 := by linarith
  -- (iv) holomorphic remainder
  have hiv : η ^ (k + 1) * (Dv / k.factorial) ≤ q ^ N / 8 := by
    have hc := cauchyG hη hη20 hG hGb k hs0
    have hlog0 : 0 ≤ Real.log (|γ| + 3) := Real.log_nonneg (by linarith [abs_nonneg γ])
    have h1 : Dv / k.factorial ≤ C * (lam / η) * (10 / 3) ^ k := by
      rw [div_le_iff₀ hfact]
      refine hc.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : C * Real.log (|γ| + 3) ≤ C * (lam / η) := mul_le_mul_of_nonneg_left hL hC.le
      have e : (10 / 3 : ℝ) ^ k * (3 / 10) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (k.factorial : ℝ) * (C * Real.log (|γ| + 3)) ≤ k.factorial * (C * (lam / η)) := by
            gcongr
        _ = C * (lam / η) * (10 / 3) ^ k * k.factorial * (3 / 10) ^ k := by
            rw [show C * (lam / η) * (10 / 3) ^ k * k.factorial * (3 / 10) ^ k =
              C * (lam / η) * k.factorial * ((10 / 3) ^ k * (3 / 10) ^ k) by ring, e]; ring
    have h2 : η ^ (k + 1) * (C * (lam / η) * (10 / 3) ^ k) = C * lam * (10 * η / 3) ^ k := by
      have e3 : (10 * η / 3) ^ k = η ^ k * (10 / 3) ^ k := by rw [← mul_pow]; ring_nf
      have e4 : η / η = 1 := div_self hη.ne'
      rw [e3, pow_succ]
      calc η ^ k * η * (C * (lam / η) * (10 / 3) ^ k) =
          C * lam * (η / η) * (η ^ k * (10 / 3) ^ k) := by ring
        _ = _ := by rw [e4, mul_one]
    have h3 : (10 * η / 3) ^ k ≤ (10 * κ1 / 3) ^ N := by
      calc (10 * η / 3) ^ k ≤ (10 * κ1 / 3) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (10 * κ1 / 3) ^ N := pow_le_pow_of_le_one (by positivity) hκ3 (by omega)
    have := hκG N (by omega)
    calc η ^ (k + 1) * (Dv / k.factorial) ≤ η ^ (k + 1) * (C * (lam / η) * (10 / 3) ^ k) := by
          gcongr
      _ = C * lam * (10 * η / 3) ^ k := h2
      _ ≤ C * N * (10 * κ1 / 3) ^ N := by gcongr
      _ ≤ q ^ N / 8 := by linarith
  -- (v) far zeros
  have hv : η ^ (k + 1) * Fr ≤ q ^ N / 8 := by
    have hk1 : 2 ≤ k + 1 := by omega
    have h1 : Fr ≤ 1 / (R * η) ^ (k + 1 - 2) * (2 * C2 * lam / η ^ 2) := by
      calc Fr ≤ ∑ u ∈ F.filter (fun u => ¬ ‖s0 - u‖ ≤ R * η),
            (mult u : ℝ) * (1 / (R * η) ^ (k + 1 - 2) * (1 / ‖s0 - u‖ ^ 2)) := by
            apply Finset.sum_le_sum
            intro u hu
            have hfu := (Finset.mem_filter.1 hu).2
            push Not at hfu
            exact mul_le_mul_of_nonneg_left (far_le hRη hfu (k + 1) hk1) (Nat.cast_nonneg _)
        _ = 1 / (R * η) ^ (k + 1 - 2) *
              ∑ u ∈ F.filter (fun u => ¬ ‖s0 - u‖ ≤ R * η), (mult u : ℝ) / ‖s0 - u‖ ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
        _ ≤ 1 / (R * η) ^ (k + 1 - 2) * ∑ u ∈ F, (mult u : ℝ) / ‖s0 - u‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun u _ _ => by positivity)
        _ ≤ 1 / (R * η) ^ (k + 1 - 2) * (2 * C2 * lam / η ^ 2) :=
            mul_le_mul_of_nonneg_left hW (by positivity)
    have hk' : k + 1 - 2 + 2 = k + 1 := by omega
    have h2 : η ^ (k + 1) * (1 / (R * η) ^ (k + 1 - 2) * (2 * C2 * lam / η ^ 2)) =
        2 * C2 * lam * (1 / R) ^ (k + 1 - 2) := by
      have hpw : η ^ (k + 1) = η ^ (k + 1 - 2) * η ^ 2 := by
        rw [← pow_add, hk']
      rw [hpw, mul_pow, one_div_pow]
      field_simp
    have hR1 : 1 / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h3 : (1 / R) ^ (k + 1 - 2) ≤ (1 / R) ^ (N - 1) :=
      pow_le_pow_of_le_one (by positivity) hR1 (by omega)
    have hM := hRg (N - 1) (by omega)
    have hNM : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hqN : q ^ N = q * q ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hM1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    set M : ℝ := ((N - 1 : ℕ) : ℝ)
    set P := (1 / R) ^ (N - 1)
    have hP0 : 0 ≤ P := by positivity
    have hM' : 32 * C2 * M * P ≤ q * q ^ (N - 1) := by
      have := mul_le_mul_of_nonneg_left hM hq.le
      calc 32 * C2 * M * P = q * (32 * C2 / q * M * P) := by field_simp
        _ ≤ q * q ^ (N - 1) := this
    calc η ^ (k + 1) * Fr ≤ η ^ (k + 1) * (1 / (R * η) ^ (k + 1 - 2) * (2 * C2 * lam / η ^ 2)) := by
          gcongr
      _ = 2 * C2 * lam * (1 / R) ^ (k + 1 - 2) := h2
      _ ≤ 2 * C2 * N * P := by gcongr
      _ ≤ q ^ N / 8 := by
          rw [hNM, hqN]
          have hx : 0 ≤ 2 * C2 * P * (M - 1) :=
            mul_nonneg (mul_nonneg (by positivity) hP0) (by linarith)
          nlinarith
  -- combine
  have hcomb : η ^ (k + 1) * X ≤ η ^ (k + 1) * Av + η ^ (k + 1) * (Lv / k.factorial) +
      η ^ (k + 1) * (Dv / k.factorial) + η ^ (k + 1) * Fr := by
    have := mul_le_mul_of_nonneg_left hii (by positivity : (0 : ℝ) ≤ η ^ (k + 1))
    linarith [this]
  have e : η ^ (k + 1) / k.factorial * Lv = η ^ (k + 1) * (Lv / k.factorial) := by ring
  rw [e]
  linarith

end HD1

namespace HD1

lemma b_choice {x : ℝ} (hx : 0 < x) : ∃ b : ℝ, 2 ≤ b ∧ b * Real.exp (1 - b / 2) ≤ x := by
  have h0 : 0 ≤ 8 * Real.exp 1 / x := by positivity
  refine ⟨2 + 8 * Real.exp 1 / x, by linarith, ?_⟩
  set b := 2 + 8 * Real.exp 1 / x
  have hb : 0 < b := by positivity
  have hbx : 8 * Real.exp 1 / x ≤ b := by simp only [b]; linarith
  have h1 : (b / 2) ^ 2 / 2 ≤ Real.exp (b / 2) := by
    have := Real.pow_div_factorial_le_exp (b / 2) (by positivity) 2
    simpa using this
  have h2 : Real.exp (1 - b / 2) = Real.exp 1 / Real.exp (b / 2) := by
    rw [Real.exp_sub]
  rw [h2, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
  have h3 : 8 * Real.exp 1 ≤ x * b := by
    rw [div_le_iff₀ hx] at hbx; linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

end HD1

end OMAHoheisel
