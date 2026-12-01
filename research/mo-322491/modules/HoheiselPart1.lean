import Mathlib

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

abbrev Z : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem Z_diff : Differentiable ℂ Z := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem Z_one : Z 1 = 1 := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁]

def mult (ρ : ℂ) : ℕ := analyticOrderNatAt Z ρ

/-! ### Zeros of `Z` -/

theorem Z_zero_iff {s : ℂ} : Z s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  by_cases hs : s = 1
  · subst hs; simp
  · rw [Z_eq hs]; simp [hs, sub_eq_zero]

theorem Z_re_lt_one {s : ℂ} (h : Z s = 0) : s.re < 1 := by
  by_contra h1
  push Not at h1
  exact riemannZeta_ne_zero_of_one_le_re h1 (Z_zero_iff.1 h).2

theorem Z_order_ne_top (u : ℂ) : analyticOrderAt Z u ≠ ⊤ := by
  have h1 : analyticOrderAt Z 1 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr (by rw [Z_one]; exact one_ne_zero))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => Z_diff.analyticAt z) isPreconnected_univ (mem_univ 1) (mem_univ u) h1

theorem Z_zeros_finite {K : Set ℂ} (hK : IsCompact K) : {s : ℂ | Z s = 0 ∧ s ∈ K}.Finite := by
  apply (hK.inter_riemannZetaZeros_finite).subset
  intro s hs
  exact ⟨hs.2, (Z_zero_iff.1 hs.1).2⟩

theorem mult_pos {u : ℂ} (h : Z u = 0) : 0 < mult u := by
  unfold mult
  have h1 : analyticOrderAt Z u ≠ 0 := analyticOrderAt_ne_zero.2 ⟨Z_diff.analyticAt u, h⟩
  have h2 := Z_order_ne_top u
  rw [← Nat.cast_analyticOrderNatAt h2] at h1
  exact Nat.pos_of_ne_zero (by exact_mod_cast h1)

/-! ### Factoring out finitely many zeros -/

theorem div_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ)
    (hn : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ s, f s = (s - a) ^ n * g s := by
  obtain ⟨h, hh, hha, hev⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => if s = a then h a else f s / (s - a) ^ n, ?_, by simpa using hha, ?_⟩
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 a] h := by
        filter_upwards [hev] with w hw
        by_cases hwa : w = a
        · simp [hwa]
        · simp only [hwa, if_false]
          rw [hw, smul_eq_mul]
          have : (w - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwa)
          field_simp
      exact (hh.differentiableAt).congr_of_eventuallyEq this
    · have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 s]
          (fun s => f s / (s - a) ^ n) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [hw]
      apply DifferentiableAt.congr_of_eventuallyEq _ this
      exact (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs))
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have := hev.self_of_nhds
      simpa using this
    · simp only [hs, if_false]
      have : (s - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
      field_simp

theorem order_mul_unit {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a u : ℂ} (hua : u ≠ a) (n : ℕ) :
    analyticOrderAt (fun s => (s - a) ^ n * g s) u = analyticOrderAt g u := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - a) ^ n) u := by fun_prop
  have h2 := analyticOrderAt_mul h1 (hg.analyticAt u)
  have h3 : analyticOrderAt (fun s : ℂ => (s - a) ^ n) u = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (pow_ne_zero _ (sub_ne_zero.2 hua)))
  rw [h3, zero_add] at h2
  exact h2

/-- Factor `f = (∏_{u ∈ F} (s - u)^{ord_u f}) g` with `g` entire and nonzero on `F`. -/
theorem factor (F : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ u ∈ F, analyticOrderAt f u ≠ ⊤) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ u ∈ F, g u ≠ 0) ∧
      ∀ s, f s = (∏ u ∈ F, (s - u) ^ analyticOrderNatAt f u) * g s := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp, by simp⟩
  | insert a F haF ih =>
    intro f hf hfin
    have ha := hfin a (Finset.mem_insert_self a F)
    obtain ⟨g1, hg1, hg1a, hfg1⟩ := div_zero hf a (analyticOrderNatAt f a)
      (Nat.cast_analyticOrderNatAt ha).symm
    have hord : ∀ u ∈ F, analyticOrderAt g1 u = analyticOrderAt f u := by
      intro u hu
      have hua : u ≠ a := fun h => haF (h ▸ hu)
      have : f = fun s => (s - a) ^ analyticOrderNatAt f a * g1 s := funext hfg1
      rw [this, order_mul_unit hg1 hua]
    obtain ⟨g, hg, hgF, hg1g⟩ := ih g1 hg1 (fun u hu => by
      rw [hord u hu]; exact hfin u (Finset.mem_insert_of_mem hu))
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · intro h0
        apply hg1a
        rw [hg1g, h0, mul_zero]
      · exact hgF u hu
    · intro s
      rw [hfg1, hg1g, Finset.prod_insert haF]
      have : ∀ u ∈ F, analyticOrderNatAt g1 u = analyticOrderNatAt f u := by
        intro u hu; unfold analyticOrderNatAt; rw [hord u hu]
      rw [Finset.prod_congr rfl (fun u hu => by rw [this u hu])]
      ring

/-! ### Polynomial growth of `Z` on `Re s ≥ 1/20` -/

/-- Euler–Maclaurin term: `(s-1) n^{-s} + (n+1)^{1-s} - n^{1-s}`. -/
def En (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)

theorem En_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (En n) := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  intro s
  unfold En
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl h1))
    · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)

theorem En_bound (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖En n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs1 : s = 1
  · subst hs1; simp [En]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hns : -s ≠ 0 := neg_ne_zero.2 hs0
  -- f u = u^(1-s), f' u = (1-s) u^(-s), f'' u = (1-s)(-s) u^(-s-1)
  set f' : ℝ → ℂ := fun u => (1 - s) * (u : ℂ) ^ (-s) with hf'
  have hderf : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) (f' u) u := by
    intro u hu
    have := hasDerivAt_ofReal_cpow_const hu.ne' h1s
    simpa [hf', sub_sub, add_comm] using this
  have hderf' : ∀ u : ℝ, 0 < u →
      HasDerivAt f' ((1 - s) * (-s * (u : ℂ) ^ (-s - 1))) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const hu.ne' hns).const_mul (1 - s)
  have hbd2 : ∀ u ∈ Ico (n : ℝ) (n + 1), ‖(1 - s) * (-s * (u : ℂ) ^ (-s - 1))‖ ≤
      ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
    have : u ^ (-s - 1).re ≤ (n : ℝ) ^ (-s.re - 1) := by
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)
    rw [mul_assoc]
    gcongr
  -- step 1: ‖f' u - f' n‖ ≤ K (u - n)
  set K := ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) with hK
  have step1 : ∀ u ∈ Icc (n : ℝ) (n + 1), ‖f' u - f' n‖ ≤ K * (u - n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' _ hbd2
    intro u hu
    exact (hderf' u (hn0.trans_le hu.1)).hasDerivWithinAt
  -- step 2: g u = u^(1-s) - f' n * u
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ (1 - s) - f' n * u) (f' := fun u => f' u - f' n) (C := K)
    (a := n) (b := n + 1) (fun u hu => by
      have h := (hderf u (hn0.trans_le hu.1)).sub ((hasDerivAt_id u).ofReal_comp.const_mul (f' n))
      convert h.hasDerivWithinAt using 1
      · funext y; simp
      · simp)
    (fun u hu => (step1 u (Ico_subset_Icc_self hu)).trans (by
      have : u - n ≤ 1 := by linarith [hu.2]
      have hK0 : 0 ≤ K := by positivity
      nlinarith [hu.1]))
    (n + 1) ⟨by linarith, le_refl _⟩
  have e : En n s = ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - f' n * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      ((((n : ℝ)) : ℂ) ^ (1 - s) - f' n * ((n : ℝ) : ℂ)) := by
    simp only [En, hf']
    push_cast
    ring
  rw [e]
  simpa using step2

theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using h

/-- The Euler–Maclaurin series. -/
def Sser (s : ℂ) : ℂ := ∑' n : ℕ, En (n + 1) s

theorem En_bound' (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have := En_bound (n + 1) (Nat.succ_pos n) s hs
  simpa using this

theorem En_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun n : ℕ => ‖En (n + 1) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => En_bound' n s hs)
    ((summable_shift_rpow (by linarith : -s.re - 1 < -1)).mul_left _)

theorem En_sum_partial (s : ℂ) (N : ℕ) : ∑ n ∈ Finset.range N, En (n + 1) s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [En]
    push_cast
    ring

theorem Sser_eq (s : ℂ) (hs : 1 < s.re) : Sser s = (s - 1) * riemannZeta s - 1 := by
  have hsum := (En_summable s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have := hs'.hasSum.tendsto_sum_nat
    simpa [cpow_neg, one_div] using this
  have h3 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - s)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re) := by
      funext N
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [this]
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    ring_nf
  have h4 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, En (n + 1) s) atTop
      (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [En_sum_partial]
    exact ((h2.const_mul _).add h3).sub_const 1
  rw [Sser]
  rw [tendsto_nhds_unique hsum h4]
  ring

theorem Sser_diffOn {a K : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ Sser ({s : ℂ | a < s.re} ∩ ball 0 K) := by
  have hU : IsOpen ({s : ℂ | a < s.re} ∩ ball 0 K) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow (by linarith : -a - 1 < -1)).mul_left ((K + 1) * K))
    (fun n => (En_differentiable (n + 1) (Nat.succ_pos n)).differentiableOn) hU ?_
  intro n w hw
  have hw1 : a < w.re := hw.1
  have hw2 : ‖w‖ < K := by simpa using hw.2
  refine (En_bound' n w (by linarith)).trans ?_
  have h1 : ‖w - 1‖ ≤ K + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + 1 := by simp; linarith
  have h2 : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 1) := by positivity
  calc ‖w - 1‖ * ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) ≤ (K + 1) * K * ((n : ℝ) + 1) ^ (-a - 1) := by
        have hK : 0 < K := lt_of_le_of_lt (norm_nonneg w) hw2
        gcongr

theorem Z_eq_series {s : ℂ} (hs : 0 < s.re) : Z s = 1 + Sser s := by
  set a := min (s.re / 2) 1
  set K := ‖s‖ + 3
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have has : a < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V := {s : ℂ | a < s.re} ∩ ball 0 K
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt a).inter (convex_ball 0 K)).isPreconnected
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show a < (2 : ℂ).re
      simp only [re_ofNat]
      linarith
    · simp [K]; linarith [norm_nonneg s]
  have hsV : s ∈ V := ⟨has, by simp [K]⟩
  have hf : AnalyticOnNhd ℂ Z V := fun z _ => Z_diff.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => 1 + Sser s) V :=
    ((differentiableOn_const 1).add (Sser_diffOn ha)).analyticOnNhd hV
  have heq : Z =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 + Sser s) := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [Z_eq hw1, Sser_eq w hw]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc h2V heq hsV

theorem Z_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ C * (‖s‖ + 1) ^ 2 := by
  set C0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(21 / 20 : ℝ))
  have hC0 : 0 ≤ C0 := tsum_nonneg fun n => by positivity
  refine ⟨C0 + 1, by linarith, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [Z_eq_series hs0, Sser]
  have hsum := En_summable s hs0
  have hb : ∑' n : ℕ, ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * C0 := by
    rw [← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun n => (En_bound' n s hs0).trans ?_)
      ((summable_shift_rpow (by norm_num)).mul_left _)
    gcongr
    · linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · linarith
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  calc ‖1 + ∑' n : ℕ, En (n + 1) s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ * C0 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_one]
        gcongr
        exact (norm_tsum_le_tsum_norm hsum).trans hb
    _ ≤ (C0 + 1) * (‖s‖ + 1) ^ 2 := by
        have : ‖s - 1‖ * ‖s‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s, norm_nonneg (s - 1)]
        nlinarith [norm_nonneg s]

theorem zeta_lower : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 6 / 5 ≤ s.re → c ≤ ‖riemannZeta s‖ := by

  have hsum : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖) := by
    have h := (ArithmeticFunction.LSeriesSummable_moebius_iff (s := (6 / 5 : ℂ))).2 (by norm_num)
    exact h.norm
  set C1 := ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖
  have hC1 : 0 ≤ C1 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 / (C1 + 1), by positivity, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hprod
  have hle : ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ C1 := by
    have hb : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖ := fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
    have hs' : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
    exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hsum)
  have h1 : 1 = ‖riemannZeta s‖ * ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    rw [← norm_mul, hprod]; simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (riemannZeta s), norm_nonneg (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s)]

/-! ### Landau's local expansion of `Z'/Z` -/

/-- Centres `6/5 + i t`. -/
def ctr (t : ℝ) : ℂ := 6 / 5 + t * I

/-- Zeros of `Z` in the closed disc of radius `11/20` about `c`. -/
def zball (c : ℂ) : Finset ℂ := (Z_zeros_finite (isCompact_closedBall c (11 / 20))).toFinset

theorem mem_zball {c u : ℂ} : u ∈ zball c ↔ Z u = 0 ∧ u ∈ closedBall c (11 / 20) := by
  simp [zball]

theorem ctr_re (t : ℝ) : (ctr t).re = 6 / 5 := by simp [ctr]
theorem ctr_im (t : ℝ) : (ctr t).im = t := by simp [ctr]

theorem norm_ctr_le (t : ℝ) : ‖ctr t‖ ≤ |t| + 6 / 5 := by
  unfold ctr
  calc ‖(6 / 5 : ℂ) + t * I‖ ≤ ‖(6 / 5 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |t| + 6 / 5 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num; ring

/-- The log-derivative of a factorization. -/
theorem logDeriv_factor {g : ℂ → ℂ} (hg : Differentiable ℂ g) (F : Finset ℂ) (m : ℂ → ℕ)
    {s : ℂ} (hsF : ∀ u ∈ F, s ≠ u) (hgs : g s ≠ 0) :
    logDeriv (fun z => (∏ u ∈ F, (z - u) ^ m u) * g z) s =
      ∑ u ∈ F, (m u : ℂ) / (s - u) + deriv g s / g s := by
  have hP : (∏ u ∈ F, (s - u) ^ m u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))
  rw [logDeriv_mul s hP hgs (by fun_prop) (hg s)]
  rw [logDeriv_prod (f := fun u z => (z - u) ^ m u) (x := s)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))) (fun u _ => by fun_prop)]
  rw [logDeriv_apply g s]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
  have : deriv (fun z : ℂ => z - u) s = 1 := by simp
  rw [this]
  field_simp

theorem bc_at {h : ℂ → ℂ} {c : ℂ} {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 < Λ)
    (hd : DifferentiableOn ℂ h (ball c R)) (hre : ∀ w ∈ ball c R, (h w).re ≤ Λ) (h0 : h c = 0)
    {w : ℂ} (hw : w ∈ ball c R) : ‖h w‖ ≤ 2 * Λ * ‖w - c‖ / (R - ‖w - c‖) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) R, c + z ∈ ball c R := by
    intro z hz; simpa [dist_eq_norm] using hz
  have hd' : DifferentiableOn ℂ (fun z => h (c + z)) (ball 0 R) :=
    hd.comp (by fun_prop) hmaps
  have := Complex.borelCaratheodory_zero (f := fun z => h (c + z)) (z := w - c) hΛ hd'
    (fun z hz => hre _ (hmaps z hz)) hR (by simpa [dist_eq_norm] using hw) (by simpa using h0)
  simpa using this

/-- Primitive of `g'/g` on a disc where `g ≠ 0`, with `g = g(c) exp(h)`. -/
theorem log_on_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {R : ℝ}
    (hne : ∀ w ∈ ball c R, g w ≠ 0) (hc : c ∈ ball c R) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ w ∈ ball c R, HasDerivAt h (deriv g w / g w) w) ∧
      ∀ w ∈ ball c R, g w = g c * Complex.exp (h w) := by
  have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c R) :=
    fun w hw => ((hdg w).div (hg w) (hne w hw)).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := (hdiff.isExactOn_ball).with_val_at c 0
  refine ⟨H, hH0, hH, ?_⟩
  have hφd : ∀ w ∈ ball c R, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
    intro w hw
    have h1 := (hg w).hasDerivAt
    have h2 := ((hH w hw).neg).cexp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have := hne w hw
    field_simp
    ring
  intro w hw
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (f := fun w => g w * Complex.exp (-H w))
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hφd z hz).deriv) hw hc
  simp only [hH0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

theorem log_ratio_bound (A0 : ℝ) (t : ℝ) (CZ m0 : ℝ) (hCZ : 0 < CZ) (hm0 : 0 < m0)
    (hA0 : |Real.log (CZ / m0)| ≤ A0) :
    Real.log (CZ * (|t| + 4) ^ 2 / m0) ≤ (A0 + 4) * Real.log (|t| + 3) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hL : 1 ≤ Real.log (|t| + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have h1 : Real.log (CZ * (|t| + 4) ^ 2 / m0) = Real.log (CZ / m0) + 2 * Real.log (|t| + 4) := by
    rw [show CZ * (|t| + 4) ^ 2 / m0 = CZ / m0 * (|t| + 4) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h2 : Real.log (|t| + 4) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((|t| + 3) ^ (2 : ℝ)) = (|t| + 3) * (|t| + 3) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add (by positivity)]; simp]
    nlinarith
  have h3 : Real.log (CZ / m0) ≤ A0 := (le_abs_self _).trans hA0
  have hA0' : 0 ≤ A0 := (abs_nonneg _).trans hA0
  nlinarith

theorem landau : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ C * Real.log (|t| + 3) ∧
    ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤
        C * Real.log (|t| + 3) := by
  obtain ⟨CZ, hCZ, hZb⟩ := Z_bound
  obtain ⟨cz, hcz, hzl⟩ := zeta_lower
  set m0 := cz / 5 with hm0def
  have hm0 : 0 < m0 := by positivity
  set A0 := |Real.log (CZ / m0)|
  have hl12 : 0 < Real.log (12 / 11) := Real.log_pos (by norm_num)
  refine ⟨(A0 + 5) * (1680 + 1 / Real.log (12 / 11)), by positivity, fun t => ?_⟩
  set c := ctr t with hc
  set F := zball c with hF
  set L := Real.log (|t| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  set M := CZ * (|t| + 4) ^ 2 with hMdef
  have hM0 : 0 < M := by positivity
  set Λ := Real.log (M / m0) with hΛdef
  have hΛ : Λ ≤ (A0 + 4) * L := log_ratio_bound A0 t CZ m0 hCZ hm0 le_rfl
  obtain ⟨g, hg, hgF, hZg⟩ := factor F Z Z_diff (fun u _ => Z_order_ne_top u)
  set n := ∑ u ∈ F, mult u with hn
  have hmult : ∀ u, analyticOrderNatAt Z u = mult u := fun u => rfl
  simp only [hmult] at hZg
  -- bound of `Z` near the centre
  have hZbd : ∀ z ∈ closedBall c (23 / 20), ‖Z z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 20 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc, ctr_re] at this
      have := neg_abs_le (z.re - 6 / 5); linarith
    refine (hZb z hre).trans ?_
    have hz' : ‖z‖ ≤ |t| + 47 / 20 := by
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        _ ≤ 23 / 20 + (|t| + 6 / 5) := add_le_add hz (norm_ctr_le t)
        _ = |t| + 47 / 20 := by ring
    have : (‖z‖ + 1) ^ 2 ≤ (|t| + 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hMdef]; exact mul_le_mul_of_nonneg_left this hCZ.le
  -- lower bound at the centre
  have hZc : m0 ≤ ‖Z c‖ := by
    have hc1 : c ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hc, ctr_re] at this; norm_num at this
    rw [Z_eq hc1, norm_mul]
    have h1 : 1 / 5 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      rw [sub_re, hc, ctr_re] at this; norm_num at this ⊢; linarith
    have h2 := hzl c (by rw [hc, ctr_re])
    rw [hm0def]
    calc cz / 5 = 1 / 5 * cz := by ring
      _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := by gcongr
  -- the product is large on the sphere and small at the centre
  have hPsph : ∀ z ∈ sphere c (23 / 20), (3 / 5 : ℝ) ^ n ≤ ‖∏ u ∈ F, (z - u) ^ mult u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ mult u‖ ≤ (11 / 20 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    rw [norm_sub_rev]; exact hu'
  -- `g` on the big disc
  have hgsph : ∀ z ∈ frontier (ball c (23 / 20)), ‖g z‖ ≤ M / (3 / 5) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hZbd z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (3 / 5) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ mult u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ mult u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (23 / 20), ‖g w‖ ≤ M / (3 / 5) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m0 / (11 / 20) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m0 ≤ ‖Z c‖ := hZc
      _ = ‖∏ u ∈ F, (c - u) ^ mult u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (11 / 20) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (11 / 20) ^ n := by ring
  -- zero count
  have hcount : (n : ℝ) * Real.log (12 / 11) ≤ Λ := by
    have h1 := hgball c (mem_closedBall_self (by norm_num))
    have h2 : m0 / (11 / 20) ^ n ≤ M / (3 / 5) ^ n := hgc.trans h1
    have h3 : (12 / 11 : ℝ) ^ n ≤ M / m0 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
      rw [le_div_iff₀ hm0]
      have e : (12 / 11 : ℝ) ^ n * (11 / 20) ^ n = (3 / 5) ^ n := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 11 / 20) n]
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    exact this
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hcount
  refine ⟨?_, ?_⟩
  · -- count bound
    have : (n : ℝ) ≤ Λ / Real.log (12 / 11) := by rw [le_div_iff₀ hl12]; exact hcount
    have hsum : (∑ u ∈ F, (mult u : ℝ)) = n := by rw [hn]; push_cast; rfl
    rw [hsum]
    calc (n : ℝ) ≤ Λ / Real.log (12 / 11) := this
      _ ≤ (A0 + 4) * L / Real.log (12 / 11) := by gcongr
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          rw [div_le_iff₀ hl12]
          have : 0 ≤ (A0 + 5) * 1680 * L * Real.log (12 / 11) := by positivity
          have e : (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L * Real.log (12 / 11) =
              (A0 + 5) * 1680 * L * Real.log (12 / 11) + (A0 + 5) * L := by field_simp
          rw [e]; nlinarith
  · intro s hs hZs
    -- `g` does not vanish on the small disc
    have hgne : ∀ w ∈ ball c (11 / 20), g w ≠ 0 := by
      intro w hw hgw
      by_cases hwF : w ∈ F
      · exact hgF w hwF hgw
      · apply hwF
        rw [hF, mem_zball]
        refine ⟨by rw [hZg w, hgw, mul_zero], ball_subset_closedBall hw⟩
    obtain ⟨h, hh0, hhd, hhg⟩ := log_on_ball hg hgne (mem_ball_self (by norm_num))
    -- real part bound
    have hre : ∀ w ∈ ball c (11 / 20), (h w).re ≤ Λ + 1 := by
      intro w hw
      have h1 := hgball w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
      have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
        rw [hhg w hw, norm_mul, Complex.norm_exp]
      have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
      have h3 : Real.exp (h w).re ≤ M / m0 := by
        have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (3 / 5) ^ n := h2 ▸ h1
        have h5 : M / (3 / 5) ^ n ≤ (M / m0) * ‖g c‖ := by
          have h7 : M / (3 / 5) ^ n ≤ M / (11 / 20) ^ n :=
            div_le_div_of_nonneg_left hM0.le (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          have h6 : (M / m0) * (m0 / (11 / 20) ^ n) ≤ (M / m0) * ‖g c‖ := by gcongr
          have e : (M / m0) * (m0 / (11 / 20) ^ n) = M / (11 / 20) ^ n := by field_simp
          rw [e] at h6
          exact h7.trans h6
        have := h4.trans h5
        nlinarith
      have := (Real.le_log_iff_exp_le (by positivity)).2 h3
      linarith
    have hdiffh : DifferentiableOn ℂ h (ball c (11 / 20)) :=
      fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt
    -- Cauchy estimate at `s`
    have hsball : s ∈ ball c (11 / 20) := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hsub : closedBall s (1 / 40) ⊆ ball c (11 / 20) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm]
      calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
        _ < 11 / 20 := by linarith
    have hcauchy : ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      · exact DifferentiableOn.diffContOnCl
          (hdiffh.mono (closure_ball s (by norm_num : (1 / 40 : ℝ) ≠ 0) ▸ hsub))
      · intro z hz
        have hz' : z ∈ ball c (11 / 20) := hsub (sphere_subset_closedBall hz)
        have hzc : ‖z - c‖ ≤ 21 / 40 := by
          rw [mem_sphere, dist_eq_norm] at hz
          calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
            _ ≤ 21 / 40 := by linarith
        have hbc := bc_at (by norm_num) (by linarith) hdiffh hre hh0 hz'
        refine hbc.trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (z - c)]
    have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
    have hsF : ∀ u ∈ F, s ≠ u := by
      intro u hu hsu
      exact hZs (hsu ▸ (mem_zball.1 hu).1)
    have hlog : deriv Z s / Z s = ∑ u ∈ F, (mult u : ℂ) / (s - u) + deriv g s / g s := by
      have hfun : Z = fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z := funext hZg
      rw [← logDeriv_apply, hfun]
      exact logDeriv_factor hg F mult hsF (hgne s hsball)
    rw [hlog, add_sub_cancel_left, ← hderiv]
    calc ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := hcauchy
      _ = 1680 * (Λ + 1) := by ring
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          have h1 : Λ + 1 ≤ (A0 + 5) * L := by nlinarith
          have h2 : 0 ≤ (A0 + 5) * (1 / Real.log (12 / 11)) * L := by positivity
          nlinarith

/-! ### `-ζ'/ζ` and the zero-free region -/


theorem landauG : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ C * Real.log (|t| + 3) ∧
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (ctr t) (11 / 20)) ∧
      (∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → ‖G s‖ ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ ball (ctr t) (11 / 20), Z s ≠ 0 →
        deriv Z s / Z s = ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u) + G s := by
  obtain ⟨CZ, hCZ, hZb⟩ := Z_bound
  obtain ⟨cz, hcz, hzl⟩ := zeta_lower
  set m0 := cz / 5 with hm0def
  have hm0 : 0 < m0 := by positivity
  set A0 := |Real.log (CZ / m0)|
  have hl12 : 0 < Real.log (12 / 11) := Real.log_pos (by norm_num)
  refine ⟨(A0 + 5) * (1680 + 1 / Real.log (12 / 11)), by positivity, fun t => ?_⟩
  set c := ctr t with hc
  set F := zball c with hF
  set L := Real.log (|t| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  set M := CZ * (|t| + 4) ^ 2 with hMdef
  have hM0 : 0 < M := by positivity
  set Λ := Real.log (M / m0) with hΛdef
  have hΛ : Λ ≤ (A0 + 4) * L := log_ratio_bound A0 t CZ m0 hCZ hm0 le_rfl
  obtain ⟨g, hg, hgF, hZg⟩ := factor F Z Z_diff (fun u _ => Z_order_ne_top u)
  set n := ∑ u ∈ F, mult u with hn
  have hmult : ∀ u, analyticOrderNatAt Z u = mult u := fun u => rfl
  simp only [hmult] at hZg
  -- bound of `Z` near the centre
  have hZbd : ∀ z ∈ closedBall c (23 / 20), ‖Z z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 20 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc, ctr_re] at this
      have := neg_abs_le (z.re - 6 / 5); linarith
    refine (hZb z hre).trans ?_
    have hz' : ‖z‖ ≤ |t| + 47 / 20 := by
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        _ ≤ 23 / 20 + (|t| + 6 / 5) := add_le_add hz (norm_ctr_le t)
        _ = |t| + 47 / 20 := by ring
    have : (‖z‖ + 1) ^ 2 ≤ (|t| + 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hMdef]; exact mul_le_mul_of_nonneg_left this hCZ.le
  -- lower bound at the centre
  have hZc : m0 ≤ ‖Z c‖ := by
    have hc1 : c ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hc, ctr_re] at this; norm_num at this
    rw [Z_eq hc1, norm_mul]
    have h1 : 1 / 5 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      rw [sub_re, hc, ctr_re] at this; norm_num at this ⊢; linarith
    have h2 := hzl c (by rw [hc, ctr_re])
    rw [hm0def]
    calc cz / 5 = 1 / 5 * cz := by ring
      _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := by gcongr
  -- the product is large on the sphere and small at the centre
  have hPsph : ∀ z ∈ sphere c (23 / 20), (3 / 5 : ℝ) ^ n ≤ ‖∏ u ∈ F, (z - u) ^ mult u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ mult u‖ ≤ (11 / 20 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hu' := (mem_zball.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    rw [norm_sub_rev]; exact hu'
  -- `g` on the big disc
  have hgsph : ∀ z ∈ frontier (ball c (23 / 20)), ‖g z‖ ≤ M / (3 / 5) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hZbd z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (3 / 5) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ mult u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ mult u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (23 / 20), ‖g w‖ ≤ M / (3 / 5) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m0 / (11 / 20) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m0 ≤ ‖Z c‖ := hZc
      _ = ‖∏ u ∈ F, (c - u) ^ mult u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (11 / 20) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (11 / 20) ^ n := by ring
  -- zero count
  have hcount : (n : ℝ) * Real.log (12 / 11) ≤ Λ := by
    have h1 := hgball c (mem_closedBall_self (by norm_num))
    have h2 : m0 / (11 / 20) ^ n ≤ M / (3 / 5) ^ n := hgc.trans h1
    have h3 : (12 / 11 : ℝ) ^ n ≤ M / m0 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
      rw [le_div_iff₀ hm0]
      have e : (12 / 11 : ℝ) ^ n * (11 / 20) ^ n = (3 / 5) ^ n := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 11 / 20) n]
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    exact this
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hcount
  refine ⟨?_, ?_⟩
  · -- count bound
    have : (n : ℝ) ≤ Λ / Real.log (12 / 11) := by rw [le_div_iff₀ hl12]; exact hcount
    have hsum : (∑ u ∈ F, (mult u : ℝ)) = n := by rw [hn]; push_cast; rfl
    rw [hsum]
    calc (n : ℝ) ≤ Λ / Real.log (12 / 11) := this
      _ ≤ (A0 + 4) * L / Real.log (12 / 11) := by gcongr
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          rw [div_le_iff₀ hl12]
          have : 0 ≤ (A0 + 5) * 1680 * L * Real.log (12 / 11) := by positivity
          have e : (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L * Real.log (12 / 11) =
              (A0 + 5) * 1680 * L * Real.log (12 / 11) + (A0 + 5) * L := by field_simp
          rw [e]; nlinarith
  · -- the remainder `G = g′/g`
    -- `g` does not vanish on the small disc
    have hgne : ∀ w ∈ ball c (11 / 20), g w ≠ 0 := by
      intro w hw hgw
      by_cases hwF : w ∈ F
      · exact hgF w hwF hgw
      · apply hwF
        rw [hF, mem_zball]
        refine ⟨by rw [hZg w, hgw, mul_zero], ball_subset_closedBall hw⟩
    obtain ⟨h, hh0, hhd, hhg⟩ := log_on_ball hg hgne (mem_ball_self (by norm_num))
    -- real part bound
    have hre : ∀ w ∈ ball c (11 / 20), (h w).re ≤ Λ + 1 := by
      intro w hw
      have h1 := hgball w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
      have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
        rw [hhg w hw, norm_mul, Complex.norm_exp]
      have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
      have h3 : Real.exp (h w).re ≤ M / m0 := by
        have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (3 / 5) ^ n := h2 ▸ h1
        have h5 : M / (3 / 5) ^ n ≤ (M / m0) * ‖g c‖ := by
          have h7 : M / (3 / 5) ^ n ≤ M / (11 / 20) ^ n :=
            div_le_div_of_nonneg_left hM0.le (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          have h6 : (M / m0) * (m0 / (11 / 20) ^ n) ≤ (M / m0) * ‖g c‖ := by gcongr
          have e : (M / m0) * (m0 / (11 / 20) ^ n) = M / (11 / 20) ^ n := by field_simp
          rw [e] at h6
          exact h7.trans h6
        have := h4.trans h5
        nlinarith
      have := (Real.le_log_iff_exp_le (by positivity)).2 h3
      linarith
    have hdiffh : DifferentiableOn ℂ h (ball c (11 / 20)) :=
      fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt
    have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
    refine ⟨fun w => deriv g w / g w,
      fun w hw => ((hdg w).div (hg w) (hgne w hw)).differentiableWithinAt,
      fun s hs => ?_, fun s hs' hZs => ?_⟩
    · -- Cauchy estimate at `s`
      have hsball : s ∈ ball c (11 / 20) := by
        rw [mem_ball, dist_eq_norm]; linarith
      have hsub : closedBall s (1 / 40) ⊆ ball c (11 / 20) := by
        intro z hz
        rw [mem_closedBall, dist_eq_norm] at hz
        rw [mem_ball, dist_eq_norm]
        calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
          _ < 11 / 20 := by linarith
      have hcauchy : ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := by
        apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
        · exact DifferentiableOn.diffContOnCl
            (hdiffh.mono (closure_ball s (by norm_num : (1 / 40 : ℝ) ≠ 0) ▸ hsub))
        · intro z hz
          have hz' : z ∈ ball c (11 / 20) := hsub (sphere_subset_closedBall hz)
          have hzc : ‖z - c‖ ≤ 21 / 40 := by
            rw [mem_sphere, dist_eq_norm] at hz
            calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
              _ ≤ 21 / 40 := by linarith
          have hbc := bc_at (by norm_num) (by linarith) hdiffh hre hh0 hz'
          refine hbc.trans ?_
          rw [div_le_iff₀ (by linarith)]
          nlinarith [norm_nonneg (z - c)]
      have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
      show ‖deriv g s / g s‖ ≤ _
      rw [← hderiv]
      calc ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := hcauchy
        _ = 1680 * (Λ + 1) := by ring
        _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
            have hA0 : 0 ≤ A0 := abs_nonneg _
            have h1 : Λ + 1 ≤ (A0 + 5) * L := by nlinarith
            have h2 : 0 ≤ (A0 + 5) * (1 / Real.log (12 / 11)) * L := by positivity
            nlinarith
    · have hsball : s ∈ ball c (11 / 20) := hs'
      have hsF : ∀ u ∈ F, s ≠ u := by
        intro u hu hsu
        exact hZs (hsu ▸ (mem_zball.1 hu).1)
      have hlog : deriv Z s / Z s = ∑ u ∈ F, (mult u : ℂ) / (s - u) + deriv g s / g s := by
        have hfun : Z = fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z := funext hZg
        rw [← logDeriv_apply, hfun]
        exact logDeriv_factor hg F mult hsF (hgne s hsball)
      exact hlog
/-- `-ζ'/ζ` expressed through `Z`. -/
def Lf (s : ℂ) : ℂ := -deriv Z s / Z s + 1 / (s - 1)

theorem trivChar_one_eq : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
  funext s; simp [DirichletCharacter.LFunctionTrivChar]

theorem deriv_Z {s : ℂ} (hs : s ≠ 1) :
    deriv Z s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  rw [trivChar_one_eq] at this
  exact this

theorem Lf_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    Lf s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, Lf, deriv_Z hs1,
    Z_eq hs1]
  field_simp
  ring

/-- `Re (3 + 4w + w²) ≥ 0` on the unit circle. -/
theorem three_four_one_aux {w : ℂ} (hw : ‖w‖ = 1) : 0 ≤ (3 + 4 * w + w ^ 2).re := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this; nlinarith
  have : (3 + 4 * w + w ^ 2).re = 2 * (1 + w.re) ^ 2 := by
    simp only [add_re, mul_re, pow_two]; norm_num; nlinarith
  rw [this]; positivity

theorem three_four_one {σ γ : ℝ} (hσ : 1 < σ) :
    0 ≤ (3 * Lf σ + 4 * Lf (σ + γ * I) + Lf (σ + 2 * γ * I)).re := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hre1 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hre2 : 1 < ((σ : ℂ) + γ * I).re := by simpa using hσ
  have hre3 : 1 < ((σ : ℂ) + 2 * γ * I).re := by simpa using hσ
  rw [Lf_eq_LSeries hre1, Lf_eq_LSeries hre2, Lf_eq_LSeries hre3]
  have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1).LSeriesHasSum
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre2).LSeriesHasSum
  have h3 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre3).LSeriesHasSum
  have hsum := Complex.hasSum_re (((h1.mul_left 3).add (h2.mul_left 4)).add h3)
  refine hsum.nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [LSeries.term, hn.ne', if_false]
  set w : ℂ := (n : ℂ) ^ (-(γ * I)) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_natCast_cpow_of_pos hn]; simp
  have hp : ∀ k : ℕ, (n : ℂ) ^ ((σ : ℂ) + k * γ * I) = (n : ℂ) ^ (σ : ℂ) * (w ^ k)⁻¹ := by
    intro k
    rw [cpow_add _ _ hn0, hw, ← cpow_nat_mul,
      show (k : ℂ) * -((γ : ℂ) * I) = -(k * γ * I) by ring, cpow_neg, inv_inv]
  have e1 := hp 1
  have e2 := hp 2
  simp only [Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat] at e1 e2
  rw [e1, e2]
  have hnσ : (n : ℂ) ^ (σ : ℂ) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← ofReal_natCast, ofReal_cpow (by positivity)]
  rw [hnσ]
  have hw0 : w ≠ 0 := by intro h; rw [h] at hwn; simp at hwn
  have hpos : 0 < (n : ℝ) ^ σ := by positivity
  have key : 3 * ((f n) / ((n : ℝ) ^ σ : ℝ)) + 4 * ((f n) / (((n : ℝ) ^ σ : ℝ) * w⁻¹)) +
      (f n) / (((n : ℝ) ^ σ : ℝ) * (w ^ 2)⁻¹) =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * (3 + 4 * w + w ^ 2) := by
    simp only [f]
    push_cast
    field_simp
  simp only [f] at key
  rw [key, re_ofReal_mul]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hpos.le)
    (three_four_one_aux hwn)

theorem zero_free_low : ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℂ, Z ρ = 0 → |ρ.im| ≤ 1 → ρ.re ≤ 1 - η := by
  set K : Set ℂ := (fun y : ℝ => (1 : ℂ) + y * I) '' Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | Z s ≠ 0} := isOpen_ne_fun Z_diff.continuous continuous_const
  have hKU : K ⊆ {s : ℂ | Z s ≠ 0} := by
    rintro _ ⟨y, -, rfl⟩ h
    have := Z_re_lt_one h
    simp at this
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ / 2, by positivity, fun ρ hρ him => ?_⟩
  by_contra hlt
  push Not at hlt
  have hρ1 := Z_re_lt_one hρ
  have hmem : ρ ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨1 + ρ.im * I, ⟨ρ.im, ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩,
      rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have : ρ - (1 + ρ.im * I) = ((ρ.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact hδK hmem hρ

theorem re_div_nonneg {m : ℝ} {z : ℂ} (hm : 0 ≤ m) (hz : 0 ≤ z.re) : 0 ≤ ((m : ℂ) / z).re := by
  rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
  exact mul_nonneg hm (div_nonneg hz (normSq_nonneg _))

theorem Lf_upper {C : ℝ} (hland : ∀ t : ℝ, ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤ C * Real.log (|t| + 3))
    {t σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 11 / 10) :
    (Lf (σ + t * I)).re ≤ C * Real.log (|t| + 3)
      - (∑ u ∈ zball (ctr t), (mult u : ℂ) / ((σ + t * I : ℂ) - u)).re
      + (1 / ((σ + t * I : ℂ) - 1)).re := by
  set s : ℂ := σ + t * I
  have hs : ‖s - ctr t‖ ≤ 1 / 2 := by
    have : s - ctr t = ((σ - 6 / 5 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s, ctr]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hZs : Z s ≠ 0 := fun h => by
    have := Z_re_lt_one h; simp [s] at this; linarith
  have h := hland t s hs hZs
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [sub_re] at h2
  have h3 := neg_abs_le ((deriv Z s / Z s).re - (∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)).re)
  unfold Lf
  rw [add_re, neg_div, neg_re]
  linarith

theorem re_sum_ge {F : Finset ℂ} {s ρ : ℂ} (hρ : ρ ∈ F) (hre : ∀ u ∈ F, u.re ≤ s.re) :
    (((mult ρ : ℝ) : ℂ) / (s - ρ)).re ≤ (∑ u ∈ F, (mult u : ℂ) / (s - u)).re := by
  rw [re_sum]
  have := Finset.single_le_sum (f := fun u => ((mult u : ℂ) / (s - u)).re)
    (fun u hu => by
      have := re_div_nonneg (m := (mult u : ℝ)) (z := s - u) (Nat.cast_nonneg _)
        (by rw [sub_re]; linarith [hre u hu])
      simpa using this) hρ
  simpa using this

set_option maxHeartbeats 1000000 in
theorem zero_free' : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, Z ρ = 0 →
    ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨C, hC, hland⟩ := landau
  obtain ⟨η0, hη0, hlow⟩ := zero_free_low
  set K := 3 * C * Real.log 3 + 6 * C + 5 with hK
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK5 : 5 ≤ K := by
    have : 0 ≤ 3 * C * Real.log 3 + 6 * C := by positivity
    linarith
  refine ⟨min (7 / (200 * K)) (min (7 / 20) η0), by positivity, fun ρ hρ => ?_⟩
  set β := ρ.re
  set γ := ρ.im
  set L := Real.log (|γ| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg γ]
  have hβ1 : β < 1 := Z_re_lt_one hρ
  have hcL : ∀ c' : ℝ, 0 ≤ c' → c' / L ≤ c' := fun c' hc' => div_le_self hc' hL
  have hmin1 := min_le_left (7 / (200 * K)) (min (7 / 20) η0)
  have hmin2 := (min_le_right (7 / (200 * K)) (min (7 / 20) η0)).trans (min_le_left _ _)
  have hmin3 := (min_le_right (7 / (200 * K)) (min (7 / 20) η0)).trans (min_le_right _ _)
  set c := min (7 / (200 * K)) (min (7 / 20) η0)
  have hc0 : 0 ≤ c := by positivity
  have hcLc : c / L ≤ c := hcL c hc0
  by_cases hsmall : β < 13 / 20
  · linarith
  by_cases hlow' : |γ| ≤ 1
  · have := hlow ρ hρ hlow'; linarith
  push Not at hsmall hlow'
  -- main case
  set δ := 1 / (8 * K * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 40 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 11 / 10 := by linarith
  have h341 := three_four_one (σ := σ) (γ := γ) hσ1
  -- bound at σ
  have b0 : (Lf ((σ : ℂ) + (0 : ℝ) * I)).re ≤ C * Real.log 3 + 1 / δ := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := 0) hσ1 hσ2
    have hsum : 0 ≤ (∑ u ∈ zball (ctr 0), (mult u : ℂ) / (((σ : ℂ) + (0 : ℝ) * I) - u)).re := by
      rw [re_sum]
      refine Finset.sum_nonneg fun u hu => re_div_nonneg (Nat.cast_nonneg _) ?_
      have := Z_re_lt_one (mem_zball.1 hu).1
      simp; linarith
    have hpole : (1 / (((σ : ℂ) + (0 : ℝ) * I) - 1)).re = 1 / δ := by
      have : ((σ : ℂ) + (0 : ℝ) * I) - 1 = ((δ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [σ]
      rw [this]; simp
    simp only [abs_zero, zero_add] at h
    linarith
  -- bound at σ + iγ
  have b1 : (Lf ((σ : ℂ) + γ * I)).re ≤ C * L - 1 / (σ - β) + 1 := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := γ) hσ1 hσ2
    have hρF : ρ ∈ zball (ctr γ) := by
      rw [mem_zball]
      refine ⟨hρ, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have : ρ - ctr γ = ((β - 6 / 5 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ctr, β, γ]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hge := re_sum_ge (s := (σ : ℂ) + γ * I) hρF (fun u hu => by
      have := Z_re_lt_one (mem_zball.1 hu).1
      simp; linarith)
    have hval : (((mult ρ : ℝ) : ℂ) / (((σ : ℂ) + γ * I) - ρ)).re = mult ρ / (σ - β) := by
      have : ((σ : ℂ) + γ * I) - ρ = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [β, γ]
      rw [this, ← ofReal_div, ofReal_re]
    have hm1 : (1 : ℝ) ≤ mult ρ := by exact_mod_cast mult_pos hρ
    have hσβ : 0 < σ - β := by linarith
    have hm : 1 / (σ - β) ≤ mult ρ / (σ - β) := by gcongr
    have hpole : (1 / (((σ : ℂ) + γ * I) - 1)).re ≤ 1 := by
      have : ((σ : ℂ) + γ * I) - 1 = δ + γ * I := by simp [σ]; ring
      rw [this, one_div, inv_re, normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      rw [div_le_one (by nlinarith)]
      have : 1 ≤ γ * γ := by nlinarith [abs_mul_abs_self γ]
      nlinarith
    push_cast at hge hval
    linarith
  -- bound at σ + 2iγ
  have b2 : (Lf ((σ : ℂ) + 2 * γ * I)).re ≤ 2 * C * L + 1 := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := 2 * γ) hσ1 hσ2
    have hsum : 0 ≤ (∑ u ∈ zball (ctr (2 * γ)), (mult u : ℂ) /
        (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - u)).re := by
      rw [re_sum]
      refine Finset.sum_nonneg fun u hu => re_div_nonneg (Nat.cast_nonneg _) ?_
      have := Z_re_lt_one (mem_zball.1 hu).1
      simp; linarith
    have hpole : (1 / (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1)).re ≤ 1 := by
      have : ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1 = δ + ((2 * γ : ℝ) : ℂ) * I := by
        simp [σ]; ring
      rw [this, one_div, inv_re, normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      rw [div_le_one (by nlinarith)]
      have : 1 ≤ γ * γ := by nlinarith [abs_mul_abs_self γ]
      nlinarith
    have hlog : Real.log (|2 * γ| + 3) ≤ 2 * L := by
      rw [hLdef, ← Real.log_rpow (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [show ((|γ| + 3) ^ (2 : ℝ)) = (|γ| + 3) * (|γ| + 3) by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add (by positivity)]; simp]
      rw [abs_mul]; norm_num; nlinarith [abs_nonneg γ]
    have : (((2 * γ : ℝ) : ℂ)) = 2 * (γ : ℂ) := by push_cast; ring
    rw [this] at h hsum hpole
    have hC2 := mul_le_mul_of_nonneg_left hlog hC.le
    linarith
  -- combine
  have hcomb : 0 ≤ 3 * (C * Real.log 3 + 1 / δ) + 4 * (C * L - 1 / (σ - β) + 1) +
      (2 * C * L + 1) := by
    have e : (3 * Lf σ + 4 * Lf (σ + γ * I) + Lf (σ + 2 * γ * I)).re =
        3 * (Lf ((σ : ℂ) + (0 : ℝ) * I)).re + 4 * (Lf ((σ : ℂ) + γ * I)).re +
          (Lf ((σ : ℂ) + 2 * γ * I)).re := by
      simp
    linarith
  have hσβ : 0 < σ - β := by linarith
  have h4 : 4 / (σ - β) ≤ 25 * K * L := by
    have e1 : 1 / δ = 8 * K * L := by rw [hδ]; field_simp
    have e2 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    have : 3 * (C * Real.log 3) + 4 * (C * L) + 4 + 2 * C * L + 1 ≤ K * L := by
      have hh := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 3 * C * Real.log 3)
      rw [hK]; nlinarith
    linarith
  have h5 : 4 / (25 * K * L) ≤ σ - β := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hσβ] at h4
    linarith
  have h6 : c / L ≤ 7 / (200 * K * L) := by
    rw [show 7 / (200 * K * L) = 7 / (200 * K) / L by field_simp]
    gcongr
  have h7 : σ = 1 + 1 / (8 * K * L) := rfl
  have h8 : 4 / (25 * K * L) - 1 / (8 * K * L) = 7 / (200 * K * L) := by field_simp; ring
  linarith

/-! ### Total zero count -/

theorem zset_finite (σ T : ℝ) : {s : ℂ | Z s = 0 ∧ σ ≤ s.re ∧ |s.im| ≤ T}.Finite := by
  have hK : IsCompact ((Icc σ 1) ×ℂ (Icc (-T) T)) := isCompact_Icc.reProdIm isCompact_Icc
  apply (Z_zeros_finite hK).subset
  intro s ⟨hz, hσ, hT⟩
  refine ⟨hz, ?_⟩
  rw [mem_reProdIm]
  exact ⟨⟨hσ, (Z_re_lt_one hz).le⟩, abs_le.1 hT⟩

/-- Zeros of `Z` with `Re ≥ σ` and `|Im| ≤ T`. -/
def zbox (σ T : ℝ) : Finset ℂ := (zset_finite σ T).toFinset

theorem mem_zbox {σ T : ℝ} {s : ℂ} : s ∈ zbox σ T ↔ Z s = 0 ∧ σ ≤ s.re ∧ |s.im| ≤ T := by
  simp [zbox]

/-- Number of zeros (with multiplicity) with `Re ≥ σ`, `|Im| ≤ T`. -/
def Ncount (σ T : ℝ) : ℝ := ∑ ρ ∈ zbox σ T, (mult ρ : ℝ)

theorem sum_biUnion_le' {ι : Type*} [DecidableEq ι] (K : Finset ι) (t : ι → Finset ℂ)
    (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ K.biUnion t, f x ≤ ∑ k ∈ K, ∑ x ∈ t k, f x := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert a K haK ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert haK]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := K.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ K.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

theorem count_total' : ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → Ncount (7 / 10) T ≤ C * T ^ 2 := by
  obtain ⟨C, hC, hland⟩ := landau
  refine ⟨30 * C, fun T hT => ?_⟩
  set N : ℕ := ⌈5 * T⌉₊ + 1
  set K : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  have hsub : zbox (7 / 10) T ⊆ K.biUnion (fun k => zball (ctr (k / 5))) := by
    intro ρ hρ
    rw [mem_zbox] at hρ
    obtain ⟨hz, hre, him⟩ := hρ
    rw [Finset.mem_biUnion]
    refine ⟨round (5 * ρ.im), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 := abs_sub_round (5 * ρ.im)
      have h2 : (5 * ρ.im) ≤ 5 * T := by linarith [le_abs_self ρ.im]
      have h3 : -(5 * T) ≤ 5 * ρ.im := by linarith [neg_abs_le ρ.im]
      have h4 : 5 * T ≤ (⌈5 * T⌉₊ : ℝ) := Nat.le_ceil _
      rw [abs_le] at h1
      constructor
      · have : (-(N : ℤ) : ℝ) ≤ (round (5 * ρ.im) : ℝ) := by push_cast [N]; linarith
        exact_mod_cast this
      · have : (round (5 * ρ.im) : ℝ) ≤ (N : ℤ) := by push_cast [N]; linarith
        exact_mod_cast this
    · rw [mem_zball]
      refine ⟨hz, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have h1 := abs_sub_round (5 * ρ.im)
      have hβ := Z_re_lt_one hz
      set k := round (5 * ρ.im)
      have hk : |ρ.im - (k : ℝ) / 5| ≤ 1 / 10 := by
        have : ρ.im - (k : ℝ) / 5 = (5 * ρ.im - k) / 5 := by ring
        rw [this, abs_div]; norm_num; linarith
      have hn : ‖ρ - ctr ((k : ℝ) / 5)‖ ^ 2 ≤ (11 / 20) ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, sub_im, ctr_re, ctr_im]
        have h5 : (ρ.im - (k : ℝ) / 5) ^ 2 ≤ (1 / 10) ^ 2 := by
          exact sq_le_sq' (by linarith [(abs_le.1 hk).1]) (abs_le.1 hk).2
        nlinarith
      have : ‖ρ - ctr ((k : ℝ) / 5)‖ ≤ 11 / 20 := by
        nlinarith [norm_nonneg (ρ - ctr ((k : ℝ) / 5))]
      simpa using this
  have hL : ∀ k ∈ K, Real.log (|(k : ℝ) / 5| + 3) ≤ T + 3 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : |(k : ℝ)| ≤ N := by
      rw [abs_le]; constructor <;> [exact_mod_cast hk.1; exact_mod_cast hk.2]
    have hN : (N : ℝ) ≤ 5 * T + 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 5 * T)
      push_cast [N]; linarith
    have : |(k : ℝ) / 5| + 3 ≤ T + 4 := by
      rw [abs_div]; norm_num; linarith
    calc Real.log (|(k : ℝ) / 5| + 3) ≤ (|(k : ℝ) / 5| + 3) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ T + 3 := by linarith
  have hcard : (K.card : ℝ) ≤ 10 * T + 5 := by
    have : K.card = 2 * N + 1 := by
      simp only [K, Int.card_Icc]; omega
    rw [this]; push_cast
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 5 * T)
    simp only [N]; push_cast; linarith
  calc Ncount (7 / 10) T ≤ ∑ ρ ∈ K.biUnion (fun k => zball (ctr (k / 5))), (mult ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ ∑ k ∈ K, ∑ ρ ∈ zball (ctr (k / 5)), (mult ρ : ℝ) :=
        sum_biUnion_le' K _ _ (fun _ => Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ K, C * (T + 3) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := (hland ((k : ℝ) / 5)).1
        push_cast at h ⊢
        exact h.trans (mul_le_mul_of_nonneg_left (hL k hk) hC.le)
    _ = K.card * (C * (T + 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 * T + 5) * (C * (T + 3)) := by gcongr
    _ ≤ 30 * C * T ^ 2 := by
        have : (10 * T + 5) * (T + 3) ≤ 30 * T ^ 2 := by nlinarith
        nlinarith


/-! ## Rectangle integrals -/
/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-! ### General rectangles -/

/-- `z` lies on the boundary of `[x0,x1] × [y0,y1]`. -/
def OnBdry (z : ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  (z.re ∈ [[x0, x1]] ∧ (z.im = y0 ∨ z.im = y1)) ∨ (z.im ∈ [[y0, y1]] ∧ (z.re = x0 ∨ z.re = x1))

theorem RIable_of_bdry {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ∀ z, OnBdry z x0 x1 y0 y1 → ContinuousAt f z) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;> intro t ht <;>
    apply ContinuousAt.continuousWithinAt <;> apply ContinuousAt.comp _ (by fun_prop) <;>
    apply hf <;> simp [OnBdry, ht]

theorem RI_congr_bdry {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (h : ∀ z, OnBdry z x0 x1 y0 y1 → f z = g z) : RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∫ x : ℝ in x0..x1, f (x + y0 * I) = ∫ x : ℝ in x0..x1, g (x + y0 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e2 : ∫ x : ℝ in x0..x1, f (x + y1 * I) = ∫ x : ℝ in x0..x1, g (x + y1 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e3 : ∫ y : ℝ in y0..y1, f (x1 + y * I) = ∫ y : ℝ in y0..y1, g (x1 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e4 : ∫ y : ℝ in y0..y1, f (x0 + y * I) = ∫ y : ℝ in y0..y1, g (x0 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  rw [e1, e2, e3, e4]

theorem RI_splitY {f : ℂ → ℂ} {x0 x1 y0 m y1 : ℝ}
    (h1 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 m)
    (h2 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume m y1)
    (h3 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 m)
    (h4 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume m y1) :
    RI f x0 x1 y0 y1 = RI f x0 x1 y0 m + RI f x0 x1 m y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_translate (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) (u : ℂ) :
    RI f x0 x1 y0 y1 =
      RI (fun z => f (z + u)) (x0 - u.re) (x1 - u.re) (y0 - u.im) (y1 - u.im) := by
  unfold RI
  have hx : ∀ c : ℝ, (∫ x : ℝ in (x0 - u.re)..(x1 - u.re), f (x + (c - u.im) * I + u)) =
      ∫ x : ℝ in x0..x1, f (x + c * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => f (x + (c - u.im) * I + u)) u.re]
    congr 1; funext x
    congr 1
    apply Complex.ext <;> simp
  have hy : ∀ c : ℝ, (∫ y : ℝ in (y0 - u.im)..(y1 - u.im), f ((c - u.re : ℝ) + y * I + u)) =
      ∫ y : ℝ in y0..y1, f (c + y * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => f ((c - u.re : ℝ) + y * I + u)) u.im]
    congr 1; funext y
    congr 1
    apply Complex.ext <;> simp
  have hx' := hx y0
  have hx'' := hx y1
  have hy' := hy x0
  have hy'' := hy x1
  push_cast at hx' hx'' hy' hy'' ⊢
  rw [hx', hx'', hy', hy'']

theorem inv_contAt {z : ℂ} (h : z ≠ 0) : ContinuousAt (fun z : ℂ => z⁻¹) z :=
  continuousAt_inv₀ h

theorem RI_inv_gen {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    RI (fun z => z⁻¹) (-a) c (-b) d = 2 * Real.pi * I := by
  set e := min (min a c) (min b d) with he
  have he0 : 0 < e := lt_min (lt_min ha hc) (lt_min hb hd)
  have hea : e ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hec : e ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have heb : e ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : ∀ {p q r s : ℝ}, (0 ∉ [[p, q]] ×ℂ [[r, s]]) →
      RI (fun z => z⁻¹) p q r s = 0 := by
    intro p q r s h0
    apply RI_eq_zero
    intro z hz
    exact (differentiableAt_inv (fun h => h0 (h ▸ hz))).differentiableWithinAt
  have hH : ∀ y : ℝ, y ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun y hy p q => ii_inv_horiz hy p q
  have hV : ∀ x : ℝ, x ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun y : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun x hx p q => ii_inv_vert hx p q
  have hb0 : (-b) ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  have he0' : e ≠ 0 := he0.ne'
  have hme0 : (-e) ≠ 0 := by linarith
  rw [RI_split (m := -e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_split (x0 := -e) (m := e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_splitY (m := -e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _) (hV _ hme0 _ _),
    RI_splitY (y0 := -e) (m := e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _)
      (hV _ hme0 _ _),
    RI_inv_sym he0 he0]
  have z1 : RI (fun z => z⁻¹) (-a) (-e) (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -a ≤ -e)] at h; linarith)
  have z2 : RI (fun z => z⁻¹) e c (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hec] at h; linarith)
  have z3 : RI (fun z => z⁻¹) (-e) e (-b) (-e) = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -b ≤ -e)] at h; linarith)
  have z4 : RI (fun z => z⁻¹) (-e) e e d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hed] at h; linarith)
  rw [z1, z2, z3, z4]
  ring

theorem RI_pole_gen {H : ℂ → ℂ} {V : Set ℂ} {x0 x1 y0 y1 : ℝ} {u : ℂ}
    (hx0 : x0 < u.re) (hx1 : u.re < x1) (hy0 : y0 < u.im) (hy1 : u.im < y1)
    (hV : IsOpen V) (hR : [[x0, x1]] ×ℂ [[y0, y1]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / (z - u)) x0 x1 y0 y1 = 2 * Real.pi * I * H u := by
  have huV : u ∈ V := hR (by
    rw [mem_reProdIm]
    exact ⟨mem_uIcc.2 (Or.inl ⟨hx0.le, hx1.le⟩), mem_uIcc.2 (Or.inl ⟨hy0.le, hy1.le⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H u) V :=
    (differentiableOn_dslope (hV.mem_nhds huV)).2 hH
  have hne : ∀ z, OnBdry z x0 x1 y0 y1 → z ≠ u := by
    intro z hz hzu
    subst hzu
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith
  have hcongr : RI (fun z => H z / (z - u)) x0 x1 y0 y1 =
      RI (fun z => dslope H u z + H u * (z - u)⁻¹) x0 x1 y0 y1 := by
    apply RI_congr_bdry
    intro z hz
    have h1 : z - u ≠ 0 := sub_ne_zero.2 (hne z hz)
    rw [dslope_of_ne _ (hne z hz), slope_def_field]
    field_simp
    ring
  have hR1 : RIable (dslope H u) x0 x1 y0 y1 := RIable_of_bdry fun z hz => by
    have : z ∈ V := hR (by
      rw [mem_reProdIm]
      rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc])
    exact (hg.differentiableAt (hV.mem_nhds this)).continuousAt
  have hR2 : RIable (fun z => H u * (z - u)⁻¹) x0 x1 y0 y1 := RIable_of_bdry fun z hz =>
    (continuousAt_const.mul ((continuous_id.sub continuous_const).continuousAt.inv₀
      (sub_ne_zero.2 (hne z hz))))
  rw [hcongr, RI_add hR1 hR2, RI_eq_zero (hg.mono hR), RI_const_mul, zero_add]
  rw [RI_translate (fun z => (z - u)⁻¹) x0 x1 y0 y1 u]
  simp only [add_sub_cancel_right]
  have := RI_inv_gen (a := u.re - x0) (b := u.im - y0) (c := x1 - u.re) (d := y1 - u.im)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [neg_sub, neg_sub] at this
  rw [this]
  ring

/-! ## Shared definitions for the explicit formula -/

/-- `log⁺`. -/
def lp (y : ℝ) : ℝ := max (Real.log y) 0

/-- Trapezoid-in-log weight supported on `(x, x(1+δ)^4)`. -/
def gw (x δ u : ℝ) : ℝ :=
  lp (x * (1 + δ) ^ 4 / u) - lp (x * (1 + δ) ^ 3 / u) - lp (x * (1 + δ) / u) + lp (x / u)

/-- The Mellin transform of `gw`: `(x₃^s - x₂^s - x₁^s + x₀^s)/s²`. -/
def Wk (x δ : ℝ) (s : ℂ) : ℂ :=
  (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s - ((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s -
    ((x * (1 + δ) : ℝ) : ℂ) ^ s + ((x : ℝ) : ℂ) ^ s) / s ^ 2

/-- Normalised Gamma-type weight `Λ(n)/n · (η log n)^k e^{-η log n} / k!`. -/
def wt (η : ℝ) (k n : ℕ) : ℂ :=
  (((ArithmeticFunction.vonMangoldt n : ℝ) / n * (η * Real.log n) ^ k *
    Real.exp (-(η * Real.log n)) / (k.factorial : ℝ) : ℝ) : ℂ)



-- ===== from HT.lean =====


namespace HT

open Polynomial

/-! ### Node lemma -/

lemma node_exists (S : Finset ℂ) (a : ℂ → ℝ) (hn : 1 ≤ S.card) :
    ∃ k : ℕ, k ≤ S.card ∧
      (S.card.factorial : ℝ) / (4 * S.card) ^ S.card ≤
        ∏ z ∈ S, |(1 / 2 + (k : ℝ) / (2 * S.card)) - a z| := by
  set n := S.card with hn_def
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := 1 / (2 * n) with hh
  have hpos : 0 < h := by positivity
  set P : ℝ[X] := ∏ z ∈ S, (C h * X + C (1 / 2 - a z)) with hPdef
  have hP : ∀ x : ℝ, P.eval x = ∏ z ∈ S, (h * x + (1 / 2 - a z)) := by
    intro x; simp [P, eval_prod]
  have hdeg : P.natDegree = n := by
    rw [hPdef, natDegree_prod _ _ (fun i _ => ?_)]
    · rw [Finset.sum_congr rfl (fun i _ => natDegree_linear (b := 1 / 2 - a i) hpos.ne')]
      simp [n]
    · intro h0
      have := natDegree_linear (b := 1 / 2 - a i) hpos.ne'
      rw [h0] at this; simp at this
  have hlead : P.leadingCoeff = h ^ n := by
    rw [hPdef, leadingCoeff_prod,
      Finset.prod_congr rfl (fun i _ => leadingCoeff_linear (b := 1 / 2 - a i) hpos.ne'),
      Finset.prod_const]
  have key := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) 0
  rw [hdeg, fwdDiff_iter_eq_sum_shift, hlead] at key
  simp only [Pi.smul_apply, zero_add, smul_eq_mul, zsmul_eq_mul, Pi.natCast_apply] at key
  by_contra hcon
  push Not at hcon
  set M : ℝ := (n.factorial : ℝ) / (4 * n) ^ n with hM
  have hbound : ∀ k ∈ Finset.range (n + 1), |(((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) : ℤ) : ℝ) *
      P.eval (k • (1 : ℝ))| < (n.choose k : ℝ) * M := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
    rw [abs_mul]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    refine mul_lt_mul_of_pos_left ?_ hc
    rw [hP, Finset.abs_prod, nsmul_eq_mul, mul_one]
    convert hcon k hkn using 2 with z hz
    rw [hh]; ring_nf
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ hbound
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum
  rw [← Finset.sum_mul] at h2
  have hch : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hch] at h2
  have : ∑ x ∈ Finset.range (n + 1), (((-1 : ℤ) ^ (n - x) * (n.choose x : ℤ) : ℤ) : ℝ) *
      P.eval (x • (1 : ℝ)) = h ^ n * (n.factorial : ℝ) := by
    exact_mod_cast key
  rw [this, abs_of_pos (by positivity)] at h2
  have e : (2 : ℝ) ^ n * M = h ^ n * n.factorial := by
    have h2n : (2 : ℝ) * n ≠ 0 := by positivity
    rw [hM, hh, show (4 : ℝ) * n = 2 * (2 * n) by ring, mul_pow, div_pow, one_pow]
    field_simp
  linarith

lemma fact_bound (n : ℕ) : (1 / 11 : ℝ) ^ n ≤ (n.factorial : ℝ) / (4 * n) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hnp.le n
  have he : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ hf, he] at h1
  rw [le_div_iff₀ (by positivity), mul_pow, ← mul_assoc, ← mul_pow]
  calc (1 / 11 * 4 : ℝ) ^ n * (n : ℝ) ^ n ≤ (1 / 11 * 4) ^ n * (Real.exp 1 ^ n * n.factorial) := by
        gcongr
    _ = ((1 / 11 * 4) * Real.exp 1) ^ n * n.factorial := by ring
    _ ≤ 1 ^ n * n.factorial := by
        gcongr
        linarith
    _ = n.factorial := by simp

/-! ### Coefficient bound -/

lemma sum_coeff_X_mul (P : ℂ[X]) (K : ℕ) :
    ∑ m ∈ Finset.range K, ‖(X * P).coeff m‖ ≤ ∑ m ∈ Finset.range K, ‖P.coeff m‖ := by
  cases K with
  | zero => simp
  | succ K =>
    have h := Finset.sum_range_succ' (fun m => ‖(X * P).coeff m‖) K
    rw [h]
    simp only [coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul, norm_zero, add_zero]
    rw [Finset.sum_range_succ]
    linarith [norm_nonneg (P.coeff K)]

lemma l1_prod (S : Finset ℂ) (hS : ∀ y ∈ S, ‖y‖ ≤ 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, ‖(∏ y ∈ S, (X - C y)).coeff m‖ ≤ 2 ^ S.card := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    rcases K with _ | K
    · simp
    · rw [Finset.sum_range_succ']; simp [coeff_one]
  | insert y S hy ih =>
    rw [Finset.prod_insert hy, Finset.card_insert_of_notMem hy, pow_succ]
    have ih' := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    have hy1 : ‖y‖ ≤ 1 := hS y (Finset.mem_insert_self y S)
    set P := ∏ y ∈ S, (X - C y)
    have e : ∀ m, ((X - C y) * P).coeff m = (X * P).coeff m - y * P.coeff m := by
      intro m; rw [sub_mul, coeff_sub, coeff_C_mul]
    have hP0 : 0 ≤ ∑ m ∈ Finset.range K, ‖P.coeff m‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ∑ m ∈ Finset.range K, ‖((X - C y) * P).coeff m‖
        ≤ ∑ m ∈ Finset.range K, (‖(X * P).coeff m‖ + ‖y‖ * ‖P.coeff m‖) := by
          gcongr with m
          rw [e, ← norm_mul]; exact norm_sub_le _ _
      _ = ∑ m ∈ Finset.range K, ‖(X * P).coeff m‖ +
            ‖y‖ * ∑ m ∈ Finset.range K, ‖P.coeff m‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range K, ‖P.coeff m‖ + 1 * ∑ m ∈ Finset.range K, ‖P.coeff m‖ := by
          exact add_le_add (sum_coeff_X_mul P K) (mul_le_mul_of_nonneg_right hy1 hP0)
      _ ≤ 2 ^ S.card * 2 := by linarith [ih' K]

lemma eval_div_identity (F : ℂ[X]) (n : ℕ) (hF : F.natDegree < n + 1) (z w : ℂ)
    (hz : F.eval z = 0) :
    F.eval w = (w - z) *
      ∑ m ∈ Finset.range (n + 1), F.coeff m * ∑ l ∈ Finset.range m, z ^ l * w ^ (m - 1 - l) := by
  have h1 := eval_eq_sum_range' hF w
  have h2 := eval_eq_sum_range' hF z
  rw [Finset.mul_sum]
  have : F.eval w = F.eval w - F.eval z := by rw [hz, sub_zero]
  rw [this, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm, (Commute.all z w).mul_neg_geom_sum₂ m]; ring

/-! ### The circle integral -/

def gz (N : ℕ) (z w : ℂ) : ℂ := z ^ (N + 1) * ((w ^ (N + 1))⁻¹ * (w - z)⁻¹)

lemma gz_decomp_aux (M : ℕ) (z w : ℂ) (hw : w ≠ 0) (hwz : w - z ≠ 0) :
    z ^ M * ((w ^ M)⁻¹ * (w - z)⁻¹) =
      (w - z)⁻¹ - ∑ j ∈ Finset.range M, z ^ j * (w ^ (j + 1))⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    field_simp
    ring

lemma gz_decomp (N : ℕ) (z w : ℂ) (hw : w ≠ 0) (hwz : w - z ≠ 0) :
    gz N z w = (w - z)⁻¹ - ∑ j ∈ Finset.range (N + 1), z ^ j * (w - 0) ^ (-(j : ℤ) - 1) := by
  rw [gz, gz_decomp_aux _ _ _ hw hwz]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_zero, show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

lemma gz_continuousOn (N : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) (hzr : ‖z‖ ≠ r) :
    ContinuousOn (gz N z) (sphere 0 r) := by
  have hne0 : ∀ w ∈ sphere (0 : ℂ) r, w ^ (N + 1) ≠ 0 := by
    intro w hw
    have : ‖w‖ = r := by simpa using hw
    refine pow_ne_zero _ ?_
    rintro rfl; simp at this; linarith
  have hnez : ∀ w ∈ sphere (0 : ℂ) r, w - z ≠ 0 := by
    intro w hw h
    have : ‖w‖ = r := by simpa using hw
    rw [sub_eq_zero] at h; subst h; exact hzr this
  unfold gz
  exact continuousOn_const.mul (((continuousOn_id.pow _).inv₀ hne0).mul
    ((continuousOn_id.sub continuousOn_const).inv₀ hnez))

lemma integral_zpow_center (r : ℝ) (hr : 0 < r) (j : ℕ) :
    (∮ w in C(0, r), (w - 0) ^ (-(j : ℤ) - 1)) = if j = 0 then 2 * Real.pi * I else 0 := by
  split_ifs with hj
  · subst hj
    simp only [Nat.cast_zero, neg_zero, zero_sub, zpow_neg_one]
    exact circleIntegral.integral_sub_center_inv 0 hr.ne'
  · exact circleIntegral.integral_sub_zpow_of_ne (by omega) _ _ _

lemma integral_inv_sub (z : ℂ) {r : ℝ} (hr : 0 < r) (hzr : ‖z‖ ≠ r) :
    (∮ w in C(0, r), (w - z)⁻¹) = if ‖z‖ < r then 2 * Real.pi * I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h)
  · have h' : r < ‖z‖ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hzr)
    refine DiffContOnCl.circleIntegral_eq_zero hr.le ?_
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 r) ?_ subset_rfl
    refine (differentiableOn_id.sub_const z).inv fun w hw h0 => ?_
    have h0' : w = z := by simpa [sub_eq_zero] using h0
    have : ‖w‖ ≤ r := by simpa using hw
    rw [h0'] at this; linarith

lemma zpow_contOn (z : ℂ) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ContinuousOn (fun w : ℂ => z ^ j * (w - 0) ^ (-(j : ℤ) - 1)) (sphere 0 r) := by
  refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _ ?_)
  intro w hw; left
  have : ‖w‖ = r := by simpa using hw
  intro h
  have hw0 : w = 0 := by simpa using h
  subst hw0; simp at this; linarith

lemma integral_gz (N : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) (hzr : ‖z‖ ≠ r) :
    (∮ w in C(0, r), gz N z w) = 2 * Real.pi * I * ((if ‖z‖ < r then 1 else 0) - 1) := by
  have hcongr : EqOn (gz N z) (fun w => (w - z)⁻¹ -
      ∑ j ∈ Finset.range (N + 1), z ^ j * (w - 0) ^ (-(j : ℤ) - 1)) (sphere 0 r) := by
    intro w hw
    have hw' : ‖w‖ = r := by simpa using hw
    apply gz_decomp
    · rintro rfl; simp at hw'; linarith
    · intro h; rw [sub_eq_zero] at h; subst h; exact hzr hw'
  rw [circleIntegral.integral_congr hr.le hcongr]
  have hint1 : CircleIntegrable (fun w => (w - z)⁻¹) 0 r := by
    rw [circleIntegrable_sub_inv_iff]; right
    rw [abs_of_pos hr]; simpa using hzr
  have hint2 : ∀ j ∈ Finset.range (N + 1),
      CircleIntegrable (fun w => z ^ j * (w - 0) ^ (-(j : ℤ) - 1)) 0 r :=
    fun j _ => ContinuousOn.circleIntegrable hr.le (zpow_contOn z hr j)
  have hint3 : CircleIntegrable (fun w => ∑ j ∈ Finset.range (N + 1),
      z ^ j * (w - 0) ^ (-(j : ℤ) - 1)) 0 r :=
    ContinuousOn.circleIntegrable hr.le
      (continuousOn_finsetSum _ fun j _ => zpow_contOn z hr j)
  rw [circleIntegral.integral_sub hint1 hint3, circleIntegral.integral_fun_sum hint2,
    integral_inv_sub z hr hzr]
  simp only [circleIntegral.integral_const_mul, integral_zpow_center r hr]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, mul_zero, Finset.sum_const_zero, zero_add,
    if_true, pow_zero, one_mul]
  split_ifs <;> ring

/-! ### Assembly -/

lemma prod_bound_sphere (S : Finset ℂ) {r : ℝ} (w : ℂ) (hw : ‖w‖ = r) :
    ∏ z ∈ S, |r - ‖z‖| ≤ ‖∏ z ∈ S, (w - z)‖ := by
  rw [norm_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun z _ => ?_
  rw [← hw]; exact abs_norm_sub_norm_le w z

lemma sum_swap (S : Finset ℂ) (b : ℂ → ℝ) (N n : ℕ) (f : ℕ → ℂ) (w : ℂ) :
    ∑ z ∈ S, (b z : ℂ) * z ^ (N + 1) *
        ∑ m ∈ Finset.range (n + 1), f m * ∑ l ∈ Finset.range m, z ^ l * w ^ (m - 1 - l) =
      ∑ m ∈ Finset.range (n + 1), f m * ∑ l ∈ Finset.range m,
        w ^ (m - 1 - l) * ∑ z ∈ S, (b z : ℂ) * z ^ (N + 1 + l) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => ?_
  ring

lemma H_bound (n : ℕ) (f : ℕ → ℂ) (w : ℂ) (hw : ‖w‖ ≤ 1) (s : ℕ → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hs : ∀ l < n, ‖s l‖ ≤ E) (hf : ∑ m ∈ Finset.range (n + 1), ‖f m‖ ≤ 2 ^ n) :
    ‖∑ m ∈ Finset.range (n + 1), f m * ∑ l ∈ Finset.range m, w ^ (m - 1 - l) * s l‖ ≤
      n * 2 ^ n * E := by
  have hin : ∀ m ∈ Finset.range (n + 1),
      ‖f m * ∑ l ∈ Finset.range m, w ^ (m - 1 - l) * s l‖ ≤ ‖f m‖ * (n * E) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ l ∈ Finset.range m, w ^ (m - 1 - l) * s l‖
        ≤ ∑ l ∈ Finset.range m, ‖w ^ (m - 1 - l) * s l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range m, E := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l < n := lt_of_lt_of_le (Finset.mem_range.mp hl) hmn
          rw [norm_mul, norm_pow]
          calc ‖w‖ ^ (m - 1 - l) * ‖s l‖ ≤ 1 * E := by
                gcongr
                · exact pow_le_one₀ (norm_nonneg _) hw
                · exact hs l hl'
            _ = E := one_mul E
      _ = m * E := by simp
      _ ≤ n * E := by gcongr
  calc _ ≤ ∑ m ∈ Finset.range (n + 1), ‖f m * ∑ l ∈ Finset.range m, w ^ (m - 1 - l) * s l‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), ‖f m‖ * (n * E) := Finset.sum_le_sum hin
    _ = (∑ m ∈ Finset.range (n + 1), ‖f m‖) * (n * E) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ n * (n * E) := by gcongr
    _ = n * 2 ^ n * E := by ring

lemma G_pointwise (S : Finset ℂ) (b : ℂ → ℝ) (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hS1 : ∀ z ∈ S, ‖z‖ ≤ 1) (hzr : ∀ z ∈ S, ‖z‖ ≠ r) (E : ℝ) (hE : 0 ≤ E)
    (hs : ∀ l < S.card, ‖∑ z ∈ S, (b z : ℂ) * z ^ (N + 1 + l)‖ ≤ E)
    (hPr0 : 0 < ∏ z ∈ S, |r - ‖z‖|) (w : ℂ) (hw : ‖w‖ = r) :
    ‖∑ z ∈ S, (b z : ℂ) * gz N z w‖ ≤
      (r ^ (N + 1))⁻¹ * (∏ z ∈ S, |r - ‖z‖|)⁻¹ * (S.card * 2 ^ S.card * E) := by
  set n := S.card with hn
  set F : ℂ[X] := ∏ y ∈ S, (X - C y) with hF
  have hFdeg : F.natDegree < n + 1 := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    simp [n]
  have hFz : ∀ z ∈ S, F.eval z = 0 := by
    intro z hz
    rw [hF, eval_prod]
    exact Finset.prod_eq_zero hz (by simp)
  have hFw : F.eval w = ∏ y ∈ S, (w - y) := by rw [hF, eval_prod]; simp
  have hFn : ∏ z ∈ S, |r - ‖z‖| ≤ ‖F.eval w‖ := by rw [hFw]; exact prod_bound_sphere S w hw
  have hFw0 : F.eval w ≠ 0 := by
    intro h; rw [h, norm_zero] at hFn; linarith
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  set D : ℂ → ℂ := fun z => ∑ m ∈ Finset.range (n + 1), F.coeff m *
    ∑ l ∈ Finset.range m, z ^ l * w ^ (m - 1 - l) with hD
  have hgz : ∀ z ∈ S, (b z : ℂ) * gz N z w =
      (w ^ (N + 1))⁻¹ * (F.eval w)⁻¹ * ((b z : ℂ) * z ^ (N + 1) * D z) := by
    intro z hz
    have hwz : w - z ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; subst h; exact hzr _ hz hw
    have hid : F.eval w = (w - z) * D z := eval_div_identity F n hFdeg z w (hFz z hz)
    have hDz : D z ≠ 0 := by
      intro h; rw [h, mul_zero] at hid; exact hFw0 hid
    rw [gz, hid]
    field_simp
  rw [Finset.sum_congr rfl hgz, ← Finset.mul_sum, hD, sum_swap S b N n (fun m => F.coeff m) w]
  rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, hw]
  have hH := H_bound n (fun m => F.coeff m) w (hw.le.trans hr1)
    (fun l => ∑ z ∈ S, (b z : ℂ) * z ^ (N + 1 + l)) E hE hs (l1_prod S hS1 (n + 1))
  have hinv : ‖F.eval w‖⁻¹ ≤ (∏ z ∈ S, |r - ‖z‖|)⁻¹ := inv_anti₀ hPr0 hFn
  exact mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hH (norm_nonneg _)
    (by positivity)

lemma core (S : Finset ℂ) (b : ℂ → ℝ) (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hS1 : ∀ z ∈ S, ‖z‖ ≤ 1) (hb : ∀ z ∈ S, 1 ≤ b z) (hzr : ∀ z ∈ S, ‖z‖ ≠ r)
    (z0 : ℂ) (hz0S : z0 ∈ S) (hz0 : r < ‖z0‖) (E : ℝ)
    (hs : ∀ l < S.card, ‖∑ z ∈ S, (b z : ℂ) * z ^ (N + 1 + l)‖ ≤ E) :
    r ^ N * ∏ z ∈ S, |r - ‖z‖| ≤ S.card * 2 ^ S.card * E := by
  have hn1 : 0 < S.card := Finset.card_pos.mpr ⟨z0, hz0S⟩
  have hE : 0 ≤ E := (norm_nonneg _).trans (hs 0 hn1)
  have hPr0 : 0 < ∏ z ∈ S, |r - ‖z‖| :=
    Finset.prod_pos fun z hz => abs_pos.mpr (sub_ne_zero.mpr (hzr z hz).symm)
  set T : ℝ := ∑ z ∈ S, b z * ((if ‖z‖ < r then 1 else 0) - 1) with hT
  have hI : (∮ w in C(0, r), ∑ z ∈ S, (b z : ℂ) * gz N z w) = 2 * Real.pi * I * (T : ℂ) := by
    rw [circleIntegral.integral_fun_sum (f := fun z w => (b z : ℂ) * gz N z w) (fun z hz => ContinuousOn.circleIntegrable hr0.le
      (continuousOn_const.mul (gz_continuousOn N z hr0 (hzr z hz))))]
    simp only [circleIntegral.integral_const_mul]
    rw [hT]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [integral_gz N z hr0 (hzr z hz)]
    split_ifs <;> push_cast <;> ring
  have hTle : T ≤ -1 := by
    have hle : ∀ z ∈ S, b z * ((if ‖z‖ < r then 1 else 0) - 1) ≤ 0 := by
      intro z hz
      have := hb z hz
      split_ifs <;> nlinarith
    rw [hT, ← Finset.add_sum_erase S _ hz0S, if_neg (not_lt.mpr hz0.le)]
    have h1 := Finset.sum_nonpos (s := S.erase z0) fun z (hz : z ∈ S.erase z0) => hle z (Finset.mem_of_mem_erase hz)
    have h2 := hb z0 hz0S
    linarith
  have hnorm : ‖∮ w in C(0, r), ∑ z ∈ S, (b z : ℂ) * gz N z w‖ = 2 * Real.pi * |T| := by
    rw [hI, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  have hup := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun w => ∑ z ∈ S, (b z : ℂ) * gz N z w) (c := 0) hr0.le
    (fun w hw => G_pointwise S b N hr0 hr1 hS1 hzr E hE hs hPr0 w (by simpa using hw))
  rw [hnorm] at hup
  have hT1 : 1 ≤ |T| := by rw [abs_of_neg (by linarith)]; linarith
  have hpi := Real.pi_pos
  set Pr := ∏ z ∈ S, |r - ‖z‖|
  set K : ℝ := S.card * 2 ^ S.card * E
  have h1 : 1 ≤ r * ((r ^ (N + 1))⁻¹ * Pr⁻¹ * K) := by nlinarith
  have e : r * ((r ^ (N + 1))⁻¹ * Pr⁻¹ * K) = K / (r ^ N * Pr) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), one_mul] at h1
  exact h1

end HT

theorem turan : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℂ) (b : ℂ → ℝ) (N : ℕ), S.card ≤ N →
    (∀ z ∈ S, ‖z‖ ≤ 1) → (∀ z ∈ S, 1 ≤ b z) → (∃ z ∈ S, ‖z‖ = 1) →
    ∃ ν : ℕ, N + 1 ≤ ν ∧ ν ≤ 2 * N ∧ c ^ N ≤ ‖∑ z ∈ S, (b z : ℂ) * z ^ ν‖ := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro S b N hSN hS1 hb hex
  obtain ⟨z0, hz0S, hz0⟩ := hex
  have hn1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨z0, hz0S⟩
  obtain ⟨k, hk, hprod⟩ := HT.node_exists S (fun z => ‖z‖) hn1
  set n := S.card with hn
  set r : ℝ := 1 / 2 + (k : ℝ) / (2 * n) with hr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hr12 : 1 / 2 ≤ r := by
    have : 0 ≤ (k : ℝ) / (2 * n) := by positivity
    linarith
  have hr1 : r ≤ 1 := by
    have : (k : ℝ) / (2 * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith
    linarith
  have hPr : (1 / 11 : ℝ) ^ n ≤ ∏ z ∈ S, |r - ‖z‖| := (HT.fact_bound n).trans hprod
  have hPr0 : 0 < ∏ z ∈ S, |r - ‖z‖| := lt_of_lt_of_le (by positivity) hPr
  have hzr : ∀ z ∈ S, ‖z‖ ≠ r := by
    intro z hz h
    have := Finset.prod_eq_zero (f := fun z => |r - ‖z‖|) hz (show |r - ‖z‖| = 0 by rw [h, sub_self, abs_zero])
    linarith
  have hr1' : r < 1 := lt_of_le_of_ne hr1 (fun h => hzr z0 hz0S (hz0.trans h.symm))
  by_contra hcon
  push Not at hcon
  have hs : ∀ l < n, ‖∑ z ∈ S, (b z : ℂ) * z ^ (N + 1 + l)‖ ≤ (1 / 100 : ℝ) ^ N := by
    intro l hl
    exact (hcon (N + 1 + l) (by omega) (by omega)).le
  have hcore := HT.core S b N (by linarith) hr1 hS1 hb hzr z0 hz0S (by rw [hz0]; exact hr1') _ hs
  have h1 : (1 / 2 : ℝ) ^ N * (1 / 11) ^ n ≤ n * 2 ^ n * (1 / 100) ^ N := by
    calc (1 / 2 : ℝ) ^ N * (1 / 11) ^ n ≤ r ^ N * ∏ z ∈ S, |r - ‖z‖| := by gcongr
      _ ≤ _ := hcore
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h44 : (1 / 44 : ℝ) ^ N ≤ (1 / 44) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hSN
  have e : (1 / 11 : ℝ) ^ n = (1 / 44) ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
  have h3 : (1 / 2 : ℝ) ^ N * (1 / 44) ^ n * 4 ^ n ≤ (1 / 100) ^ N * 4 ^ n := by
    calc _ = (1 / 2 : ℝ) ^ N * (1 / 11) ^ n := by rw [e]; ring
      _ ≤ n * 2 ^ n * (1 / 100) ^ N := h1
      _ ≤ 2 ^ n * 2 ^ n * (1 / 100) ^ N := by gcongr
      _ = (1 / 100) ^ N * 4 ^ n := by rw [← mul_pow]; norm_num; ring
  have h4 : (1 / 2 : ℝ) ^ N * (1 / 44) ^ n ≤ (1 / 100) ^ N :=
    le_of_mul_le_mul_right h3 (by positivity)
  have h5 : (1 / 2 * (1 / 44) : ℝ) ^ N ≤ (1 / 100) ^ N := by
    rw [mul_pow]
    calc _ ≤ (1 / 2 : ℝ) ^ N * (1 / 44) ^ n := by gcongr
      _ ≤ _ := h4
  have hN : N ≠ 0 := by omega
  have := pow_lt_pow_left₀ (show (1 / 100 : ℝ) < 1 / 2 * (1 / 44) by norm_num) (by norm_num) hN
  linarith



-- ===== from HM.lean =====



end OMAHoheisel
