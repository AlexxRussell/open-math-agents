import HoheiselPart4

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel


set_option maxHeartbeats 1000000 in
open EB in
theorem explicit_ineq : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
    ∀ T : ℝ, 3 ≤ T → T ≤ x →
    δ * x * ((1 + δ) ^ 3 - 1) *
        (1 - ∑ ρ ∈ zbox (7 / 10) (T + 1), (mult ρ : ℝ) * x ^ (ρ.re - 1))
      - C * x * Real.log x / T - C * x * Real.log T ^ 2 / T ^ 2 - C * T ^ 3 * x ^ ((3 : ℝ) / 4) ≤
    ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n := by
  obtain ⟨CL, hCL, hland⟩ := landau
  obtain ⟨Cp, hperron⟩ := perron_trunc
  obtain ⟨Cc, hcount⟩ := count_total'
  set Cc' := max Cc 0 with hCc'
  have hCc'0 : 0 ≤ Cc' := le_max_right _ _
  set B1 := (200 / 3) * (3 * Cc' + 1) + 51 with hB1
  set B2 := 256 * CL + 53 with hB2
  set Al := 2 * CL * B1 + 1 with hAl
  set Ah := 2 * CL * B2 + 1 with hAh
  have hB1p : 0 ≤ B1 := by positivity
  have hB2p : 0 ≤ B2 := by positivity
  have hAlp : 0 ≤ Al := by positivity
  have hAhp : 0 ≤ Ah := by positivity
  refine ⟨|Cp| + 128 * Ah + 45 * Al, Real.exp 10, ?_⟩
  intro x hx δ hδ hδ' T hT hTx
  -- basic facts
  have hx2 := two_le_of_exp hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx := log_ge_ten hx
  have hlogT : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ T by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hlogT2 : Real.log (T ^ 2) = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogT4 : Real.log (T + 4) ≤ 2 * Real.log T := by
    rw [← hlogT2]; exact Real.log_le_log (by linarith) (by nlinarith)
  have hlogT5 : Real.log (T + 5) ≤ 2 * Real.log T := by
    rw [← hlogT2]; exact Real.log_le_log (by linarith) (by nlinarith)
  have hlogTT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  -- choice of σ1
  set S1 : Finset ℝ := (zbox (7 / 10) (T + 2)).image (fun u => u.re) with hS1
  obtain ⟨σ1, hσa, hσb, hσav⟩ := avoid S1 (show (18 / 25 : ℝ) < 3 / 4 by norm_num)
  set d1 := (3 / 4 - 18 / 25 : ℝ) / (2 * ((S1.card : ℝ) + 1)) with hd1
  have hd1pos : 0 < d1 := div_pos (by norm_num) (by positivity)
  have hav1 : ∀ u ∈ zbox (7 / 10) (T + 2), d1 ≤ |σ1 - u.re| :=
    fun u hu => hσav _ (Finset.mem_image_of_mem _ hu)
  have hinv1 : 1 / d1 = (200 / 3) * ((S1.card : ℝ) + 1) := by
    rw [hd1, one_div_div]; ring
  -- choice of T'
  set S2 : Finset ℝ := (G T).image (fun u => u.im) ∪ (G T).image (fun u => -u.im) with hS2
  obtain ⟨T', hT'a, hT'b, hT'av⟩ := avoid S2 (show T < T + 1 by linarith)
  set d2 := (T + 1 - T) / (2 * ((S2.card : ℝ) + 1)) with hd2
  have hd2' : d2 = 1 / (2 * ((S2.card : ℝ) + 1)) := by rw [hd2]; congr 1; ring
  have hd2pos : 0 < d2 := by rw [hd2']; positivity
  have hinv2 : 1 / d2 = 2 * ((S2.card : ℝ) + 1) := by rw [hd2', one_div_one_div]
  have hav2 : ∀ u ∈ G T, d2 ≤ |T' - u.im| ∧ d2 ≤ |T' + u.im| := by
    intro u hu
    refine ⟨hT'av _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)), ?_⟩
    have := hT'av _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun u : ℂ => -u.im) hu))
    simp only [sub_neg_eq_add] at this
    exact this
  -- counts
  have hcardS1 : (S1.card : ℝ) ≤ Cc' * (T + 2) ^ 2 := by
    have e1 : (S1.card : ℝ) ≤ ((zbox (7 / 10) (T + 2)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have e2 := card_le_sum_mult (zbox (7 / 10) (T + 2)) (fun u hu => (mem_zbox.1 hu).1)
    have e3 := hcount (T + 2) (by linarith)
    have e4 : Cc * (T + 2) ^ 2 ≤ Cc' * (T + 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    unfold Ncount at e3
    linarith
  have hcardS2 : (S2.card : ℝ) ≤ 64 * CL * Real.log (T + 5) := by
    have e1 : S2.card ≤ (G T).card + (G T).card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    have e1' : (S2.card : ℝ) ≤ ((G T).card : ℝ) + ((G T).card : ℝ) := by exact_mod_cast e1
    have := card_G (fun t => (hland t).1) hCL hT
    linarith
  -- Lf bounds
  set L1 := CL * Real.log (T + 4) * (1 / min d1 (1 / 50) + 1) + 4 with hL1
  set L2 := CL * Real.log (T + 4) * (1 / min d2 (1 / 50) + 1) + 1 with hL2
  have hX1 : 1 / min d1 (1 / 50) + 1 ≤ B1 * T ^ 2 := by
    have := inv_min_le hd1pos
    rw [hinv1] at this
    have hT2 : (T + 2) ^ 2 ≤ 3 * T ^ 2 := by nlinarith
    have hCT : Cc' * (T + 2) ^ 2 ≤ Cc' * (3 * T ^ 2) := mul_le_mul_of_nonneg_left hT2 hCc'0
    have h1T : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    rw [hB1]
    linarith
  have hX2 : 1 / min d2 (1 / 50) + 1 ≤ B2 * Real.log T := by
    have := inv_min_le hd2pos
    rw [hinv2] at this
    have h5 : CL * Real.log (T + 5) ≤ CL * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlogT5 hCL.le
    rw [hB2]
    linarith
  have hX1p : 0 ≤ 1 / min d1 (1 / 50) + 1 := by have := min_pos' hd1pos; positivity
  have hX2p : 0 ≤ 1 / min d2 (1 / 50) + 1 := by have := min_pos' hd2pos; positivity
  have hL1b : L1 ≤ Al * T ^ 3 := by
    have h1 : CL * Real.log (T + 4) ≤ CL * (2 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) hCL.le
    have h2 : CL * Real.log (T + 4) * (1 / min d1 (1 / 50) + 1) ≤ CL * (2 * T) * (B1 * T ^ 2) :=
      mul_le_mul h1 hX1 hX1p (by positivity)
    have h3 : (4 : ℝ) ≤ T ^ 3 := by nlinarith
    rw [hL1, hAl]
    linarith
  have hL2b : L2 ≤ Ah * Real.log T ^ 2 := by
    have h1 : CL * Real.log (T + 4) ≤ CL * (2 * Real.log T) :=
      mul_le_mul_of_nonneg_left hlogT4 hCL.le
    have h2 : CL * Real.log (T + 4) * (1 / min d2 (1 / 50) + 1) ≤
        CL * (2 * Real.log T) * (B2 * Real.log T) :=
      mul_le_mul h1 hX2 hX2p (by positivity)
    have h3 : (1 : ℝ) ≤ Real.log T ^ 2 := by nlinarith
    rw [hL2, hAh]
    linarith
  -- the contour
  have hP := hperron x hx2 δ hδ hδ' T' (by linarith)
  set c := 1 + 1 / Real.log x with hc
  have hinv : 0 < 1 / Real.log x := by positivity
  have hinv' : 1 / Real.log x ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc1 : 1 < c := by rw [hc]; linarith
  have hc2 : c ≤ 11 / 10 := by rw [hc]; linarith
  have hLleft : ∀ y : ℝ, |y| ≤ T' → ‖Lf (σ1 + y * I)‖ ≤ L1 := fun y hy =>
    Lf_left hland hCL hT hσa hσb hd1pos hav1 (by linarith)
  have hLtop : ∀ σ : ℝ, σ1 ≤ σ → σ ≤ c → ‖Lf (σ + T' * I)‖ ≤ L2 := fun σ h1 h2 =>
    Lf_horiz hland hCL hT hT'a hT'b hσa h1 (by linarith) hd2pos hav2 (Or.inl rfl)
  have hLbot : ∀ σ : ℝ, σ1 ≤ σ → σ ≤ c → ‖Lf (σ + ((-T' : ℝ) : ℂ) * I)‖ ≤ L2 := fun σ h1 h2 =>
    Lf_horiz hland hCL hT hT'a hT'b hσa h1 (by linarith) hd2pos hav2 (Or.inr rfl)
  have hL1p : 0 ≤ L1 := le_trans (norm_nonneg _) (hLleft 0 (by simp; linarith))
  have hL2p : 0 ≤ L2 := le_trans (norm_nonneg _) (hLtop σ1 le_rfl (by linarith))
  set Bt := ∫ σ : ℝ in σ1..c, Wk x δ (σ + ((-T' : ℝ) : ℂ) * I) * Lf (σ + ((-T' : ℝ) : ℂ) * I)
    with hBt
  set Tt := ∫ σ : ℝ in σ1..c, Wk x δ (σ + (T' : ℂ) * I) * Lf (σ + (T' : ℂ) * I) with hTt
  set Rt := ∫ y : ℝ in (-T')..T', Wk x δ (c + y * I) * Lf (c + y * I) with hRt
  set Lt := ∫ y : ℝ in (-T')..T', Wk x δ (σ1 + y * I) * Lf (σ1 + y * I) with hLt
  have hLtb : ‖Lt‖ ≤ 45 * x ^ ((3 : ℝ) / 4) * L1 :=
    left_int hx1 hδ hδ' hσa hσb (by linarith) hL1p hLleft
  have hTtb : ‖Tt‖ ≤ 64 * x * L2 / T ^ 2 :=
    horiz_int hx hδ hδ' hσa hσb hT (by rw [abs_of_pos (by linarith)]; linarith) hL2p hLtop
  have hBtb : ‖Bt‖ ≤ 64 * x * L2 / T ^ 2 :=
    horiz_int hx hδ hδ' hσa hσb hT (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      hL2p hLbot
  have hsub : [[σ1, c]] ×ℂ [[-T', T']] ⊆ {s : ℂ | 0 < s.re} := by
    intro z hz
    rw [mem_reProdIm, Set.uIcc_of_le (by linarith)] at hz
    simp only [Set.mem_setOf_eq]
    linarith [hz.1.1]
  have hres := rect_residue (Wk x δ) {s : ℂ | 0 < s.re}
    (isOpen_lt continuous_const Complex.continuous_re) σ1 c T' (by linarith) hc1 (by linarith)
    hsub (Wk_diffOn hx0 hδ.le)
    (bdry_ok hT hT'a hT'b (by linarith) (by linarith) hc1 hd1pos hd2pos hav1 hav2)
  have hRI : RI (fun s => Wk x δ s * Lf s) σ1 c (-T') T' = Bt - Tt + I * Rt - I * Lt := rfl
  rw [hRI] at hres
  have hRP : Rt = ∫ t : ℝ in (-T')..T', Wk x δ (c + t * I) *
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only []
    rw [Lf_eq_LSeries (by simp; linarith)]
  rw [← hRP] at hP
  set Sc := ∑ ρ ∈ zbox σ1 T', (mult ρ : ℂ) * Wk x δ ρ with hSc
  set A := δ * x * ((1 + δ) ^ 3 - 1) with hA
  have hRt : Rt = 2 * Real.pi * (Wk x δ 1 - Sc) - I * (Tt - Bt) + Lt := by
    linear_combination (-I) * hres + (Rt - Lt - 2 * Real.pi * (Wk x δ 1 - Sc)) * I_mul_I
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set E := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (-I * (Tt - Bt) + Lt) with hE
  have hQ : ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt = (A : ℂ) - Sc + E := by
    rw [hRt, hE, Wk_one, ← hA]
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast at this ⊢
    field_simp
    ring
  have hEb : ‖E‖ ≤ ‖Tt‖ + ‖Bt‖ + ‖Lt‖ := by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : ‖-I * (Tt - Bt) + Lt‖ ≤ ‖Tt‖ + ‖Bt‖ + ‖Lt‖ := by
      calc _ ≤ ‖-I * (Tt - Bt)‖ + ‖Lt‖ := norm_add_le _ _
        _ = ‖Tt - Bt‖ + ‖Lt‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
        _ ≤ _ := by linarith [norm_sub_le Tt Bt]
    have h2pi : 1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    calc 1 / (2 * Real.pi) * ‖-I * (Tt - Bt) + Lt‖ ≤ 1 * ‖-I * (Tt - Bt) + Lt‖ :=
          mul_le_mul_of_nonneg_right h2pi (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  -- real parts
  set S := ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n
    with hS
  have hreS : -(Cp * x * Real.log x / T') ≤ S - (((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt).re := by
    have := (Complex.abs_re_le_norm (((S : ℝ) : ℂ) - ((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt)).trans hP
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact (abs_le.1 this).1
  have hreQ : A - ‖Sc‖ - ‖E‖ ≤ (((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt).re := by
    rw [hQ, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    have e1 := Complex.re_le_norm Sc
    have e2 := Complex.abs_re_le_norm E
    have e3 := neg_abs_le E.re
    linarith
  have hScb : ‖Sc‖ ≤ ∑ ρ ∈ zbox (7 / 10) (T + 1), (mult ρ : ℝ) * (x ^ (ρ.re - 1) * A) :=
    sum_W_le (T := T) hx0 hδ (by linarith : 7 / 10 ≤ σ1) hT'b
  have hAsum : A * (1 - ∑ ρ ∈ zbox (7 / 10) (T + 1), (mult ρ : ℝ) * x ^ (ρ.re - 1)) =
      A - ∑ ρ ∈ zbox (7 / 10) (T + 1), (mult ρ : ℝ) * (x ^ (ρ.re - 1) * A) := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  -- error terms
  have hlx : 0 ≤ Real.log x := by linarith
  have hX1n : 0 ≤ x * Real.log x / T := by positivity
  have hX2n : 0 ≤ x * Real.log T ^ 2 / T ^ 2 := by positivity
  have hX3n : 0 ≤ T ^ 3 * x ^ ((3 : ℝ) / 4) := by positivity
  have hCp : Cp * x * Real.log x / T' ≤ |Cp| * (x * Real.log x / T) := by
    calc Cp * x * Real.log x / T' ≤ |Cp| * x * Real.log x / T' := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right _ hlx
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
      _ ≤ |Cp| * x * Real.log x / T :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hT'a
      _ = _ := by ring
  have hTB : 64 * x * L2 / T ^ 2 ≤ 64 * Ah * (x * Real.log T ^ 2 / T ^ 2) := by
    calc 64 * x * L2 / T ^ 2 ≤ 64 * x * (Ah * Real.log T ^ 2) / T ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hL2b (by positivity)
      _ = _ := by ring
  have hLB : 45 * x ^ ((3 : ℝ) / 4) * L1 ≤ 45 * Al * (T ^ 3 * x ^ ((3 : ℝ) / 4)) := by
    calc 45 * x ^ ((3 : ℝ) / 4) * L1 ≤ 45 * x ^ ((3 : ℝ) / 4) * (Al * T ^ 3) :=
          mul_le_mul_of_nonneg_left hL1b (by positivity)
      _ = _ := by ring
  have r1 : (|Cp| + 128 * Ah + 45 * Al) * x * Real.log x / T =
      (|Cp| + 128 * Ah + 45 * Al) * (x * Real.log x / T) := by ring
  have r2 : (|Cp| + 128 * Ah + 45 * Al) * x * Real.log T ^ 2 / T ^ 2 =
      (|Cp| + 128 * Ah + 45 * Al) * (x * Real.log T ^ 2 / T ^ 2) := by ring
  have r3 : (|Cp| + 128 * Ah + 45 * Al) * T ^ 3 * x ^ ((3 : ℝ) / 4) =
      (|Cp| + 128 * Ah + 45 * Al) * (T ^ 3 * x ^ ((3 : ℝ) / 4)) := by ring
  have m1 : |Cp| * (x * Real.log x / T) ≤ (|Cp| + 128 * Ah + 45 * Al) * (x * Real.log x / T) :=
    mul_le_mul_of_nonneg_right (by linarith) hX1n
  have m2 : 128 * Ah * (x * Real.log T ^ 2 / T ^ 2) ≤
      (|Cp| + 128 * Ah + 45 * Al) * (x * Real.log T ^ 2 / T ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cp]) hX2n
  have m3 : 45 * Al * (T ^ 3 * x ^ ((3 : ℝ) / 4)) ≤
      (|Cp| + 128 * Ah + 45 * Al) * (T ^ 3 * x ^ ((3 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cp]) hX3n
  have g1 : (((1 / (2 * Real.pi) : ℝ) : ℂ) * Rt).re - Cp * x * Real.log x / T' ≤ S := by linarith [hreS]
  have g2 : A - ‖Sc‖ - ‖E‖ - Cp * x * Real.log x / T' ≤ S := by linarith [hreQ]
  have f1 : A - ‖Sc‖ - ‖E‖ - |Cp| * (x * Real.log x / T) ≤ S := by linarith [hCp]
  have f2 : ‖E‖ ≤ 128 * Ah * (x * Real.log T ^ 2 / T ^ 2) + 45 * Al * (T ^ 3 * x ^ ((3 : ℝ) / 4)) := by
    linarith
  rw [hAsum, r1, r2, r3]
  linarith



-- ===== from HF.lean =====
/-! ## F. Assembly -/


end OMAHoheisel
