import HoheiselPart3

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel


set_option maxHeartbeats 4000000 in
theorem detector : ∃ K0 A1 κ1 a b : ℝ, 0 < K0 ∧ 0 < κ1 ∧ 0 < a ∧ a < b ∧
    ∀ T : ℝ, 3 ≤ T → ∀ lam : ℝ, 1 ≤ lam → lam ≤ κ1 * Real.log (T + 3) →
    ∀ ρ : ℂ, Z ρ = 0 → 1 - lam / Real.log (T + 3) ≤ ρ.re → 1 < |ρ.im| → |ρ.im| ≤ T →
    ∃ k : ℕ, k ≤ 2 * ⌈K0 * lam⌉₊ ∧
      (T + 3) ^ 10 ≤ (⌊Real.exp (a * k * Real.log (T + 3) / lam)⌋₊ : ℝ) ∧
      Real.exp (-(A1 * lam)) * Real.log (T + 3) ≤ lam *
        ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k * Real.log (T + 3) / lam)⌋₊
            ⌊Real.exp (b * k * Real.log (T + 3) / lam)⌋₊,
          wt (lam / Real.log (T + 3)) k n * (n : ℂ) ^ (-((ρ.im : ℂ) * I))‖ := by
  obtain ⟨C, hC, hlandG⟩ := landauG
  obtain ⟨C2, hC2, hloc⟩ := local_sum
  obtain ⟨c, hc, hT⟩ := turan
  obtain ⟨C', hC', hS⟩ := HD1.Ssum_bound
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  -- q
  set q := min c (1 / 2) / 4 with hqdef
  have hq : 0 < q := by positivity
  have hqc : 4 * q ≤ c := by simp only [hqdef]; linarith [min_le_left c (1 / 2)]
  have hq8 : q ≤ 1 / 8 := by simp only [hqdef]; linarith [min_le_right c (1 / 2)]
  -- R
  set AR := 32 * C2 / q with hAR
  have hAR0 : 0 ≤ AR := by positivity
  set R := 2 * (AR + 1) / q + 2 with hRdef
  have hR0 : 0 ≤ 2 * (AR + 1) / q := by positivity
  have hR2 : 2 ≤ R := by linarith
  have hRg : ∀ M : ℕ, 1 ≤ M → (32 * C2 / q) * M * (1 / R) ^ M ≤ q ^ M := by
    intro M hM
    apply HD1.geomV hAR0 hq (by positivity) _ hM
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : 2 * (AR + 1) ≤ q * R := by
      have h := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2) :
        2 * (AR + 1) / q ≤ 2 * (AR + 1) / q + 2)
      rw [div_le_iff₀ hq] at h; linarith
    linarith
  -- a
  set Aa := 8 * (Real.exp 1 * (C' + 2)) with hAa
  have hAa0 : 0 ≤ Aa := by positivity
  set a := q / (2 * (Aa + 1)) / Real.exp 1 with hadef
  have ha : 0 < a := by positivity
  have hae_eq : a * Real.exp 1 = q / (2 * (Aa + 1)) := by
    simp only [hadef]; field_simp
  have hae : a * Real.exp 1 ≤ 1 := by
    rw [hae_eq, div_le_one (by positivity)]; nlinarith
  have hHa : ∀ N : ℕ, 1 ≤ N → 8 * (Real.exp 1 * (C' + 2)) * N * (a * Real.exp 1) ^ N ≤ q ^ N :=
    fun N hN => HD1.geomV hAa0 hq (by positivity) hae_eq.le hN
  -- b
  set Ab := 8 * (C' + 2) with hAb
  have hAb0 : 0 ≤ Ab := by positivity
  obtain ⟨b, hb2, hbx⟩ := HD1.b_choice (x := q / (2 * (Ab + 1))) (by positivity)
  have hbe : b * Real.exp (1 - b / 2) ≤ 1 := by
    refine hbx.trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have hHb : ∀ N : ℕ, 1 ≤ N → 8 * (C' + 2) * N * (b * Real.exp (1 - b / 2)) ^ N ≤ q ^ N :=
    fun N hN => HD1.geomV hAb0 hq (by positivity) hbx hN
  have ha1 : a ≤ 1 := by nlinarith
  have hab : a < b := by linarith
  -- K0
  set K0 := max (max (2 * C2 * R ^ 2) 2) (11 / a) with hK0def
  have hK0a : 2 * C2 * R ^ 2 ≤ K0 := (le_max_left _ _).trans (le_max_left _ _)
  have hK02 : 2 ≤ K0 := (le_max_right _ _).trans (le_max_left _ _)
  have hK0b : 11 / a ≤ K0 := le_max_right _ _
  have haK : 11 ≤ a * K0 := by rw [div_le_iff₀ ha] at hK0b; linarith
  -- κ1
  set κ1 := min (1 / 20) (min (q / 18) (3 * q / (20 * (8 * C + 1)))) with hκdef
  have hκ0 : 0 < κ1 := by positivity
  have hκ20 : κ1 ≤ 1 / 20 := min_le_left _ _
  have hκq : κ1 ≤ q / 18 := (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ1 ≤ 3 * q / (20 * (8 * C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hκA : ∀ N : ℕ, 1 ≤ N → 8 * N * κ1 ^ N ≤ q ^ N := by
    intro N hN
    exact HD1.geomV (A := 8) (by norm_num) hq hκ0.le (by linarith) hN
  have hκG : ∀ N : ℕ, 1 ≤ N → 8 * C * N * (10 * κ1 / 3) ^ N ≤ q ^ N := by
    intro N hN
    apply HD1.geomV (by positivity) hq (by positivity) _ hN
    have : 3 * q / (20 * (8 * C + 1)) * 10 / 3 = q / (2 * (8 * C + 1)) := by field_simp; ring
    linarith
  have hκ3 : 10 * κ1 / 3 ≤ 1 := by linarith
  -- A1
  set A1 := (K0 + 1) * (-Real.log q) + 1 with hA1
  refine ⟨K0, A1, κ1, a, b, by linarith, hκ0, ha, hab, ?_⟩
  intro T hT3 lam hlam hlamκ ρ hρ hρre hγ1 hγT
  set L := Real.log (T + 3) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set η := lam / L with hηdef
  have hη : 0 < η := by positivity
  have hηκ : η ≤ κ1 := by rw [hηdef, div_le_iff₀ hL0]; linarith
  have hlamη : lam / η = L := by rw [hηdef]; field_simp
  set γ := ρ.im with hγdef
  have hLγ : Real.log (|γ| + 3) ≤ lam / η := by
    rw [hlamη]; exact Real.log_le_log (by positivity) (by linarith)
  obtain ⟨-, G, hG, hGb, hrep⟩ := hlandG γ
  obtain ⟨k, hNk, hk2, hlow⟩ := HD1.lower_LS hC hC2 hq hqc hT hloc hR2 hRg hK0a hK02 hκ20 hκA hκG
    hκ3 hη hηκ hlam hγ1 hLγ hG hGb hrep hρ rfl hρre
  set N := ⌈K0 * lam⌉₊ with hNdef
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := le_trans (by nlinarith) (Nat.le_ceil (K0 * lam))
    exact_mod_cast this
  obtain ⟨hf, hLS⟩ := HD1.LS_wt hη γ k (s0 := ((1 + η : ℝ) : ℂ) + γ * I) rfl
  have hmain : (5 / 8) * q ^ N ≤ η * ‖∑' n : ℕ, wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖ := by
    have := congrArg norm hLS
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hη, abs_of_nonneg (by positivity)] at this
    rw [← this]; exact hlow
  have htr := HD1.trunc hη (by linarith) ha hae hb2 hbe hC' hS hHa hHb γ k N hN1 hNk (by omega) hf
    hmain
  have e1 : a * k * L / lam = a * k / η := by rw [hηdef]; field_simp
  have e2 : b * k * L / lam = b * k / η := by rw [hηdef]; field_simp
  refine ⟨k, by omega, ?_, ?_⟩
  · rw [e1]
    have hNge : K0 * lam ≤ N := Nat.le_ceil _
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hNk
    have h1 : 11 * L ≤ a * k / η := by
      rw [le_div_iff₀ hη, hηdef]
      have : 11 * lam ≤ a * k := by
        have i1 : 11 * lam ≤ a * K0 * lam := mul_le_mul_of_nonneg_right haK (by linarith)
        have i2 : a * (K0 * lam) ≤ a * N := mul_le_mul_of_nonneg_left hNge ha.le
        have i3 : a * N ≤ a * k := mul_le_mul_of_nonneg_left hkN ha.le
        linarith [mul_assoc a K0 lam]
      calc 11 * L * (lam / L) = 11 * lam := by field_simp
        _ ≤ a * k := this
    have h2 : (T + 3) ^ 11 ≤ Real.exp (a * k / η) := by
      calc (T + 3) ^ 11 = Real.exp (11 * L) := by
            rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hLdef,
              Real.exp_log (by linarith)]
        _ ≤ Real.exp (a * k / η) := Real.exp_le_exp.2 h1
    have h3 := Nat.sub_one_lt_floor (Real.exp (a * k / η))
    have h4 : (T + 3) ^ 10 + 1 ≤ (T + 3) ^ 11 := by
      have h6 : (1 : ℝ) ≤ (T + 3) ^ 10 := one_le_pow₀ (by linarith)
      have h5 : (T + 3) ^ 10 * 1 ≤ (T + 3) ^ 10 * (T + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h7 : (T + 3) ^ 11 = (T + 3) ^ 10 * (T + 2) + (T + 3) ^ 10 := by ring
      linarith
    linarith
  · rw [e1, e2]
    -- exp(-(A1 lam)) ≤ (3/8) q^N
    have hlogq : Real.log q < 0 := Real.log_neg hq (by linarith)
    have hNle : (N : ℝ) ≤ (K0 + 1) * lam := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ K0 * lam)
      nlinarith
    have hqN : q ^ N = Real.exp (N * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq]
    have hex : Real.exp (-(A1 * lam)) ≤ (3 / 8) * q ^ N := by
      rw [hqN]
      have h1 : -(A1 * lam) ≤ N * Real.log q + (-1) := by
        rw [hA1]
        have : (K0 + 1) * lam * Real.log q ≤ N * Real.log q := by nlinarith
        nlinarith
      have h2 : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9; linarith
      calc Real.exp (-(A1 * lam)) ≤ Real.exp (N * Real.log q + (-1)) := Real.exp_le_exp.2 h1
        _ = Real.exp (N * Real.log q) * Real.exp (-1) := Real.exp_add _ _
        _ ≤ Real.exp (N * Real.log q) * (3 / 8) := by gcongr
        _ = 3 / 8 * Real.exp (N * Real.log q) := by ring
    have hlamL : lam = L * η := by rw [hηdef]; field_simp
    rw [hlamL]
    calc Real.exp (-(A1 * (L * η))) * L = Real.exp (-(A1 * lam)) * L := by rw [← hlamL]
      _ ≤ (3 / 8) * q ^ N * L := by gcongr
      _ ≤ (η * ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k / η)⌋₊ ⌊Real.exp (b * k / η)⌋₊,
            wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖) * L := by gcongr
      _ = L * η * ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k / η)⌋₊ ⌊Real.exp (b * k / η)⌋₊,
            wt η k n * (n : ℂ) ^ (-((γ : ℂ) * I))‖ := by ring



-- ===== from HD2.lean =====


namespace HD2

theorem Ncount_nonneg (σ T : ℝ) : 0 ≤ Ncount σ T := by
  unfold Ncount
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem Ncount_mono {σ σ' T T' : ℝ} (hσ : σ' ≤ σ) (hT : T ≤ T') :
    Ncount σ T ≤ Ncount σ' T' := by
  unfold Ncount
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    rw [mem_zbox] at hρ ⊢
    obtain ⟨h1, h2, h3⟩ := hρ
    exact ⟨h1, by linarith, by linarith⟩
  · intros; positivity

theorem Ncount_eq_zero {σ T : ℝ} (hσ : 1 < σ) : Ncount σ T = 0 := by
  unfold Ncount
  apply Finset.sum_eq_zero
  intro ρ hρ
  rw [mem_zbox] at hρ
  have := Z_re_lt_one hρ.1
  linarith [hρ.2.1]

theorem log_T3_ge {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log (T + 3) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_floor_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log (⌊Real.exp x⌋₊ : ℝ) ≤ x := by
  rcases Nat.eq_zero_or_pos ⌊Real.exp x⌋₊ with h | h
  · rw [h]; simpa using hx
  · calc Real.log (⌊Real.exp x⌋₊ : ℝ) ≤ Real.log (Real.exp x) :=
          Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (Real.exp_pos x).le)
      _ = x := Real.log_exp x

theorem wt_norm_le {η : ℝ} (hη : 0 ≤ η) (k n : ℕ) :
    ‖wt η k n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  unfold wt
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hΛ : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hy : 0 ≤ η * Real.log n := mul_nonneg hη (Real.log_natCast_nonneg n)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have e : (ArithmeticFunction.vonMangoldt n : ℝ) / n * (η * Real.log n) ^ k *
      Real.exp (-(η * Real.log n)) / (k.factorial : ℝ) =
      (ArithmeticFunction.vonMangoldt n : ℝ) / n *
        ((η * Real.log n) ^ k / (k.factorial : ℝ) * Real.exp (-(η * Real.log n))) := by ring
  have h1 : (η * Real.log n) ^ k / (k.factorial : ℝ) * Real.exp (-(η * Real.log n)) ≤ 1 := by
    calc (η * Real.log n) ^ k / (k.factorial : ℝ) * Real.exp (-(η * Real.log n))
        ≤ Real.exp (η * Real.log n) * Real.exp (-(η * Real.log n)) := by
          gcongr
          exact Real.pow_div_factorial_le_exp _ hy k
      _ = 1 := by rw [← Real.exp_add]; simp
  have h0 : 0 ≤ (η * Real.log n) ^ k / (k.factorial : ℝ) * Real.exp (-(η * Real.log n)) := by
    positivity
  rw [e, abs_of_nonneg (mul_nonneg hΛ h0)]
  exact mul_le_of_le_one_right hΛ h1

/-- Window bound (c). -/
theorem window : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ lam : ℝ, 1 ≤ lam →
    lam / Real.log (T + 3) ≤ 1 / 10 → 1 - lam / Real.log (T + 3) ≤ σ → ∀ j : ℤ,
    ∑ ρ ∈ (zbox σ T).filter (fun ρ => ⌊ρ.im * Real.log (T + 3)⌋ = j), (mult ρ : ℝ) ≤
      C3 * (2 * lam + 1) := by
  obtain ⟨C2, hC2, hloc⟩ := local_sum
  refine ⟨9 * C2, by positivity, ?_⟩
  intro T hT σ lam hlam hη10 hσ j
  set L := Real.log (T + 3) with hLdef
  have hL1 : 1 ≤ L := log_T3_ge hT
  have hL0 : 0 < L := by linarith
  set η := lam / L with hηdef
  have hη0 : 0 < η := div_pos (by linarith) hL0
  have hLη : 1 / L ≤ η := div_le_div_of_nonneg_right hlam hL0.le
  set γ : ℝ := (j : ℝ) / L with hγ
  set F := (zbox σ T).filter (fun ρ => ⌊ρ.im * L⌋ = j) with hF
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, Finset.sum_empty]; positivity
  -- facts about elements of F
  have hfact : ∀ ρ ∈ F, Z ρ = 0 ∧ 1 - η ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧
      γ ≤ ρ.im ∧ ρ.im < γ + 1 / L := by
    intro ρ hρ
    rw [hF, Finset.mem_filter, mem_zbox] at hρ
    obtain ⟨⟨hZ, hre, him⟩, hj⟩ := hρ
    have f1 := Int.floor_le (ρ.im * L)
    have f2 := Int.lt_floor_add_one (ρ.im * L)
    rw [hj] at f1 f2
    refine ⟨hZ, by linarith, Z_re_lt_one hZ, him, ?_, ?_⟩
    · rw [hγ, div_le_iff₀ hL0]; exact f1
    · rw [hγ, ← add_div, lt_div_iff₀ hL0]; exact f2
  obtain ⟨ρ0, hρ0⟩ := hFne
  obtain ⟨-, -, -, h0T, h0a, h0b⟩ := hfact ρ0 hρ0
  have hγT : |γ| ≤ T + 1 := by
    rw [abs_le] at h0T ⊢
    constructor <;> nlinarith [hLη, hη0]
  have hlogγ : Real.log (|γ| + 3) ≤ 2 * L := by
    rw [hLdef, ← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by positivity)
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [abs_nonneg γ]
  have hloc' := hloc γ η hη0 hη10
  -- per-zero estimate
  have hper : ∀ ρ ∈ F, (mult ρ : ℝ) ≤
      9 * η ^ 2 * ((mult ρ : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - ρ‖ ^ 2) := by
    intro ρ hρ
    obtain ⟨-, h1, h2, -, h4, h5⟩ := hfact ρ hρ
    set z := ((1 + η : ℝ) : ℂ) + γ * I - ρ with hz
    have hzre : z.re = 1 + η - ρ.re := by simp [hz]
    have hzim : z.im = γ - ρ.im := by simp [hz]
    have hpos : 0 < ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rw [hzre, abs_of_pos (by linarith)] at this
      linarith
    have hle : ‖z‖ ≤ 3 * η := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hzre, hzim, abs_of_pos (by linarith), abs_of_nonpos (by linarith)] at this
      linarith
    have hsq : ‖z‖ ^ 2 ≤ 9 * η ^ 2 := by nlinarith
    have hm : (0 : ℝ) ≤ mult ρ := by positivity
    calc (mult ρ : ℝ) = (mult ρ : ℝ) / ‖z‖ ^ 2 * ‖z‖ ^ 2 := by field_simp
      _ ≤ (mult ρ : ℝ) / ‖z‖ ^ 2 * (9 * η ^ 2) := by gcongr
      _ = 9 * η ^ 2 * ((mult ρ : ℝ) / ‖z‖ ^ 2) := by ring
  have hsub : F ⊆ zball (ctr γ) := by
    intro ρ hρ
    obtain ⟨hZ, h1, h2, -, h4, h5⟩ := hfact ρ hρ
    rw [mem_zball, Metric.mem_closedBall, Complex.dist_eq]
    refine ⟨hZ, ?_⟩
    have := Complex.norm_le_abs_re_add_abs_im (ρ - ctr γ)
    have hre : (ρ - ctr γ).re = ρ.re - 6 / 5 := by rw [Complex.sub_re, ctr_re]
    have him : (ρ - ctr γ).im = ρ.im - γ := by rw [Complex.sub_im, ctr_im]
    rw [hre, him, abs_of_neg (by linarith), abs_of_nonneg (by linarith)] at this
    have : η ≤ 1 / 10 := hη10
    linarith
  calc ∑ ρ ∈ F, (mult ρ : ℝ)
      ≤ ∑ ρ ∈ F, 9 * η ^ 2 * ((mult ρ : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - ρ‖ ^ 2) :=
        Finset.sum_le_sum hper
    _ = 9 * η ^ 2 * ∑ ρ ∈ F, (mult ρ : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - ρ‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 9 * η ^ 2 * ∑ u ∈ zball (ctr γ), (mult u : ℝ) / ‖((1 + η : ℝ) : ℂ) + γ * I - u‖ ^ 2 := by
        gcongr
    _ ≤ 9 * η ^ 2 * (C2 * (Real.log (|γ| + 3) + 1 / η) / η) := by gcongr
    _ = 9 * C2 * (η * Real.log (|γ| + 3) + 1) := by field_simp
    _ ≤ 9 * C2 * (2 * lam + 1) := by
        have h : η * Real.log (|γ| + 3) ≤ 2 * lam := by
          calc η * Real.log (|γ| + 3) ≤ η * (2 * L) := by gcongr
            _ = 2 * lam := by rw [hηdef]; field_simp
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Counting a well-spaced set of zero ordinates (e). -/
theorem count_P : ∃ κ1 : ℝ, 0 < κ1 ∧ ∃ c0 A0 : ℝ, 0 ≤ c0 ∧ ∀ T : ℝ, 3 ≤ T → ∀ lam : ℝ,
    1 ≤ lam → lam ≤ κ1 * Real.log (T + 3) → ∀ P : Finset ℝ,
    (∀ t ∈ P, ∃ ρ : ℂ, Z ρ = 0 ∧ 1 - lam / Real.log (T + 3) ≤ ρ.re ∧ ρ.im = t ∧
      1 < |t| ∧ |t| ≤ T) →
    (∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → 1 / Real.log (T + 3) ≤ |t - t'|) →
    (P.card : ℝ) ≤ c0 * Real.exp (A0 * lam) := by
  obtain ⟨K0, A1, κ1, a, b, hK0, hκ1, ha, hab, hdet⟩ := detector
  obtain ⟨CM, hCM, hmv⟩ := mean_value
  have hb : 0 < b := by linarith
  refine ⟨κ1, hκ1, (2 * K0 + 3) * (2 * K0 + 2) ^ 2 * CM * b ^ 2, 3 + 2 * A1,
    by positivity, ?_⟩
  intro T hT lam hlam hlamκ P hP hsp
  set L := Real.log (T + 3) with hLdef
  have hL1 : 1 ≤ L := log_T3_ge hT
  have hL0 : 0 < L := by linarith
  have hlam0 : 0 < lam := by linarith
  set η := lam / L with hηdef
  have hη0 : 0 ≤ η := by positivity
  set m := ⌈K0 * lam⌉₊ with hm
  have hk : ∀ t ∈ P, ∃ k : ℕ, k ≤ 2 * m ∧
      (T + 3) ^ 10 ≤ (⌊Real.exp (a * k * L / lam)⌋₊ : ℝ) ∧
      Real.exp (-(A1 * lam)) * L ≤ lam *
        ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k * L / lam)⌋₊ ⌊Real.exp (b * k * L / lam)⌋₊,
          wt η k n * (n : ℂ) ^ (-((t : ℂ) * I))‖ := by
    intro t ht
    obtain ⟨ρ, hZ, hre, rfl, h1, h2⟩ := hP t ht
    exact hdet T hT lam hlam hlamκ ρ hZ hre h1 h2
  choose! kf hkf using hk
  -- fiber bound
  have hfib : ∀ k ∈ Finset.range (2 * m + 1),
      (((P.filter (fun t => kf t = k)).card : ℕ) : ℝ) ≤
        CM * (b * (2 * (m : ℝ))) ^ 2 * Real.exp (2 * A1 * lam) := by
    intro k hkr
    have hkm : (k : ℝ) ≤ 2 * (m : ℝ) := by
      have := Finset.mem_range.1 hkr
      exact_mod_cast (by omega : k ≤ 2 * m)
    set Q := P.filter (fun t => kf t = k) with hQ
    rcases Q.eq_empty_or_nonempty with hQe | ⟨t0, ht0⟩
    · rw [hQe, Finset.card_empty, Nat.cast_zero]; positivity
    have ht0' := Finset.mem_filter.1 ht0
    have h10 := (hkf t0 ht0'.1).2.1
    rw [ht0'.2] at h10
    have hQP : Q ⊆ P := Finset.filter_subset _ _
    have hmv' := hmv T hT _ ⌊Real.exp (b * k * L / lam)⌋₊ h10 (wt η k) (wt_norm_le hη0 k) Q
      (fun t ht => by
        obtain ⟨ρ, -, -, rfl, -, h2⟩ := hP t (hQP ht); exact h2)
      (fun t ht t' ht' hne => hsp t (hQP ht) t' (hQP ht') hne)
    set u := L / lam with hu
    have hu0 : 0 < u := div_pos hL0 hlam0
    set E := Real.exp (-(A1 * lam)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hlow : ∀ t ∈ Q, (E * u) ^ 2 ≤
        ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k * L / lam)⌋₊ ⌊Real.exp (b * k * L / lam)⌋₊,
          wt η k n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 := by
      intro t ht
      have ht' := Finset.mem_filter.1 ht
      have h3 := (hkf t ht'.1).2.2
      rw [ht'.2] at h3
      have : E * u ≤ ‖∑ n ∈ Finset.Ioc ⌊Real.exp (a * k * L / lam)⌋₊
          ⌊Real.exp (b * k * L / lam)⌋₊, wt η k n * (n : ℂ) ^ (-((t : ℂ) * I))‖ := by
        rw [hu, ← mul_div_assoc, div_le_iff₀ hlam0]; linarith
      gcongr
    have hsum := Finset.card_nsmul_le_sum Q _ _ hlow
    rw [nsmul_eq_mul] at hsum
    have hx0 : 0 ≤ b * k * L / lam := by positivity
    have hlogN := log_floor_exp_le hx0
    have hlogN0 := Real.log_natCast_nonneg ⌊Real.exp (b * k * L / lam)⌋₊
    have hbk : b * k * L / lam = b * k * u := by rw [hu]; ring
    have hlogN' : Real.log (⌊Real.exp (b * k * L / lam)⌋₊ : ℝ) ≤ b * k * u := by
      rw [← hbk]; exact hlogN
    have hlog2 : Real.log (⌊Real.exp (b * k * L / lam)⌋₊ : ℝ) ^ 2 ≤ (b * k * u) ^ 2 :=
      pow_le_pow_left₀ hlogN0 hlogN' 2
    have hmain : (Q.card : ℝ) * (E * u) ^ 2 ≤ CM * (b * k * u) ^ 2 := by
      calc (Q.card : ℝ) * (E * u) ^ 2 ≤ _ := hsum
        _ ≤ _ := hmv'
        _ ≤ CM * (b * k * u) ^ 2 := by gcongr
    have hmain2 : (Q.card : ℝ) * E ^ 2 ≤ CM * (b * k) ^ 2 := by
      have hu2 : 0 < u ^ 2 := by positivity
      have : (Q.card : ℝ) * E ^ 2 * u ^ 2 ≤ CM * (b * k) ^ 2 * u ^ 2 := by
        calc (Q.card : ℝ) * E ^ 2 * u ^ 2 = (Q.card : ℝ) * (E * u) ^ 2 := by ring
          _ ≤ CM * (b * k * u) ^ 2 := hmain
          _ = CM * (b * k) ^ 2 * u ^ 2 := by ring
      exact le_of_mul_le_mul_right this hu2
    have hEE : E ^ 2 * Real.exp (2 * A1 * lam) = 1 := by
      rw [hE, sq, ← Real.exp_add, ← Real.exp_add]; simp; ring_nf
    calc (Q.card : ℝ) = (Q.card : ℝ) * E ^ 2 * Real.exp (2 * A1 * lam) := by
          rw [mul_assoc, hEE, mul_one]
      _ ≤ CM * (b * k) ^ 2 * Real.exp (2 * A1 * lam) := by gcongr
      _ ≤ CM * (b * (2 * (m : ℝ))) ^ 2 * Real.exp (2 * A1 * lam) := by gcongr
  have hcard : (P.card : ℝ) = ∑ k ∈ Finset.range (2 * m + 1),
      (((P.filter (fun t => kf t = k)).card : ℕ) : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := kf) (t := Finset.range (2 * m + 1))]
    · push_cast; rfl
    · intro t ht
      simp only [Finset.coe_range, Set.mem_Iio]
      have := (hkf t ht).1
      omega
  have hmle : (m : ℝ) ≤ K0 * lam + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hexp := Real.add_one_le_exp lam
  have he0 : 0 < Real.exp lam := Real.exp_pos _
  have hA : Real.exp ((3 + 2 * A1) * lam) =
      Real.exp lam * Real.exp lam * Real.exp lam * Real.exp (2 * A1 * lam) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hc1 : 2 * (m : ℝ) + 1 ≤ (2 * K0 + 3) * Real.exp lam := by nlinarith
  have hc2 : 2 * (m : ℝ) ≤ (2 * K0 + 2) * Real.exp lam := by nlinarith
  rw [hcard]
  calc ∑ k ∈ Finset.range (2 * m + 1), (((P.filter (fun t => kf t = k)).card : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.range (2 * m + 1),
          CM * (b * (2 * (m : ℝ))) ^ 2 * Real.exp (2 * A1 * lam) := Finset.sum_le_sum hfib
    _ = (2 * (m : ℝ) + 1) * (CM * (b * (2 * (m : ℝ))) ^ 2 * Real.exp (2 * A1 * lam)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((2 * K0 + 3) * Real.exp lam) *
          (CM * (b * ((2 * K0 + 2) * Real.exp lam)) ^ 2 * Real.exp (2 * A1 * lam)) := by
        gcongr
    _ = (2 * K0 + 3) * (2 * K0 + 2) ^ 2 * CM * b ^ 2 * Real.exp ((3 + 2 * A1) * lam) := by
        rw [hA]; ring

/-- Number of occupied windows (d)+(e). -/
theorem card_J : ∃ κ1 : ℝ, 0 < κ1 ∧ ∃ c0 A0 : ℝ, 0 ≤ c0 ∧ ∀ T : ℝ, 3 ≤ T → ∀ lam : ℝ,
    1 ≤ lam → lam ≤ κ1 * Real.log (T + 3) → ∀ σ : ℝ, 1 - lam / Real.log (T + 3) ≤ σ →
    (∀ ρ ∈ zbox σ T, 1 < |ρ.im|) →
    ((((zbox σ T).image (fun ρ => ⌊ρ.im * Real.log (T + 3)⌋)).card : ℕ) : ℝ) ≤
      2 * c0 * Real.exp (A0 * lam) := by
  obtain ⟨κ1, hκ1, c0, A0, hc0, hcount⟩ := count_P
  refine ⟨κ1, hκ1, c0, A0, hc0, ?_⟩
  intro T hT lam hlam hlamκ σ hσ him1
  set L := Real.log (T + 3) with hLdef
  have hL1 : 1 ≤ L := log_T3_ge hT
  have hL0 : 0 < L := by linarith
  set J := (zbox σ T).image (fun ρ => ⌊ρ.im * L⌋) with hJ
  have hex : ∀ j ∈ J, ∃ ρ ∈ zbox σ T, ⌊ρ.im * L⌋ = j := fun j hj => Finset.mem_image.1 hj
  choose! r hr using hex
  have key : ∀ p : ℤ → Prop, ∀ _ : DecidablePred p,
      (∀ j j' : ℤ, p j → p j' → j ≠ j' → 2 ≤ |j - j'|) →
      (((J.filter p).card : ℕ) : ℝ) ≤ c0 * Real.exp (A0 * lam) := by
    intro p _ hp
    have hinj : Set.InjOn (fun j => (r j).im) (J.filter p : Set ℤ) := by
      intro j hj j' hj' he
      have h1 := (hr j (Finset.mem_filter.1 hj).1).2
      have h2 := (hr j' (Finset.mem_filter.1 hj').1).2
      simp only at he
      rw [← h1, ← h2, he]
    rw [← Finset.card_image_of_injOn hinj]
    apply hcount T hT lam hlam hlamκ
    · intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      have hρ := (hr j (Finset.mem_filter.1 hj).1).1
      have hρ' := hρ
      rw [mem_zbox] at hρ'
      exact ⟨r j, hρ'.1, by linarith [hρ'.2.1], rfl, him1 _ hρ, hρ'.2.2⟩
    · intro t ht t' ht' hne
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 ht'
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      have h2 := hp j j' (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hj').2 hjj
      have e1 := (hr j (Finset.mem_filter.1 hj).1).2
      have e2 := (hr j' (Finset.mem_filter.1 hj').1).2
      have f1 := Int.floor_le ((r j).im * L)
      have f2 := Int.lt_floor_add_one ((r j).im * L)
      have f3 := Int.floor_le ((r j').im * L)
      have f4 := Int.lt_floor_add_one ((r j').im * L)
      rw [e1] at f1 f2
      rw [e2] at f3 f4
      have h2' : (2 : ℝ) ≤ |(j : ℝ) - j'| := by exact_mod_cast h2
      have h1 : 1 ≤ |(r j).im * L - (r j').im * L| := by
        rcases le_abs'.1 h2' with h | h
        · rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      rw [div_le_iff₀ hL0]
      calc (1 : ℝ) ≤ |(r j).im * L - (r j').im * L| := h1
        _ = |(r j).im - (r j').im| * L := by rw [← sub_mul, abs_mul, abs_of_pos hL0]
  have hsep : ∀ q : Prop, ∀ j j' : ℤ, (Even j ↔ q) → (Even j' ↔ q) → j ≠ j' → 2 ≤ |j - j'| := by
    intro q j j' h1 h2 hne
    have hev : Even (j - j') := Int.even_sub.2 (by rw [h1, h2])
    obtain ⟨s, hs⟩ := hev
    rcases le_or_gt 0 (j - j') with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have k1 := key (fun j => Even j) inferInstance
    (fun j j' h1 h2 hne => hsep True j j' (iff_true_intro h1) (iff_true_intro h2) hne)
  have k2 := key (fun j => ¬ Even j) inferInstance
    (fun j j' h1 h2 hne => hsep False j j' (iff_false_intro h1) (iff_false_intro h2) hne)
  have hsplit := Finset.card_filter_add_card_filter_not (s := J) (fun j => Even j)
  rw [← hsplit]
  push_cast
  linarith

end HD2


theorem density : ∃ A C κ : ℝ, 0 < A ∧ 0 < κ ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, 1 - κ ≤ σ →
    Ncount σ T ≤ C * T ^ (A * (1 - σ)) := by
  obtain ⟨κ1, hκ1, c0, A0, hc0, hJ⟩ := HD2.card_J
  obtain ⟨C3, hC3, hwin⟩ := HD2.window
  obtain ⟨η0, hη0, hzf⟩ := zero_free_low
  obtain ⟨C0, hC0⟩ := count_total'
  set κ := min (min κ1 (1 / 10)) (η0 / 2) with hκdef
  have hκ0 : 0 < κ := lt_min (lt_min hκ1 (by norm_num)) (by linarith)
  have hκ1' : κ ≤ κ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ10 : κ ≤ 1 / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have hκη : κ ≤ η0 / 2 := min_le_right _ _
  set L0 := max 2 (1 / κ) with hL0def
  set A2 := |A0| + 1 with hA2
  have hA2pos : 0 < A2 := by positivity
  set Cs := C0 * Real.exp L0 ^ 2 with hCs
  have hexpL0 : 3 ≤ Real.exp L0 := by
    have := Real.add_one_le_exp L0
    have : 2 ≤ L0 := le_max_left _ _
    linarith
  have hCs0 : 0 ≤ Cs := (HD2.Ncount_nonneg _ _).trans (hC0 _ hexpL0)
  set Cb := 6 * c0 * C3 * Real.exp A2 with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨2 * A2, Cs + Cb, κ, by positivity, hκ0, ?_⟩
  intro T hT σ hσ
  have hT1 : 1 ≤ T := by linarith
  -- case σ > 1
  rcases lt_or_ge 1 σ with hσ1 | hσ1
  · rw [HD2.Ncount_eq_zero hσ1]
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (2 * A2 * (1 - σ))
    positivity
  have hexp0 : 0 ≤ 2 * A2 * (1 - σ) := by
    have : 0 ≤ 1 - σ := by linarith
    positivity
  have hTpow : 1 ≤ T ^ (2 * A2 * (1 - σ)) := Real.one_le_rpow hT1 hexp0
  set L := Real.log (T + 3) with hLdef
  have hL1 : 1 ≤ L := HD2.log_T3_ge hT
  have hL0 : 0 < L := by linarith
  rcases lt_or_ge L L0 with hsmall | hbig
  · -- small T
    have hT3 : T + 3 < Real.exp L0 := by
      rw [← Real.log_lt_iff_lt_exp (by linarith)]; exact hsmall
    have h1 : Ncount σ T ≤ Ncount (7 / 10) (Real.exp L0) :=
      HD2.Ncount_mono (by linarith) (by linarith)
    have h2 := hC0 _ hexpL0
    calc Ncount σ T ≤ Cs := h1.trans h2
      _ ≤ Cs * T ^ (2 * A2 * (1 - σ)) := le_mul_of_one_le_right hCs0 hTpow
      _ ≤ (Cs + Cb) * T ^ (2 * A2 * (1 - σ)) := by gcongr; linarith
  -- large T
  have hLκ : 1 ≤ κ * L := by
    have : 1 / κ ≤ L := (le_max_right _ _).trans hbig
    rw [div_le_iff₀ hκ0] at this; linarith
  set lam := max 1 ((1 - σ) * L) with hlamdef
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlamκ : lam ≤ κ * L := max_le hLκ (by
    have : 1 - σ ≤ κ := by linarith
    nlinarith)
  have hlamκ1 : lam ≤ κ1 * L := hlamκ.trans (by nlinarith)
  have hη : lam / L ≤ κ := by rw [div_le_iff₀ hL0]; linarith
  have hη10 : lam / L ≤ 1 / 10 := hη.trans hκ10
  have hσ' : 1 - lam / L ≤ σ := by
    have : (1 - σ) * L ≤ lam := le_max_right _ _
    have : 1 - σ ≤ lam / L := by rw [le_div_iff₀ hL0]; exact this
    linarith
  have him1 : ∀ ρ ∈ zbox σ T, 1 < |ρ.im| := by
    intro ρ hρ
    rw [mem_zbox] at hρ
    by_contra h
    push Not at h
    have := hzf ρ hρ.1 h
    linarith [hρ.2.1]
  -- Ncount ≤ #J * HD2.window bound
  have hmaps : ∀ ρ ∈ zbox σ T, (fun ρ : ℂ => ⌊ρ.im * L⌋) ρ ∈
      (zbox σ T).image (fun ρ => ⌊ρ.im * L⌋) := fun ρ hρ => Finset.mem_image_of_mem _ hρ
  have hN : Ncount σ T ≤ ((((zbox σ T).image (fun ρ => ⌊ρ.im * L⌋)).card : ℕ) : ℝ) *
      (C3 * (2 * lam + 1)) := by
    unfold Ncount
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ (zbox σ T).image (fun ρ => ⌊ρ.im * L⌋),
          ∑ ρ ∈ (zbox σ T).filter (fun ρ => ⌊ρ.im * L⌋ = j), (mult ρ : ℝ)
        ≤ ∑ j ∈ (zbox σ T).image (fun ρ => ⌊ρ.im * L⌋), C3 * (2 * lam + 1) :=
          Finset.sum_le_sum (fun j _ => hwin T hT σ lam hlam1 hη10 hσ' j)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hJb := hJ T hT lam hlam1 hlamκ1 σ hσ' him1
  have hexplam := Real.add_one_le_exp lam
  have hel : Real.exp (A0 * lam) * Real.exp lam ≤ Real.exp (A2 * lam) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := le_abs_self A0
    nlinarith
  have hlamle : lam ≤ 1 + (1 - σ) * L := by
    apply max_le (by nlinarith) (by linarith)
  have hpow : Real.exp ((1 - σ) * L) ≤ T ^ (2 * (1 - σ)) := by
    rw [hLdef, mul_comm, ← Real.rpow_def_of_pos (by linarith)]
    have hT2 : T + 3 ≤ T ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    calc (T + 3) ^ (1 - σ) ≤ (T ^ (2 : ℝ)) ^ (1 - σ) :=
          Real.rpow_le_rpow (by linarith) hT2 (by linarith)
      _ = T ^ (2 * (1 - σ)) := by rw [← Real.rpow_mul (by linarith)]
  have hfin : Real.exp (A2 * lam) ≤ Real.exp A2 * T ^ (2 * A2 * (1 - σ)) := by
    calc Real.exp (A2 * lam) ≤ Real.exp (A2 * (1 + (1 - σ) * L)) :=
          Real.exp_le_exp.2 (by gcongr)
      _ = Real.exp A2 * Real.exp ((1 - σ) * L) ^ A2 := by
          rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp A2 * (T ^ (2 * (1 - σ))) ^ A2 := by gcongr
      _ = Real.exp A2 * T ^ (2 * A2 * (1 - σ)) := by
          rw [← Real.rpow_mul (by linarith)]; congr 2; ring
  have hTp0 : 0 ≤ T ^ (2 * A2 * (1 - σ)) := by positivity
  calc Ncount σ T ≤ _ := hN
    _ ≤ (2 * c0 * Real.exp (A0 * lam)) * (C3 * (2 * lam + 1)) := by
        gcongr
    _ ≤ (2 * c0 * Real.exp (A0 * lam)) * (C3 * (3 * Real.exp lam)) := by
        gcongr; linarith
    _ = 6 * c0 * C3 * (Real.exp (A0 * lam) * Real.exp lam) := by ring
    _ ≤ 6 * c0 * C3 * Real.exp (A2 * lam) := by gcongr
    _ ≤ 6 * c0 * C3 * (Real.exp A2 * T ^ (2 * A2 * (1 - σ))) := by gcongr
    _ = Cb * T ^ (2 * A2 * (1 - σ)) := by rw [hCb]; ring
    _ ≤ (Cs + Cb) * T ^ (2 * A2 * (1 - σ)) := by gcongr; linarith



-- ===== from EB.lean =====


namespace EB

/-! ### Avoidance (pigeonhole) -/

theorem avoid (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |y - s| := by
  set n := S.card with hn
  set d := (b - a) / (2 * ((n : ℝ) + 1)) with hd
  have hn0 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hd0 : 0 < d := div_pos (by linarith) hn0
  have hdn : 2 * ((n : ℝ) + 1) * d = b - a := by rw [hd]; field_simp
  let y : ℕ → ℝ := fun j => a + (2 * (j : ℝ) + 1) * d
  set B := (Finset.range (n + 1)).filter (fun j => ∃ s ∈ S, |y j - s| < d) with hB
  have hBsub : B ⊆ S.biUnion (fun s => (Finset.range (n + 1)).filter (fun j => |y j - s| < d)) := by
    intro j hj
    rw [hB, Finset.mem_filter] at hj
    obtain ⟨hj, s, hs, hjs⟩ := hj
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hj, hjs⟩⟩
  have hcard1 : ∀ s ∈ S,
      ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card ≤ 1 := by
    intro s _
    apply Finset.card_le_one.2
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    have h1 := hi.2
    have h2 := hj.2
    have h3 : |y i - y j| < 2 * d := by
      calc |y i - y j| = |(y i - s) - (y j - s)| := by ring_nf
        _ ≤ |y i - s| + |y j - s| := abs_sub _ _
        _ < 2 * d := by linarith
    have hyij : y i - y j = 2 * d * ((i : ℝ) - j) := by simp only [y]; ring
    rw [hyij, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * d)] at h3
    by_contra hne
    have hz : ((i : ℤ) - j) ≠ 0 := by omega
    have h4 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have := Int.one_le_abs hz
      exact_mod_cast this
    nlinarith
  have hBcard : B.card ≤ n := by
    calc B.card ≤ (S.biUnion (fun s => (Finset.range (n + 1)).filter
          (fun j => |y j - s| < d))).card := Finset.card_le_card hBsub
      _ ≤ ∑ s ∈ S, ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, 1 := Finset.sum_le_sum hcard1
      _ = n := by simp [hn]
  have hlt : B.card < (Finset.range (n + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨j, hj, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjn : (j : ℝ) ≤ n := by
    have := Finset.mem_range.1 hj
    exact_mod_cast Nat.lt_succ_iff.1 this
  refine ⟨y j, ?_, ?_, ?_⟩
  · simp only [y]; have : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) * d := by positivity
    linarith
  · simp only [y]
    have : (2 * (j : ℝ) + 1) * d ≤ 2 * ((n : ℝ) + 1) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0.le; linarith
    linarith
  · intro s hs
    by_contra hlt'
    push Not at hlt'
    exact hjB (Finset.mem_filter.2 ⟨hj, s, hs, hlt'⟩)

/-! ### Counting -/

theorem card_le_sum_mult (F : Finset ℂ) (hF : ∀ u ∈ F, Z u = 0) :
    (F.card : ℝ) ≤ ∑ u ∈ F, (mult u : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro u hu
  have := mult_pos (hF u hu)
  simp only [Nat.cast_one]
  exact_mod_cast this

theorem cover {u : ℂ} (hu : Z u = 0) (hre : 7 / 10 ≤ u.re) (t0 : ℝ) (h1 : t0 ≤ u.im)
    (h2 : u.im ≤ t0 + 3) : ∃ k ∈ Finset.range 16, u ∈ zball (ctr (t0 + k / 5)) := by
  have hlt := Z_re_lt_one hu
  set k := ⌊5 * (u.im - t0) + 1 / 2⌋₊ with hk
  have hk0 : 0 ≤ 5 * (u.im - t0) + 1 / 2 := by linarith
  have hk1 := Nat.floor_le hk0
  have hk2 := Nat.lt_floor_add_one (5 * (u.im - t0) + 1 / 2)
  rw [← hk] at hk1 hk2
  refine ⟨k, ?_, mem_zball.2 ⟨hu, ?_⟩⟩
  · rw [Finset.mem_range]
    have : (k : ℝ) < 16 := by linarith
    exact_mod_cast this
  · rw [mem_closedBall, dist_eq_norm]
    have e : ‖u - ctr (t0 + k / 5)‖ ^ 2 = (u.re - 6 / 5) ^ 2 + (u.im - (t0 + k / 5)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [ctr]; ring
    have h3 : ‖u - ctr (t0 + k / 5)‖ ^ 2 ≤ (11 / 20) ^ 2 := by
      rw [e]; nlinarith
    nlinarith [norm_nonneg (u - ctr (t0 + k / 5))]

/-- Zeros with `Re ≥ 7/10` and `T - 1 ≤ |Im| ≤ T + 2`. -/
def G (T : ℝ) : Finset ℂ := (zbox (7 / 10) (T + 2)).filter (fun u => T - 1 ≤ |u.im|)

theorem card_zball_le {CL : ℝ}
    (hL : ∀ t : ℝ, ∑ u ∈ zball (ctr t), (mult u : ℝ) ≤ CL * Real.log (|t| + 3)) (hCL : 0 < CL)
    {t T : ℝ} (ht : |t| ≤ T + 2) : ((zball (ctr t)).card : ℝ) ≤ CL * Real.log (T + 5) := by
  calc ((zball (ctr t)).card : ℝ) ≤ ∑ u ∈ zball (ctr t), (mult u : ℝ) :=
        card_le_sum_mult _ (fun u hu => (mem_zball.1 hu).1)
    _ ≤ CL * Real.log (|t| + 3) := hL t
    _ ≤ CL * Real.log (T + 5) := by
        apply mul_le_mul_of_nonneg_left _ hCL.le
        apply Real.log_le_log (by positivity) (by linarith)

theorem card_G {CL : ℝ}
    (hL : ∀ t : ℝ, ∑ u ∈ zball (ctr t), (mult u : ℝ) ≤ CL * Real.log (|t| + 3)) (hCL : 0 < CL)
    {T : ℝ} (hT : 3 ≤ T) : ((G T).card : ℝ) ≤ 32 * CL * Real.log (T + 5) := by
  classical
  have hsub : G T ⊆ (Finset.range 16).biUnion
      (fun k : ℕ => zball (ctr (T - 1 + k / 5)) ∪ zball (ctr (-(T + 2) + k / 5))) := by
    intro u hu
    rw [G, Finset.mem_filter, mem_zbox] at hu
    obtain ⟨⟨hZ, hre, him⟩, him'⟩ := hu
    rw [Finset.mem_biUnion]
    rcases le_or_gt 0 u.im with h0 | h0
    · rw [abs_of_nonneg h0] at him him'
      obtain ⟨k, hk, hk'⟩ := cover hZ hre (T - 1) him' (by linarith)
      exact ⟨k, hk, Finset.mem_union_left _ hk'⟩
    · rw [abs_of_neg h0] at him him'
      obtain ⟨k, hk, hk'⟩ := cover hZ hre (-(T + 2)) (by linarith) (by linarith)
      exact ⟨k, hk, Finset.mem_union_right _ hk'⟩
  have hk : ∀ k ∈ Finset.range 16, (((zball (ctr (T - 1 + k / 5)) ∪
      zball (ctr (-(T + 2) + k / 5))).card : ℕ) : ℝ) ≤ 2 * (CL * Real.log (T + 5)) := by
    intro k hk
    have hk' : (k : ℝ) ≤ 15 := by
      have := Finset.mem_range.1 hk
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have a1 := card_zball_le hL hCL (t := T - 1 + k / 5) (T := T)
      (by rw [abs_le]; constructor <;> linarith)
    have a2 := card_zball_le hL hCL (t := -(T + 2) + k / 5) (T := T)
      (by rw [abs_le]; constructor <;> linarith)
    have := Finset.card_union_le (zball (ctr (T - 1 + k / 5))) (zball (ctr (-(T + 2) + k / 5)))
    have : (((zball (ctr (T - 1 + k / 5)) ∪ zball (ctr (-(T + 2) + k / 5))).card : ℕ) : ℝ) ≤
        ((zball (ctr (T - 1 + k / 5))).card : ℝ) + ((zball (ctr (-(T + 2) + k / 5))).card : ℝ) := by
      exact_mod_cast this
    linarith
  calc ((G T).card : ℝ) ≤ (((Finset.range 16).biUnion
      (fun k : ℕ => zball (ctr (T - 1 + k / 5)) ∪ zball (ctr (-(T + 2) + k / 5)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ k ∈ Finset.range 16, ((zball (ctr (T - 1 + k / 5)) ∪
          zball (ctr (-(T + 2) + k / 5))).card) : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range 16, (((zball (ctr (T - 1 + k / 5)) ∪
          zball (ctr (-(T + 2) + k / 5))).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ k ∈ Finset.range 16, 2 * (CL * Real.log (T + 5)) := Finset.sum_le_sum hk
    _ = 32 * CL * Real.log (T + 5) := by simp; ring

/-! ### Pointwise bounds for `Z'/Z` and `Lf` -/

theorem dlog_bound {CL : ℝ} (hland : ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ CL * Real.log (|t| + 3) ∧
    ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤
        CL * Real.log (|t| + 3))
    {t : ℝ} {s : ℂ} (hs : ‖s - ctr t‖ ≤ 1 / 2) (hZ : Z s ≠ 0) {e : ℝ} (he : 0 < e)
    (hdist : ∀ u ∈ zball (ctr t), e ≤ ‖s - u‖) :
    ‖deriv Z s / Z s‖ ≤ CL * Real.log (|t| + 3) * (1 / e + 1) := by
  have h1 := (hland t).2 s hs hZ
  have h2 := (hland t).1
  have h3 : ‖∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤ CL * Real.log (|t| + 3) / e := by
    calc ‖∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖
        ≤ ∑ u ∈ zball (ctr t), ‖(mult u : ℂ) / (s - u)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ zball (ctr t), (mult u : ℝ) / e := by
          apply Finset.sum_le_sum
          intro u hu
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) he (hdist u hu)
      _ = (∑ u ∈ zball (ctr t), (mult u : ℝ)) / e := by rw [Finset.sum_div]
      _ ≤ CL * Real.log (|t| + 3) / e := div_le_div_of_nonneg_right h2 he.le
  calc ‖deriv Z s / Z s‖
      = ‖(deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)) +
          ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ := by rw [sub_add_cancel]
    _ ≤ ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ +
          ‖∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ := norm_add_le _ _
    _ ≤ CL * Real.log (|t| + 3) + CL * Real.log (|t| + 3) / e := add_le_add h1 h3
    _ = CL * Real.log (|t| + 3) * (1 / e + 1) := by ring

theorem Lf_norm_le (s : ℂ) : ‖Lf s‖ ≤ ‖deriv Z s / Z s‖ + 1 / ‖s - 1‖ := by
  unfold Lf
  calc ‖-deriv Z s / Z s + 1 / (s - 1)‖ ≤ ‖-deriv Z s / Z s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
    _ = ‖deriv Z s / Z s‖ + 1 / ‖s - 1‖ := by rw [neg_div, norm_neg, one_div, one_div, norm_inv]

theorem min_pos' {d : ℝ} (hd : 0 < d) : 0 < min d (1 / 50) := lt_min hd (by norm_num)

theorem inv_min_le {d : ℝ} (hd : 0 < d) : 1 / min d (1 / 50) ≤ 1 / d + 50 := by
  rcases min_choice d (1 / 50) with h | h <;> rw [h]
  · have : 0 < 1 / d := by positivity
    linarith
  · have : 0 < 1 / d := by positivity
    norm_num; linarith

theorem Lf_left {CL : ℝ} (hland : ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ CL * Real.log (|t| + 3) ∧
    ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤
        CL * Real.log (|t| + 3)) (hCL : 0 < CL)
    {T σ1 d1 : ℝ} (hT : 3 ≤ T) (hσ1 : 18 / 25 ≤ σ1) (hσ1' : σ1 ≤ 3 / 4) (hd1 : 0 < d1)
    (hav : ∀ u ∈ zbox (7 / 10) (T + 2), d1 ≤ |σ1 - u.re|) {t : ℝ} (ht : |t| ≤ T + 1) :
    ‖Lf (σ1 + t * I)‖ ≤ CL * Real.log (T + 4) * (1 / min d1 (1 / 50) + 1) + 4 := by
  set s : ℂ := σ1 + t * I with hs
  have sre : s.re = σ1 := by simp [hs]
  have sim : s.im = t := by simp [hs]
  have hZ : Z s ≠ 0 := by
    intro h
    have := hav s (mem_zbox.2 ⟨h, by rw [sre]; linarith, by rw [sim]; linarith⟩)
    rw [sre, sub_self, abs_zero] at this
    linarith
  have hctr : ‖s - ctr t‖ ≤ 1 / 2 := by
    have : s - ctr t = ((σ1 - 6 / 5 : ℝ) : ℂ) := by simp [hs, ctr]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist : ∀ u ∈ zball (ctr t), min d1 (1 / 50) ≤ ‖s - u‖ := by
    intro u hu
    obtain ⟨hZu, hu⟩ := mem_zball.1 hu
    rw [mem_closedBall, dist_eq_norm] at hu
    have hre1 := Complex.abs_re_le_norm (s - u)
    rw [Complex.sub_re, sre] at hre1
    by_cases h7 : 7 / 10 ≤ u.re
    · have him := Complex.abs_im_le_norm (u - ctr t)
      rw [Complex.sub_im, ctr_im] at him
      have him2 : |u.im| ≤ T + 2 := by
        rw [abs_le] at ht him ⊢; constructor <;> linarith
      have := hav u (mem_zbox.2 ⟨hZu, h7, him2⟩)
      exact (min_le_left _ _).trans (this.trans hre1)
    · push Not at h7
      have : (1 / 50 : ℝ) ≤ |σ1 - u.re| := by
        rw [abs_of_pos (by linarith)]; linarith
      exact (min_le_right _ _).trans (this.trans hre1)
  have h1 := dlog_bound hland hctr hZ (min_pos' hd1) hdist
  have hlog : Real.log (|t| + 3) ≤ Real.log (T + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hpos : 0 ≤ 1 / min d1 (1 / 50) + 1 := by have := min_pos' hd1; positivity
  have h2 : CL * Real.log (|t| + 3) * (1 / min d1 (1 / 50) + 1) ≤
      CL * Real.log (T + 4) * (1 / min d1 (1 / 50) + 1) := by
    apply mul_le_mul_of_nonneg_right _ hpos
    exact mul_le_mul_of_nonneg_left hlog hCL.le
  have h3 : 1 / ‖s - 1‖ ≤ 4 := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, sre, Complex.one_re, abs_of_neg (by linarith)] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith [Lf_norm_le s]

theorem Lf_horiz {CL : ℝ} (hland : ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ CL * Real.log (|t| + 3) ∧
    ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤
        CL * Real.log (|t| + 3)) (hCL : 0 < CL)
    {T T' σ1 d2 σ : ℝ} (hT : 3 ≤ T) (hT1 : T ≤ T') (hT2 : T' ≤ T + 1) (hσ1 : 18 / 25 ≤ σ1)
    (hσ : σ1 ≤ σ) (hσ' : σ ≤ 11 / 10) (hd2 : 0 < d2)
    (hav : ∀ u ∈ G T, d2 ≤ |T' - u.im| ∧ d2 ≤ |T' + u.im|) {τ : ℝ} (hτ : τ = T' ∨ τ = -T') :
    ‖Lf (σ + τ * I)‖ ≤ CL * Real.log (T + 4) * (1 / min d2 (1 / 50) + 1) + 1 := by
  set s : ℂ := σ + τ * I with hs
  have sre : s.re = σ := by simp [hs]
  have sim : s.im = τ := by simp [hs]
  have habs : |τ| = T' := by
    rcases hτ with h | h <;> rw [h] <;> simp [abs_of_pos (by linarith : (0:ℝ) < T')]
  have hkey : ∀ u ∈ G T, d2 ≤ |τ - u.im| := by
    intro u hu
    rcases hτ with h | h
    · rw [h]; exact (hav u hu).1
    · rw [h, show -T' - u.im = -(T' + u.im) by ring, abs_neg]; exact (hav u hu).2
  have hZ : Z s ≠ 0 := by
    intro h
    have hG : s ∈ G T := by
      rw [G, Finset.mem_filter, mem_zbox, sim, habs]
      exact ⟨⟨h, by rw [sre]; linarith, by linarith⟩, by linarith⟩
    have := hkey s hG
    rw [sim, sub_self, abs_zero] at this
    linarith
  have hctr : ‖s - ctr τ‖ ≤ 1 / 2 := by
    have : s - ctr τ = ((σ - 6 / 5 : ℝ) : ℂ) := by simp [hs, ctr]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdist : ∀ u ∈ zball (ctr τ), min d2 (1 / 50) ≤ ‖s - u‖ := by
    intro u hu
    obtain ⟨hZu, hu⟩ := mem_zball.1 hu
    rw [mem_closedBall, dist_eq_norm] at hu
    by_cases h7 : 7 / 10 ≤ u.re
    · have him := Complex.abs_im_le_norm (u - ctr τ)
      rw [Complex.sub_im, ctr_im] at him
      have him1 : |u.im| ≤ T + 2 := by
        have := abs_sub_abs_le_abs_sub u.im τ
        rw [habs] at this; linarith
      have him2 : T - 1 ≤ |u.im| := by
        have := abs_sub_abs_le_abs_sub τ u.im
        rw [habs, abs_sub_comm] at this; linarith
      have hG : u ∈ G T := by
        rw [G, Finset.mem_filter, mem_zbox]; exact ⟨⟨hZu, h7, him1⟩, him2⟩
      have him3 := Complex.abs_im_le_norm (s - u)
      rw [Complex.sub_im, sim] at him3
      exact (min_le_left _ _).trans ((hkey u hG).trans him3)
    · push Not at h7
      have hre1 := Complex.abs_re_le_norm (s - u)
      rw [Complex.sub_re, sre] at hre1
      have : (1 / 50 : ℝ) ≤ |σ - u.re| := by
        rw [abs_of_pos (by linarith)]; linarith
      exact (min_le_right _ _).trans (this.trans hre1)
  have h1 := dlog_bound hland hctr hZ (min_pos' hd2) hdist
  have hlog : Real.log (|τ| + 3) ≤ Real.log (T + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hpos : 0 ≤ 1 / min d2 (1 / 50) + 1 := by have := min_pos' hd2; positivity
  have h2 : CL * Real.log (|τ| + 3) * (1 / min d2 (1 / 50) + 1) ≤
      CL * Real.log (T + 4) * (1 / min d2 (1 / 50) + 1) := by
    apply mul_le_mul_of_nonneg_right _ hpos
    exact mul_le_mul_of_nonneg_left hlog hCL.le
  have h3 : 1 / ‖s - 1‖ ≤ 1 := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, sim, Complex.one_im, sub_zero, habs] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith [Lf_norm_le s]

/-! ### Bounds for the Mellin weight `Wk` -/

theorem norm4 (a b c d : ℂ) : ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a - b - c) d
  have h2 := norm_sub_le (a - b) c
  have h3 := norm_sub_le a b
  linarith

theorem Wk_norm_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Wk x δ s‖ ≤ 4 * (x * (1 + δ) ^ 4) ^ s.re / ‖s‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ 1 + δ := by linarith
  have p4 : 1 ≤ (1 + δ) ^ 4 := one_le_pow₀ h1
  have e0 : x ≤ x * (1 + δ) ^ 4 := le_mul_of_one_le_right hx.le p4
  have e1 : x * (1 + δ) ≤ x * (1 + δ) ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    calc 1 + δ = (1 + δ) ^ 1 := (pow_one _).symm
      _ ≤ (1 + δ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have e3 : x * (1 + δ) ^ 3 ≤ x * (1 + δ) ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) hx.le
  have key : ∀ r : ℝ, 0 < r → r ≤ x * (1 + δ) ^ 4 →
      ‖((r : ℝ) : ℂ) ^ s‖ ≤ (x * (1 + δ) ^ 4) ^ s.re := by
    intro r hr hle
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    exact Real.rpow_le_rpow hr.le hle hs
  have hpos1 : 0 < x * (1 + δ) := by positivity
  have hpos3 : 0 < x * (1 + δ) ^ 3 := by positivity
  have hpos4 : 0 < x * (1 + δ) ^ 4 := by positivity
  unfold Wk
  rw [norm_div, norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have k4 := key _ hpos4 le_rfl
  have k3 := key _ hpos3 e3
  have k1 := key _ hpos1 e1
  have k0 := key _ hx e0
  linarith [norm4 (((x * (1 + δ) ^ 4 : ℝ) : ℂ) ^ s) (((x * (1 + δ) ^ 3 : ℝ) : ℂ) ^ s)
    (((x * (1 + δ) : ℝ) : ℂ) ^ s) (((x : ℝ) : ℂ) ^ s)]

theorem x3_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) :
    x * (1 + δ) ^ 4 ≤ 2 * x := by
  have h : (1 + δ) ^ 4 ≤ (11 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have := mul_le_mul_of_nonneg_left h hx
  nlinarith

theorem x3_rpow_left {x δ σ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10) (hσ : 0 ≤ σ)
    (hσ' : σ ≤ 3 / 4) : (x * (1 + δ) ^ 4) ^ σ ≤ 2 * x ^ ((3 : ℝ) / 4) := by
  have hx0 : 0 ≤ x := by linarith
  have h3 := x3_le hx0 hδ hδ'
  calc (x * (1 + δ) ^ 4) ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by positivity) h3 hσ
    _ ≤ (2 * x) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ'
    _ = 2 ^ ((3 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := Real.mul_rpow (by norm_num) hx0
    _ ≤ 2 * x ^ ((3 : ℝ) / 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

theorem log_ge_ten {x : ℝ} (hx : Real.exp 10 ≤ x) : 10 ≤ Real.log x := by
  have := Real.log_le_log (Real.exp_pos 10) hx
  rwa [Real.log_exp] at this

theorem two_le_of_exp {x : ℝ} (hx : Real.exp 10 ≤ x) : 2 ≤ x := by
  have := Real.add_one_le_exp 10
  linarith

theorem x3_rpow_horiz {x δ σ : ℝ} (hx : Real.exp 10 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 + 1 / Real.log x) : (x * (1 + δ) ^ 4) ^ σ ≤ 16 * x := by
  have hx2 := two_le_of_exp hx
  have hx0 : 0 < x := by linarith
  have hlog := log_ge_ten hx
  have hlpos : 0 < Real.log x := by linarith
  have hlne : Real.log x ≠ 0 := hlpos.ne'
  have h3 := x3_le hx0.le hδ hδ'
  have h3' : 0 ≤ x * (1 + δ) ^ 4 := by positivity
  have hexp : Real.exp 2 ≤ 8 := by
    have he := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hpow : (x ^ 2) ^ (1 / Real.log x) = Real.exp 2 := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    push_cast
    field_simp
  calc (x * (1 + δ) ^ 4) ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow h3' h3 hσ
    _ ≤ (2 * x) ^ (1 + 1 / Real.log x) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ'
    _ = (2 * x) * (2 * x) ^ (1 / Real.log x) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ (2 * x) * (x ^ 2) ^ (1 / Real.log x) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
    _ = (2 * x) * Real.exp 2 := by rw [hpow]
    _ ≤ 16 * x := by nlinarith

/-! ### Edge integrals -/

theorem left_int {x δ σ1 T' L : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10)
    (hσ1 : 18 / 25 ≤ σ1) (hσ1' : σ1 ≤ 3 / 4) (hT' : 0 ≤ T') (hL : 0 ≤ L)
    (hLf : ∀ y : ℝ, |y| ≤ T' → ‖Lf (σ1 + y * I)‖ ≤ L) :
    ‖∫ y : ℝ in (-T')..T', Wk x δ (σ1 + y * I) * Lf (σ1 + y * I)‖ ≤
      45 * x ^ ((3 : ℝ) / 4) * L := by
  have hσ0 : 0 < σ1 := by linarith
  have hx0 : 0 ≤ x := by linarith
  set K := 8 * x ^ ((3 : ℝ) / 4) * L with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ y : ℝ, |y| ≤ T' → ‖Wk x δ (σ1 + y * I) * Lf (σ1 + y * I)‖ ≤
      K / σ1 * (σ1 / (y ^ 2 + σ1 ^ 2)) := by
    intro y hy
    have hre : ((σ1 : ℂ) + y * I).re = σ1 := by simp
    have hn : ‖(σ1 : ℂ) + y * I‖ ^ 2 = y ^ 2 + σ1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hW := Wk_norm_le (x := x) (δ := δ) (by linarith) hδ.le (s := σ1 + y * I)
      (by rw [hre]; linarith)
    rw [hre, hn] at hW
    have hx3 := x3_rpow_left hx hδ.le hδ' hσ0.le hσ1'
    have hpos : 0 < y ^ 2 + σ1 ^ 2 := by positivity
    rw [norm_mul]
    calc ‖Wk x δ (σ1 + y * I)‖ * ‖Lf (σ1 + y * I)‖
        ≤ (8 * x ^ ((3 : ℝ) / 4) / (y ^ 2 + σ1 ^ 2)) * L := by
          apply mul_le_mul _ (hLf y hy) (norm_nonneg _) (by positivity)
          calc _ ≤ 4 * (x * (1 + δ) ^ 4) ^ σ1 / (y ^ 2 + σ1 ^ 2) := hW
            _ ≤ 4 * (2 * x ^ ((3 : ℝ) / 4)) / (y ^ 2 + σ1 ^ 2) := by gcongr
            _ = _ := by ring
      _ = K / σ1 * (σ1 / (y ^ 2 + σ1 ^ 2)) := by rw [hK]; field_simp
  have hint : ∫ y : ℝ in (-T')..T', K / σ1 * (σ1 / (y ^ 2 + σ1 ^ 2)) =
      K / σ1 * (2 * Real.arctan (T' / σ1)) := by
    rw [intervalIntegral.integral_const_mul, integral_b_div_sq_add_sq hσ0]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (g := fun y : ℝ => K / σ1 * (σ1 / (y ^ 2 + σ1 ^ 2))) (by linarith : -T' ≤ T')
    (Filter.Eventually.of_forall (fun y hy => hpt y (by rw [abs_le]; exact ⟨hy.1.le, hy.2⟩)))
    (by
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_const
      apply Continuous.div continuous_const (by fun_prop)
      intro y; positivity)
  beta_reduce at hle
  rw [hint] at hle
  have harc := Real.arctan_lt_pi_div_two (T' / σ1)
  have hpi := Real.pi_le_four
  have hXL : 0 ≤ x ^ ((3 : ℝ) / 4) * L := by positivity
  calc _ ≤ K / σ1 * (2 * Real.arctan (T' / σ1)) := hle
    _ ≤ K / σ1 * 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ ≤ 45 * x ^ ((3 : ℝ) / 4) * L := by
        rw [hK, div_mul_eq_mul_div, div_le_iff₀ hσ0]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 45 * σ1 - 32) hXL]

theorem horiz_int {x δ σ1 τ T Lh : ℝ} (hx : Real.exp 10 ≤ x) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10)
    (hσ1 : 18 / 25 ≤ σ1) (hσ1' : σ1 ≤ 3 / 4) (hT : 3 ≤ T) (hτ : T ≤ |τ|) (hL : 0 ≤ Lh)
    (hLf : ∀ σ : ℝ, σ1 ≤ σ → σ ≤ 1 + 1 / Real.log x → ‖Lf (σ + τ * I)‖ ≤ Lh) :
    ‖∫ σ : ℝ in σ1..(1 + 1 / Real.log x), Wk x δ (σ + τ * I) * Lf (σ + τ * I)‖ ≤
      64 * x * Lh / T ^ 2 := by
  have hlog := log_ge_ten hx
  have hx0 : 0 < x := by linarith [two_le_of_exp hx]
  have hinv : 0 < 1 / Real.log x := by positivity
  have hinv' : 1 / Real.log x ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc1 : σ1 ≤ 1 + 1 / Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hpt : ∀ σ ∈ Ι σ1 (1 + 1 / Real.log x),
      ‖Wk x δ (σ + τ * I) * Lf (σ + τ * I)‖ ≤ 64 * x * Lh / T ^ 2 := by
    intro σ hσ
    rw [Set.uIoc_of_le hc1] at hσ
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hn : T ^ 2 ≤ ‖(σ : ℂ) + τ * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + τ * I)
      rw [him] at this
      exact pow_le_pow_left₀ hT0.le (hτ.trans this) 2
    have hW := Wk_norm_le hx0 hδ.le (s := σ + τ * I) (by rw [hre]; linarith [hσ.1])
    rw [hre] at hW
    have hx3 := x3_rpow_horiz hx hδ.le hδ' (σ := σ) (by linarith [hσ.1]) hσ.2
    have hx3' : 0 ≤ (x * (1 + δ) ^ 4) ^ σ := by positivity
    rw [norm_mul]
    calc ‖Wk x δ (σ + τ * I)‖ * ‖Lf (σ + τ * I)‖ ≤ (64 * x / T ^ 2) * Lh := by
          apply mul_le_mul _ (hLf σ hσ.1.le hσ.2) (norm_nonneg _) (by positivity)
          calc _ ≤ 4 * (x * (1 + δ) ^ 4) ^ σ / ‖(σ : ℂ) + τ * I‖ ^ 2 := hW
            _ ≤ 4 * (16 * x) / T ^ 2 := by gcongr
            _ = 64 * x / T ^ 2 := by ring
      _ = _ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs : |1 + 1 / Real.log x - σ1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 64 * x * Lh / T ^ 2 * |1 + 1 / Real.log x - σ1| := this
    _ ≤ 64 * x * Lh / T ^ 2 * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = _ := mul_one _

/-! ### Residue bookkeeping -/

theorem Wk_diffOn {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    DifferentiableOn ℂ (Wk x δ) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hc : ∀ r : ℝ, 0 < r → DifferentiableAt ℂ (fun s : ℂ => ((r : ℝ) : ℂ) ^ s) s :=
    fun r hr => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hr.ne'))
  apply DifferentiableAt.differentiableWithinAt
  have h1 : 0 < x * (1 + δ) := by positivity
  have h3 : 0 < x * (1 + δ) ^ 3 := by positivity
  have h4 : 0 < x * (1 + δ) ^ 4 := by positivity
  exact ((((hc _ h4).sub (hc _ h3)).sub (hc _ h1)).add (hc _ hx)).div
    (differentiableAt_id.pow 2) (pow_ne_zero 2 hs0)

theorem Wk_one (x δ : ℝ) : Wk x δ 1 = ((δ * x * ((1 + δ) ^ 3 - 1) : ℝ) : ℂ) := by
  unfold Wk
  simp only [Complex.cpow_one, one_pow, div_one]
  push_cast
  ring

theorem sum_W_le {x δ σ1 T' T : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hσ1 : 7 / 10 ≤ σ1)
    (hT' : T' ≤ T + 1) :
    ‖∑ ρ ∈ zbox σ1 T', (mult ρ : ℂ) * Wk x δ ρ‖ ≤
      ∑ ρ ∈ zbox (7 / 10) (T + 1),
        (mult ρ : ℝ) * (x ^ (ρ.re - 1) * (δ * x * ((1 + δ) ^ 3 - 1))) := by
  have hA : 0 ≤ δ * x * ((1 + δ) ^ 3 - 1) := by
    have h1 : 1 ≤ (1 + δ) ^ 3 := one_le_pow₀ (by linarith)
    have h2 := mul_pos hδ hx
    nlinarith
  calc _ ≤ ∑ ρ ∈ zbox σ1 T', ‖(mult ρ : ℂ) * Wk x δ ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zbox σ1 T', (mult ρ : ℝ) * (x ^ (ρ.re - 1) * (δ * x * ((1 + δ) ^ 3 - 1))) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hZ, hre, _⟩ := mem_zbox.1 hρ
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (Wk_bound x δ hx hδ ρ (by linarith) (Z_re_lt_one hZ).le) (Nat.cast_nonneg _)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          obtain ⟨hZ, hre, him⟩ := mem_zbox.1 hρ
          exact mem_zbox.2 ⟨hZ, by linarith, by linarith⟩
        · intro ρ _ _
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hx.le _) hA)

theorem bdry_ok {T T' σ1 c d1 d2 : ℝ} (hT : 3 ≤ T) (hT1 : T ≤ T') (hT2 : T' ≤ T + 1)
    (hσ1 : 7 / 10 ≤ σ1) (hσc : σ1 ≤ c) (hc : 1 < c) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hav1 : ∀ u ∈ zbox (7 / 10) (T + 2), d1 ≤ |σ1 - u.re|)
    (hav2 : ∀ u ∈ G T, d2 ≤ |T' - u.im| ∧ d2 ≤ |T' + u.im|) :
    ∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0 := by
  intro z hz hZ
  have hre := Z_re_lt_one hZ
  rcases hz with ⟨hre', him | him⟩ | ⟨him', hre' | hre'⟩
  · rw [Set.uIcc_of_le hσc] at hre'
    have hG : z ∈ G T := by
      rw [G, Finset.mem_filter, mem_zbox, him, abs_neg, abs_of_pos (by linarith)]
      exact ⟨⟨hZ, by linarith [hre'.1], by linarith⟩, by linarith⟩
    have := (hav2 z hG).2
    rw [him, add_neg_cancel, abs_zero] at this
    linarith
  · rw [Set.uIcc_of_le hσc] at hre'
    have hG : z ∈ G T := by
      rw [G, Finset.mem_filter, mem_zbox, him, abs_of_pos (by linarith)]
      exact ⟨⟨hZ, by linarith [hre'.1], by linarith⟩, by linarith⟩
    have := (hav2 z hG).1
    rw [him, sub_self, abs_zero] at this
    linarith
  · rw [Set.uIcc_of_le (by linarith)] at him'
    have hz : z ∈ zbox (7 / 10) (T + 2) :=
      mem_zbox.2 ⟨hZ, by linarith, by rw [abs_le]; constructor <;> linarith [him'.1, him'.2]⟩
    have := hav1 z hz
    rw [hre', sub_self, abs_zero] at this
    linarith
  · linarith

end EB

end OMAHoheisel
