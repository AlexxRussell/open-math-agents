import HoheiselPart5

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

theorem Ncount_nonneg (σ T : ℝ) : 0 ≤ Ncount σ T :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem sum_le_Ncount {F : Finset ℂ} {σ T : ℝ} (hF : F ⊆ zbox σ T) :
    ∑ ρ ∈ F, (mult ρ : ℝ) ≤ Ncount σ T :=
  Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => Nat.cast_nonneg _

/-- Zeros near the line, summed in layers of width `c / log (T+3)`. -/
theorem layer_sum {c A C κ ℓ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hZF : ∀ ρ : ℂ, Z ρ = 0 → ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3))
    (hD : ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, 1 - κ ≤ σ → Ncount σ T ≤ C * T ^ (A * (1 - σ)))
    (hr : Real.exp ((A - ℓ / 2) * c) < 1) {T x : ℝ} (hT : 3 ≤ T) (hx : T ^ ℓ ≤ x)
    (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) :
    ∑ ρ ∈ (zbox (7 / 10) T).filter (fun ρ => 1 - κ ≤ ρ.re), (mult ρ : ℝ) * x ^ (ρ.re - 1) ≤
      |C| * Real.exp (A * c) * (Real.exp ((A - ℓ / 2) * c) / (1 - Real.exp ((A - ℓ / 2) * c))) := by
  set F := (zbox (7 / 10) T).filter (fun ρ => 1 - κ ≤ ρ.re) with hF
  set L := Real.log (T + 3) with hL
  set r := Real.exp ((A - ℓ / 2) * c) with hrdef
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hLT : Real.log T ≤ L := Real.log_le_log hT0 (by linarith)
  have hL0 : 0 < L := hlT.trans_le hLT
  have hLT2 : L ≤ 2 * Real.log T := by
    rw [hL, ← Real.log_rpow hT0]
    apply Real.log_le_log (by linarith)
    have : T ^ (2 : ℝ) = T * T := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hT0]; simp
    rw [this]; nlinarith
  have hx1 : 1 ≤ x := le_trans (Real.one_le_rpow hT1 hℓ) hx
  have hx0 : 0 < x := by linarith
  let jf : ℂ → ℕ := fun ρ => ⌊(1 - ρ.re) * L / c⌋₊
  have hmem : ∀ ρ ∈ F, Z ρ = 0 ∧ 1 - κ ≤ ρ.re ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    rw [hF, Finset.mem_filter, mem_zbox] at hρ
    exact ⟨hρ.1.1, hρ.2, hρ.1.2.2⟩
  have hbeta : ∀ ρ ∈ F, ρ.re ≤ 1 - c / L := by
    intro ρ hρ
    obtain ⟨hz, -, him⟩ := hmem ρ hρ
    have h1 := hZF ρ hz
    have h2 : Real.log (|ρ.im| + 3) ≤ L := Real.log_le_log (by positivity) (by linarith)
    have h3 : 0 < Real.log (|ρ.im| + 3) := Real.log_pos (by linarith [abs_nonneg ρ.im])
    have : c / L ≤ c / Real.log (|ρ.im| + 3) := div_le_div_of_nonneg_left hc.le h3 h2
    linarith
  -- each term
  have hterm : ∀ ρ ∈ F, (mult ρ : ℝ) * x ^ (ρ.re - 1) ≤
      (mult ρ : ℝ) * Real.exp (-(ℓ * c * jf ρ / 2)) := by
    intro ρ hρ
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hj : (jf ρ : ℝ) ≤ (1 - ρ.re) * L / c :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hbeta ρ hρ, div_pos hc hL0]) hL0.le) hc.le)
    have hj' : c * jf ρ / L ≤ 1 - ρ.re := by
      rw [le_div_iff₀ hc] at hj
      rw [div_le_iff₀ hL0]; linarith
    calc x ^ (ρ.re - 1) ≤ x ^ (-(c * jf ρ / L)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ (T ^ ℓ) ^ (-(c * jf ρ / L)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx
            (by have : 0 ≤ c * jf ρ / L := by positivity
                linarith)
      _ = Real.exp (Real.log T * (ℓ * -(c * jf ρ / L))) := by
          rw [← Real.rpow_mul hT0.le, Real.rpow_def_of_pos hT0]
      _ ≤ Real.exp (-(ℓ * c * jf ρ / 2)) := by
          apply Real.exp_le_exp.2
          have hj0 : 0 ≤ ℓ * c * jf ρ := by positivity
          have : Real.log T * (ℓ * -(c * jf ρ / L)) = -(ℓ * c * jf ρ) * (Real.log T / L) := by
            field_simp
          rw [this]
          have : 1 / 2 ≤ Real.log T / L := by rw [le_div_iff₀ hL0]; linarith
          nlinarith
  -- layer count
  have hlayer : ∀ j : ℕ, ∑ ρ ∈ F.filter (fun ρ => jf ρ = j), (mult ρ : ℝ) ≤
      |C| * Real.exp (A * c * (j + 1)) := by
    intro j
    set σj := max (1 - κ) (1 - c * (j + 1) / L)
    have hsub : F.filter (fun ρ => jf ρ = j) ⊆ zbox σj T := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, hk, him⟩ := hmem ρ hρ.1
      rw [mem_zbox]
      refine ⟨hz, max_le hk ?_, him⟩
      have h1 : (1 - ρ.re) * L / c < jf ρ + 1 := Nat.lt_floor_add_one _
      rw [hρ.2, div_lt_iff₀ hc] at h1
      have : 1 - ρ.re < c * (j + 1) / L := by rw [lt_div_iff₀ hL0]; linarith
      linarith
    have hσ : 1 - κ ≤ σj := le_max_left _ _
    have h1 := (sum_le_Ncount hsub).trans (hD T hT σj hσ)
    have h2 : T ^ (A * (1 - σj)) ≤ Real.exp (A * c * (j + 1)) := by
      rw [Real.rpow_def_of_pos hT0]
      apply Real.exp_le_exp.2
      have h3 : 1 - σj ≤ c * (j + 1) / L := by
        have := le_max_right (1 - κ) (1 - c * (j + 1) / L); linarith
      have h4 : 0 ≤ 1 - σj := by
        have : 0 < c * (j + 1) / L := by positivity
        rcases le_total (1 - κ) (1 - c * (j + 1) / L) with h | h
        · rw [show σj = 1 - c * (j + 1) / L from max_eq_right h]; linarith
        · rw [show σj = 1 - κ from max_eq_left h]; linarith
      calc Real.log T * (A * (1 - σj)) ≤ L * (A * (c * (j + 1) / L)) := by
            apply mul_le_mul hLT _ (by positivity) hL0.le
            exact mul_le_mul_of_nonneg_left h3 hA
        _ = A * c * (j + 1) := by field_simp
    calc ∑ ρ ∈ F.filter (fun ρ => jf ρ = j), (mult ρ : ℝ) ≤ C * T ^ (A * (1 - σj)) := h1
      _ ≤ |C| * T ^ (A * (1 - σj)) := by gcongr; exact le_abs_self C
      _ ≤ |C| * Real.exp (A * c * (j + 1)) := by gcongr
  -- assemble
  have hjrange : ∀ ρ ∈ F, jf ρ ∈ Finset.Ico 1 (⌊κ * L / c⌋₊ + 1) := by
    intro ρ hρ
    rw [Finset.mem_Ico]
    constructor
    · apply Nat.le_floor
      have := hbeta ρ hρ
      rw [Nat.cast_one, le_div_iff₀ hc]
      have : c / L * L = c := by field_simp
      nlinarith
    · rw [Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      have := (hmem ρ hρ).2.1
      gcongr
      linarith
  calc ∑ ρ ∈ F, (mult ρ : ℝ) * x ^ (ρ.re - 1)
      ≤ ∑ ρ ∈ F, (mult ρ : ℝ) * Real.exp (-(ℓ * c * jf ρ / 2)) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.Ico 1 (⌊κ * L / c⌋₊ + 1),
          ∑ ρ ∈ F.filter (fun ρ => jf ρ = j), (mult ρ : ℝ) * Real.exp (-(ℓ * c * jf ρ / 2)) :=
        (Finset.sum_fiberwise_of_maps_to hjrange _).symm
    _ = ∑ j ∈ Finset.Ico 1 (⌊κ * L / c⌋₊ + 1),
          (∑ ρ ∈ F.filter (fun ρ => jf ρ = j), (mult ρ : ℝ)) * Real.exp (-(ℓ * c * j / 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [(Finset.mem_filter.1 hρ).2]
    _ ≤ ∑ j ∈ Finset.Ico 1 (⌊κ * L / c⌋₊ + 1),
          |C| * Real.exp (A * c * (j + 1)) * Real.exp (-(ℓ * c * j / 2)) := by
        gcongr with j hj
        exact hlayer j
    _ = |C| * Real.exp (A * c) * ∑ j ∈ Finset.Ico 1 (⌊κ * L / c⌋₊ + 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hrdef, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ |C| * Real.exp (A * c) * (r ^ 1 / (1 - r)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le hr
    _ = _ := by rw [pow_one]

theorem zero_sum_small : ∃ ℓ0 T0 : ℝ, 0 < ℓ0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ x : ℝ, T ^ ℓ0 ≤ x →
    ∑ ρ ∈ zbox (7 / 10) T, (mult ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 8 := by
  obtain ⟨c, hc, hZF⟩ := zero_free'
  obtain ⟨A, C, κ, hA, hκ, hD⟩ := density
  obtain ⟨C', hC'⟩ := count_total'
  set K : ℝ := |C| * Real.exp (A * c) with hK
  have hK0 : 0 ≤ K := by positivity
  -- choose ℓ0 with (ℓ0/2 - A) c ≥ log (32 (K+1)) + 1 and ℓ0 κ ≥ 3
  set ℓ0 : ℝ := 2 * A + 2 * (Real.log (32 * (K + 1)) + 1) / c + 3 / κ with hℓ0
  have hlog0 : 0 ≤ Real.log (32 * (K + 1)) := Real.log_nonneg (by linarith)
  have hℓ0pos : 0 < ℓ0 := by positivity
  have hℓκ : 3 ≤ ℓ0 * κ := by
    have : 3 / κ * κ = 3 := by field_simp
    have h1 : 0 ≤ (2 * A + 2 * (Real.log (32 * (K + 1)) + 1) / c) * κ := by positivity
    nlinarith
  have hexp : Real.log (32 * (K + 1)) + 1 ≤ (ℓ0 / 2 - A) * c := by
    have : (ℓ0 / 2 - A) * c = Real.log (32 * (K + 1)) + 1 + 3 / κ / 2 * c := by
      rw [hℓ0]; field_simp; ring
    rw [this]; have : 0 ≤ 3 / κ / 2 * c := by positivity
    linarith
  set r := Real.exp ((A - ℓ0 / 2) * c) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hrle : r ≤ Real.exp (-1) / (32 * (K + 1)) := by
    rw [hr, le_div_iff₀ (by positivity), ← Real.exp_log (by positivity : (0:ℝ) < 32 * (K + 1)),
      ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have he1 : Real.exp (-1) < 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hr12 : r ≤ 1 / 2 := by
    have : Real.exp (-1) / (32 * (K + 1)) ≤ Real.exp (-1) :=
      div_le_self (Real.exp_pos _).le (by linarith)
    linarith
  have hr1 : r < 1 := by linarith
  refine ⟨ℓ0, 16 * (|C'| + 1) + 3, hℓ0pos, fun T hT x hx => ?_⟩
  have hT3 : 3 ≤ T := by linarith [abs_nonneg C']
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hx1 : 1 ≤ x := le_trans (Real.one_le_rpow hT1 hℓ0pos.le) hx
  have hx0 : 0 < x := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (zbox (7 / 10) T) (fun ρ => 1 - κ ≤ ρ.re)]
  have h2 := layer_sum hc hκ hZF hD hr1 hT3 hx hℓ0pos.le hA.le
  have h2' : K * (r / (1 - r)) ≤ 1 / 16 := by
    have h1r : r / (1 - r) ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hr0, hr12]
    have hKr : K * (2 * r) ≤ 1 / 16 := by
      have : K * r ≤ (K + 1) * (Real.exp (-1) / (32 * (K + 1))) := by
        apply mul_le_mul (by linarith) hrle hr0.le (by linarith)
      have e : (K + 1) * (Real.exp (-1) / (32 * (K + 1))) = Real.exp (-1) / 32 := by
        field_simp
      nlinarith
    calc K * (r / (1 - r)) ≤ K * (2 * r) := mul_le_mul_of_nonneg_left h1r hK0
      _ ≤ 1 / 16 := hKr
  have h1 : ∑ ρ ∈ (zbox (7 / 10) T).filter (fun ρ => ¬ 1 - κ ≤ ρ.re),
      (mult ρ : ℝ) * x ^ (ρ.re - 1) ≤ 1 / 16 := by
    have hxk : x ^ (-κ) ≤ T ^ (-(3 : ℝ)) := by
      calc x ^ (-κ) ≤ (T ^ ℓ0) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
        _ = T ^ (-(ℓ0 * κ)) := by rw [← Real.rpow_mul hT0.le]; ring_nf
        _ ≤ T ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    calc ∑ ρ ∈ (zbox (7 / 10) T).filter (fun ρ => ¬ 1 - κ ≤ ρ.re), (mult ρ : ℝ) * x ^ (ρ.re - 1)
        ≤ ∑ ρ ∈ (zbox (7 / 10) T).filter (fun ρ => ¬ 1 - κ ≤ ρ.re), (mult ρ : ℝ) * T ^ (-(3 : ℝ)) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [Finset.mem_filter] at hρ
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hρ.2])).trans hxk
      _ = (∑ ρ ∈ (zbox (7 / 10) T).filter (fun ρ => ¬ 1 - κ ≤ ρ.re), (mult ρ : ℝ)) *
            T ^ (-(3 : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ Ncount (7 / 10) T * T ^ (-(3 : ℝ)) := by
          gcongr; exact sum_le_Ncount (Finset.filter_subset _ _)
      _ ≤ C' * T ^ 2 * T ^ (-(3 : ℝ)) := by gcongr; exact hC' T hT3
      _ = C' / T := by
          rw [Real.rpow_neg hT0.le, ← Real.rpow_natCast, mul_assoc, ← div_eq_mul_inv,
            ← Real.rpow_sub hT0]
          norm_num; rw [Real.rpow_neg_one]; ring
      _ ≤ 1 / 16 := by
          rw [div_le_iff₀ hT0]
          have := le_abs_self C'; nlinarith
  linarith


end OMAHoheisel
