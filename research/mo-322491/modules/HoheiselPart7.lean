import HoheiselPart6

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

/-- Hoheisel-type short-interval prime statement. -/
def Hoheisel : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
    ∃ p : ℕ, p.Prime ∧ m < p ∧ (p : ℝ) ≤ m + (m : ℝ) ^ θ

theorem trap (a l : ℝ) (hl : 0 ≤ l) :
    max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 ≤ l ∧
    (0 ≤ a → max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 = 0) ∧
    (a ≤ -(4 * l) → max (a + 4 * l) 0 - max (a + 3 * l) 0 - max (a + l) 0 + max a 0 = 0) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
  · simp only [max_def]; split_ifs <;> linarith

theorem lp_mul_pow {y q : ℝ} (hy : 0 < y) (hq : 0 < q) (k : ℕ) :
    lp (y * q ^ k) = max (Real.log y + k * Real.log q) 0 := by
  unfold lp; rw [Real.log_mul hy.ne' (pow_pos hq k).ne', Real.log_pow]

theorem gw_eq {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) :
    gw x δ u = max (Real.log (x / u) + 4 * Real.log (1 + δ)) 0
      - max (Real.log (x / u) + 3 * Real.log (1 + δ)) 0
      - max (Real.log (x / u) + Real.log (1 + δ)) 0 + max (Real.log (x / u)) 0 := by
  have hxu : 0 < x / u := div_pos hx hu
  have hq : (0 : ℝ) < 1 + δ := by linarith
  have e4 : x * (1 + δ) ^ 4 / u = x / u * (1 + δ) ^ 4 := by ring
  have e3 : x * (1 + δ) ^ 3 / u = x / u * (1 + δ) ^ 3 := by ring
  have e1 : x * (1 + δ) / u = x / u * (1 + δ) ^ 1 := by ring
  unfold gw
  rw [e4, e3, e1, lp_mul_pow hxu hq, lp_mul_pow hxu hq, lp_mul_pow hxu hq]
  simp [lp]

theorem gw_le {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) : gw x δ u ≤ δ := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + δ)]
  linarith [(trap (Real.log (x / u)) _ hl).1]

theorem gw_zero_left {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u) (h : u ≤ x) :
    gw x δ u = 0 := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  exact (trap _ _ hl).2.1 (Real.log_nonneg (by rw [le_div_iff₀ hu]; linarith))

theorem gw_zero_right {x δ u : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hu : 0 < u)
    (h : x * (1 + δ) ^ 4 ≤ u) : gw x δ u = 0 := by
  rw [gw_eq hx hδ hu]
  have hl : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  apply (trap _ _ hl).2.2
  have hq : (0 : ℝ) < (1 + δ) ^ 4 := by positivity
  have : x / u ≤ ((1 + δ) ^ 4)⁻¹ := by
    rw [div_le_iff₀ hu, ← div_eq_inv_mul, le_div_iff₀ hq]; linarith
  have := Real.log_le_log (div_pos hx hu) this
  rw [Real.log_inv, Real.log_pow] at this
  push_cast at this
  linarith

/-- Numbers `≤ N` that are prime powers but not primes. -/
theorem card_pp_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  calc ((Finset.range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card
      ≤ ((Finset.range (Nat.sqrt N + 1) ×ˢ Finset.range (Nat.log 2 N + 1)).image
          (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        obtain ⟨hnN, ⟨p, k, hp, hk, rfl⟩, hnp⟩ := hn
        have hp' := hp.nat_prime
        have hk2 : 2 ≤ k := by
          rcases Nat.lt_or_ge k 2 with h | h
          · interval_cases k
            simp at hnp; exact absurd hp' hnp
          · exact h
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
        refine ⟨(p, k), ⟨?_, ?_⟩, rfl⟩
        · rw [Nat.lt_succ_iff, Nat.le_sqrt]
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ k := Nat.pow_le_pow_right hp'.pos hk2
            _ ≤ N := by omega
        · rw [Nat.lt_succ_iff]
          apply Nat.le_log_of_pow_le (by norm_num)
          calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
            _ ≤ N := by omega
    _ ≤ _ := Finset.card_image_le.trans (by simp)

theorem log_le_rpow_ev {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ≤ x ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hp : 0 ≤ x ^ ε := by positivity
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  calc K * Real.log x ≤ (|K| + 1) * Real.log x := by nlinarith
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * x ^ ε) := by gcongr
    _ = x ^ ε := by field_simp

theorem pp_bound_ev {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 60) : ∀ᶠ x : ℝ in atTop,
    Real.log (2 * x) * ((Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) <
      x ^ (1 - η) / 5 := by
  have hε : 0 < (1 / 2 - η) / 2 := by linarith
  filter_upwards [log_le_rpow_ev hε 13, eventually_ge_atTop (4 : ℝ)] with x hx hx4
  have hx0 : 0 < x := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hlx0 : 0 < Real.log x := by linarith
  have h2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']; linarith
  have h2x0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt (2 * x) + 1 ≤ 3 * x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg x]
    have h2 : 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
    linarith
  have hq : Real.log (2 * x) / Real.log 2 + 1 ≤ 5 * Real.log x := by
    rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hlx0 (by linarith : (0:ℝ) < Real.log 2 - 0.69)]
  have hpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - η) = x ^ (1 - η) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hx' : (13 * Real.log x) ^ 2 ≤ x ^ ((1 / 2 - η) / 2) * x ^ ((1 / 2 - η) / 2) := by
    nlinarith
  rw [← Real.rpow_add hx0] at hx'
  have hhalf : 0 < x ^ (1 / 2 : ℝ) := by positivity
  calc Real.log (2 * x) * ((Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1))
      ≤ (2 * Real.log x) * ((3 * x ^ (1 / 2 : ℝ)) * (5 * Real.log x)) := by
        gcongr
    _ = 30 * Real.log x ^ 2 * x ^ (1 / 2 : ℝ) := by ring
    _ < 169 / 5 * Real.log x ^ 2 * x ^ (1 / 2 : ℝ) := by
        have : 0 < Real.log x ^ 2 * x ^ (1 / 2 : ℝ) := by positivity
        nlinarith
    _ ≤ x ^ (1 / 2 - η) / 5 * x ^ (1 / 2 : ℝ) := by
        have : (1 / 2 - η) / 2 + (1 / 2 - η) / 2 = 1 / 2 - η := by ring
        rw [this] at hx'
        gcongr
        nlinarith
    _ = x ^ (1 - η) / 5 := by rw [← hpow]; ring


/-- Hoheisel's theorem in counting form. -/
def HoheiselCount : Prop :=
  ∃ θ : ℝ, θ < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m →
    c * (m : ℝ) ^ θ / Real.log m ≤
      (((Finset.Ioc m (m + ⌊(m : ℝ) ^ θ⌋₊)).filter Nat.Prime).card : ℝ)

set_option maxHeartbeats 1000000 in
theorem hoheisel_count : HoheiselCount := by
  obtain ⟨C, X0, hE⟩ := explicit_ineq
  obtain ⟨ℓ0, T0, hℓ0, hS⟩ := zero_sum_small
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 60 ∧ 3 * η * ℓ0 ≤ 1 / 2 := by
    refine ⟨min (1 / 60) (1 / (6 * ℓ0)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h := min_le_right (1 / 60 : ℝ) (1 / (6 * ℓ0))
    calc 3 * min (1 / 60) (1 / (6 * ℓ0)) * ℓ0 ≤ 3 * (1 / (6 * ℓ0)) * ℓ0 := by gcongr
      _ = 1 / 2 := by field_simp; ring
  -- eventual conditions
  have c3 : ∀ᶠ x : ℝ in atTop, 3 ≤ x ^ (3 * η) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop 3
  have c4 : ∀ᶠ x : ℝ in atTop, T0 ≤ x ^ (3 * η) + 1 :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_rpow_atTop (by linarith))).eventually_ge_atTop T0
  have c5 : ∀ᶠ x : ℝ in atTop, (x ^ (3 * η) + 1) ^ ℓ0 ≤ x := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
      ((2 : ℝ) ^ ℓ0)
    filter_upwards [h, c3, eventually_ge_atTop (1 : ℝ)] with x hx h3 hx1
    have hx0 : 0 < x := by linarith
    have h1 : x ^ (3 * η) + 1 ≤ 2 * x ^ (3 * η) := by linarith
    calc (x ^ (3 * η) + 1) ^ ℓ0 ≤ (2 * x ^ (3 * η)) ^ ℓ0 := by gcongr
      _ = 2 ^ ℓ0 * x ^ (3 * η * ℓ0) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
          exact mul_le_mul hx (Real.rpow_le_rpow_of_exponent_le hx1 hη2) (by positivity)
            (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  have c6 : ∀ᶠ x : ℝ in atTop,
      C * (x ^ (3 * η)) ^ 3 * x ^ ((3 : ℝ) / 4) ≤ (x ^ (-η) / 5) ^ 2 * x / 4 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (100 * (|C| + 1))))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have e1 : (x ^ (3 * η)) ^ 3 * x ^ ((3 : ℝ) / 4) = x ^ (9 * η + 3 / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; push_cast; ring_nf
    have e2 : (x ^ (-η) / 5) ^ 2 * x / 4 = x ^ (1 - 2 * η) / 100 := by
      have h2 : (x ^ (-η)) ^ 2 * x = x ^ (1 - 2 * η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add_one hx0.ne']
        push_cast; ring_nf
      rw [div_pow, ← h2]; ring
    have e3 : x ^ (9 * η + 3 / 4) ≤ x ^ (1 - 2 * η) * x ^ (-(1 / 15 : ℝ)) := by
      rw [← Real.rpow_add hx0]; apply Real.rpow_le_rpow_of_exponent_le hx1; linarith
    rw [mul_assoc, e1, e2]
    have hp : 0 ≤ x ^ (9 * η + 3 / 4) := by positivity
    have hq : 0 ≤ x ^ (1 - 2 * η) := by positivity
    calc C * x ^ (9 * η + 3 / 4) ≤ (|C| + 1) * x ^ (9 * η + 3 / 4) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hp
      _ ≤ (|C| + 1) * (x ^ (1 - 2 * η) * x ^ (-(1 / 15 : ℝ))) := by gcongr
      _ ≤ (|C| + 1) * (x ^ (1 - 2 * η) * (1 / (100 * (|C| + 1)))) := by gcongr
      _ = x ^ (1 - 2 * η) / 100 := by field_simp
  have c7 : ∀ᶠ x : ℝ in atTop, C * x * Real.log x / x ^ (3 * η) ≤ (x ^ (-η) / 5) ^ 2 * x / 4 := by
    filter_upwards [log_le_rpow_ev hη0 (100 * C), eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have e : (x ^ (-η) / 5) ^ 2 * x / 4 = x * x ^ η / (100 * x ^ (3 * η)) := by
      have : (x ^ (-η)) ^ 2 * x ^ (3 * η) = x ^ η := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; push_cast; ring_nf
      field_simp; rw [← this]; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ x * x ^ (3 * η) := by positivity
    nlinarith
  have c8 : ∀ᶠ x : ℝ in atTop,
      C * x * Real.log (x ^ (3 * η)) ^ 2 / (x ^ (3 * η)) ^ 2 ≤ (x ^ (-η) / 5) ^ 2 * x / 4 := by
    filter_upwards [log_le_rpow_ev hη0 (30 * η * (|C| + 1)), eventually_ge_atTop (1 : ℝ)]
      with x hx hx1
    have hx0 : 0 < x := by linarith
    rw [Real.log_rpow hx0]
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have e : (x ^ (-η) / 5) ^ 2 * x / 4 = x * (x ^ η) ^ 2 * x ^ (2 * η) / (100 * (x ^ (3 * η)) ^ 2) := by
      have : (x ^ (-η)) ^ 2 * (x ^ (3 * η)) ^ 2 = (x ^ η) ^ 2 * x ^ (2 * η) := by
        simp only [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        push_cast; ring_nf
      have h5 : (x ^ (-η)) ^ 2 = (x ^ η) ^ 2 * x ^ (2 * η) / (x ^ (3 * η)) ^ 2 := by
        rw [eq_div_iff (by positivity)]; exact this
      rw [div_pow, h5]
      generalize x ^ η = a; generalize x ^ (2 * η) = b
      generalize hc : x ^ (3 * η) = c
      have : c ≠ 0 := by rw [← hc]; positivity
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ x ^ (2 * η) := Real.one_le_rpow hx1 (by linarith)
    have hsq : (30 * η * (|C| + 1) * Real.log x) ^ 2 ≤ (x ^ η) ^ 2 := by
      gcongr
    have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have hp : 0 ≤ x * (x ^ (3 * η)) ^ 2 := by positivity
    have hq : 0 ≤ (3 * η * Real.log x) ^ 2 := by positivity
    calc C * x * (3 * η * Real.log x) ^ 2 * (100 * (x ^ (3 * η)) ^ 2)
        ≤ (|C| + 1) * x * (3 * η * Real.log x) ^ 2 * (100 * (x ^ (3 * η)) ^ 2) := by
          gcongr
      _ = (30 * η * (|C| + 1) * Real.log x) ^ 2 * (x * (x ^ (3 * η)) ^ 2) / (|C| + 1) := by
          field_simp; ring
      _ ≤ (30 * η * (|C| + 1) * Real.log x) ^ 2 * (x * (x ^ (3 * η)) ^ 2) := by
          apply div_le_self (by positivity); linarith [abs_nonneg C]
      _ ≤ (x ^ η) ^ 2 * (x * (x ^ (3 * η)) ^ 2) := by gcongr
      _ ≤ x * (x ^ η) ^ 2 * x ^ (2 * η) * (x ^ (3 * η)) ^ 2 := by
          have : 0 ≤ (x ^ η) ^ 2 * (x * (x ^ (3 * η)) ^ 2) := by positivity
          nlinarith
  have c10 : ∀ᶠ x : ℝ in atTop, x ^ (-η) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hη0).eventually (ge_mem_nhds (by norm_num))
  have ev := (eventually_ge_atTop X0).and ((eventually_ge_atTop (4 : ℝ)).and (c3.and (c4.and
    (c5.and (c6.and (c7.and (c8.and (c10.and (pp_bound_ev hη0 hη1)))))))))
  obtain ⟨X, hX⟩ := eventually_atTop.1 ev
  refine ⟨1 - η, by linarith, 1 / 12, by norm_num, ⌈X⌉₊, fun m hm => ?_⟩
  have hxX : X ≤ (m : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hm)
  obtain ⟨h0, h4, h3, h4', h5, h6, h7, h8, h10, h9⟩ := hX _ hxX
  set x : ℝ := (m : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set T : ℝ := x ^ (3 * η) with hT
  set δ : ℝ := x ^ (-η) / 5 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 10 := by rw [hδ]; linarith
  have hTx : T ≤ x := by
    calc T ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hlow := hE x h0 δ hδ0 hδ1 T h3 hTx
  have hSb := hS (T + 1) h4' x h5
  have hW : 3 * δ ^ 2 * x ≤ δ * x * ((1 + δ) ^ 3 - 1) := by
    have : 3 * δ ≤ (1 + δ) ^ 3 - 1 := by nlinarith
    calc 3 * δ ^ 2 * x = δ * x * (3 * δ) := by ring
      _ ≤ _ := by gcongr
  have hW0 : 0 ≤ δ * x * ((1 + δ) ^ 3 - 1) :=
    mul_nonneg (by positivity) (by nlinarith)
  have hbr : 7 / 8 ≤ 1 - ∑ ρ ∈ zbox (7 / 10) (T + 1), (mult ρ : ℝ) * x ^ (ρ.re - 1) := by
    linarith
  have hlow2 : 15 / 8 * (δ ^ 2 * x) ≤ ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n := by
    have := mul_le_mul_of_nonneg_left hbr hW0
    nlinarith
  have hint : x * (1 + δ) ^ 4 ≤ x + x ^ (1 - η) := by
    have h5δ : (1 + δ) ^ 4 ≤ 1 + 5 * δ := by
      have e : (1 + δ) ^ 4 = 1 + 4 * δ + δ * (6 * δ + 4 * δ ^ 2 + δ ^ 3) := by ring
      have : 6 * δ + 4 * δ ^ 2 + δ ^ 3 ≤ 1 := by nlinarith
      rw [e]; nlinarith
    have : 5 * δ * x = x ^ (1 - η) := by
      rw [hδ, Real.rpow_sub hx0, Real.rpow_one]
      rw [Real.rpow_neg hx0.le]; field_simp
    calc x * (1 + δ) ^ 4 ≤ x * (1 + 5 * δ) := by gcongr
      _ = x + 5 * δ * x := by ring
      _ = x + x ^ (1 - η) := by rw [this]
  set P := (Finset.Ioc m (m + ⌊(m : ℝ) ^ (1 - η)⌋₊)).filter Nat.Prime with hPdef
  have hl2x : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlx2 : 0 ≤ δ * Real.log (2 * x) := mul_nonneg hδ0.le hl2x
  have hterm : ∀ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n ≤
        δ * Real.log (2 * x) * ((if n ∈ P then (1 : ℝ) else 0) +
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0)) := by
    intro n hn
    have hn2 : (n : ℝ) ≤ 2 * x := by
      have := Finset.mem_range.1 hn
      have h2 : n ≤ ⌊2 * x⌋₊ := by omega
      exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    have hRHS : 0 ≤ δ * Real.log (2 * x) * ((if n ∈ P then (1 : ℝ) else 0) +
          (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0)) := by
      apply mul_nonneg hlx2; split_ifs <;> norm_num
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul]; exact hRHS
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (2 * x) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnR hn2)
    have hg := gw_le hx0 hδ0 hnR
    have hbase : (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n ≤ δ * Real.log (2 * x) := by
      rcases le_or_gt 0 (gw x δ n) with hg' | hg'
      · calc (ArithmeticFunction.vonMangoldt n : ℝ) * gw x δ n ≤ Real.log (2 * x) * δ :=
              mul_le_mul hΛ hg hg' hl2x
          _ = δ * Real.log (2 * x) := by ring
      · nlinarith
    by_cases hin : x < n ∧ (n : ℝ) < x * (1 + δ) ^ 4
    · by_cases hpr : n.Prime
      · have hnP : n ∈ P := by
          rw [hPdef, Finset.mem_filter, Finset.mem_Ioc]
          refine ⟨⟨?_, ?_⟩, hpr⟩
          · have h1 : ((m : ℕ) : ℝ) < (n : ℝ) := hxdef ▸ hin.1
            exact_mod_cast h1
          · have h1 : (n : ℝ) < m + (m : ℝ) ^ (1 - η) := by
              have := hin.2; rw [← hxdef]; linarith
            have hmn : m ≤ n := by
              have : ((m : ℕ) : ℝ) < (n : ℝ) := hxdef ▸ hin.1
              exact_mod_cast this.le
            have h2 : ((n - m : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - η) := by
              rw [Nat.cast_sub hmn]; linarith
            have h3 : n - m ≤ ⌊(m : ℝ) ^ (1 - η)⌋₊ := Nat.le_floor h2
            omega
        rw [if_pos hnP]
        have : (0 : ℝ) ≤ (if IsPrimePow n ∧ ¬ n.Prime then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        nlinarith
      · by_cases hpp : IsPrimePow n
        · rw [if_pos (show IsPrimePow n ∧ ¬ n.Prime from ⟨hpp, hpr⟩)]
          have : (0 : ℝ) ≤ (if n ∈ P then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          nlinarith
        · rw [← ArithmeticFunction.vonMangoldt_ne_zero_iff, not_not] at hpp
          rw [hpp, zero_mul]; exact hRHS
    · rw [not_and_or, not_lt, not_lt] at hin
      have hg0 : gw x δ n = 0 := by
        rcases hin with h | h
        · exact gw_zero_left hx0 hδ0 hnR h
        · exact gw_zero_right hx0 hδ0 hnR h
      rw [hg0, mul_zero]; exact hRHS
  have hup := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at hup
  have hPsub : (((Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n => n ∈ P)).card : ℝ) ≤
      (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.1 hn).2)
  have hcard := card_pp_le ⌊2 * x⌋₊
  have hN : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hNpos : 0 < ⌊2 * x⌋₊ := Nat.floor_pos.2 (by linarith)
  have hsq : (Nat.sqrt ⌊2 * x⌋₊ : ℝ) ≤ Real.sqrt (2 * x) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have := Nat.sqrt_le' ⌊2 * x⌋₊
    calc (Nat.sqrt ⌊2 * x⌋₊ : ℝ) ^ 2 = ((Nat.sqrt ⌊2 * x⌋₊ ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ 2 * x := hN
  have hlg : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) ≤ Real.log (2 * x) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h := Nat.pow_log_le_self 2 hNpos.ne'
    have h' : ((2 : ℝ) ^ Nat.log 2 ⌊2 * x⌋₊) ≤ 2 * x := by
      calc ((2 : ℝ) ^ Nat.log 2 ⌊2 * x⌋₊) = ((2 ^ Nat.log 2 ⌊2 * x⌋₊ : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h
        _ ≤ 2 * x := hN
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at this
    linarith
  have hcardR : (((Finset.range (⌊2 * x⌋₊ + 1)).filter
      (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1) := by
    calc _ ≤ (((Nat.sqrt ⌊2 * x⌋₊ + 1) * (Nat.log 2 ⌊2 * x⌋₊ + 1) : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = ((Nat.sqrt ⌊2 * x⌋₊ : ℝ) + 1) * ((Nat.log 2 ⌊2 * x⌋₊ : ℝ) + 1) := by push_cast; ring
      _ ≤ _ := by gcongr
  have hδx : δ * x = x ^ (1 - η) / 5 := by
    rw [hδ, Real.rpow_sub hx0, Real.rpow_one, Real.rpow_neg hx0.le]; field_simp
  -- `log (2x) · #pp < δ x`
  have hppb : Real.log (2 * x) * (((Finset.range (⌊2 * x⌋₊ + 1)).filter
      (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) < δ * x := by
    rw [hδx]
    calc _ ≤ Real.log (2 * x) * ((Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) :=
          mul_le_mul_of_nonneg_left hcardR hl2x
      _ < _ := h9
  -- `log (2x) · #P ≥ (7/8) δ x`
  have hmain : 7 / 8 * (δ * x) ≤ Real.log (2 * x) * (P.card : ℝ) := by
    have h1 : 15 / 8 * (δ ^ 2 * x) ≤ δ * Real.log (2 * x) *
        ((P.card : ℝ) + (((Finset.range (⌊2 * x⌋₊ + 1)).filter
          (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)) := by
      refine hlow2.trans (hup.trans ?_)
      apply mul_le_mul_of_nonneg_left _ hlx2
      linarith
    have h2 : 15 / 8 * (δ * x) ≤ Real.log (2 * x) *
        ((P.card : ℝ) + (((Finset.range (⌊2 * x⌋₊ + 1)).filter
          (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)) := by
      have e : 15 / 8 * (δ ^ 2 * x) = δ * (15 / 8 * (δ * x)) := by ring
      rw [e, mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 hδ0
    nlinarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ x)]
  show 1 / 12 * (m : ℝ) ^ (1 - η) / Real.log m ≤ (P.card : ℝ)
  rw [← hxdef, div_le_iff₀ hlogx]
  have hPc : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hxp : 0 ≤ x ^ (1 - η) := by positivity
  nlinarith

theorem hoheisel : Hoheisel := by
  obtain ⟨θ, hθ, c, hc, M0, h⟩ := hoheisel_count
  refine ⟨θ, hθ, max M0 3, fun m hm => ?_⟩
  have hm3 : 3 ≤ m := le_of_max_le_right hm
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hpos : 0 < c * (m : ℝ) ^ θ / Real.log m :=
    div_pos (mul_pos hc (by positivity)) (Real.log_pos (by linarith))
  have hcard := (hpos.trans_le (h m (le_of_max_le_left hm)))
  have hne : ((Finset.Ioc m (m + ⌊(m : ℝ) ^ θ⌋₊)).filter Nat.Prime).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hcard
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨p, hp.2, hp.1.1, ?_⟩
  have h1 : (p : ℝ) ≤ (m : ℝ) + (⌊(m : ℝ) ^ θ⌋₊ : ℝ) := by exact_mod_cast hp.1.2
  have h2 : (⌊(m : ℝ) ^ θ⌋₊ : ℝ) ≤ (m : ℝ) ^ θ := Nat.floor_le (by positivity)
  linarith



end OMAHoheisel
