import HoheiselPart1

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

namespace HM

open Finset


/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e k = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma dist1_le (x : ℝ) (k : ℤ) : dist1 x ≤ |x - k| := round_le x k

lemma dist1_le_half (x : ℝ) : dist1 x ≤ 1 / 2 := abs_sub_round x

lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  apply le_antisymm
  · have := dist1_le (-x) (-round x)
    rw [show -x - ((-round x : ℤ) : ℝ) = -(x - round x) by push_cast; ring, abs_neg] at this
    exact this
  · have := dist1_le x (-round (-x))
    rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - round (-x)) by push_cast; ring, abs_neg] at this
    exact this

lemma dist1_sub_comm (x y : ℝ) : dist1 (x - y) = dist1 (y - x) := by
  rw [← dist1_neg, neg_sub]

/-- `|e(x) - 1| ≥ 4 ‖x‖`. -/
lemma four_dist1_le_norm_e_sub_one (x : ℝ) : 4 * dist1 x ≤ ‖e x - 1‖ := by
  set t := x - round x with ht
  have hx : e x = e t := by
    rw [ht, show x - (round x : ℝ) = x + ((-round x : ℤ) : ℝ) by push_cast; ring, e_add_int]
  have ht2 : |t| ≤ 1 / 2 := abs_sub_round x
  have hnorm : ‖e t - 1‖ = ‖2 * Real.sin (Real.pi * t)‖ := by
    unfold e
    rw [show (2 * Real.pi * Complex.I * (t : ℂ)) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one]
    congr 2; ring_nf
  rw [hx, hnorm, Real.norm_eq_abs, abs_mul, abs_two]
  unfold dist1
  rw [← ht]
  have hpi := Real.pi_pos
  rcases le_total 0 t with h0 | h0
  · have h1 : 0 ≤ Real.pi * t := by positivity
    have h2 : Real.pi * t ≤ Real.pi / 2 := by
      rw [abs_of_nonneg h0] at ht2; nlinarith
    have := Real.mul_le_sin h1 h2
    rw [abs_of_nonneg h0, abs_of_nonneg (le_trans (mul_nonneg (by positivity) h1) this)]
    have : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    linarith
  · have h1 : 0 ≤ Real.pi * (-t) := by nlinarith
    have h2 : Real.pi * (-t) ≤ Real.pi / 2 := by
      rw [abs_of_nonpos h0] at ht2; nlinarith
    have := Real.mul_le_sin h1 h2
    rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg] at this
    have hs : 0 ≤ -Real.sin (Real.pi * t) :=
      le_trans (mul_nonneg (by positivity) (by linarith : 0 ≤ -(Real.pi * t))) this
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    have : 2 / Real.pi * -(Real.pi * t) = 2 * (-t) := by field_simp
    linarith

/-- Geometric sum bound `|∑_{m<A} e(mx)| ≤ 1/(2‖x‖)`. -/
lemma norm_sum_e_le (A : ℕ) (x : ℝ) (hx : 0 < dist1 x) :
    ‖∑ m ∈ range A, e (m * x)‖ ≤ 1 / (2 * dist1 x) := by
  have h4 := four_dist1_le_norm_e_sub_one x
  have hne : e x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; linarith
  have hne' : e x ≠ 1 := sub_ne_zero.mp hne
  simp_rw [e_nat_mul]
  rw [geom_sum_eq hne', norm_div]
  have hnum : ‖e x ^ A - 1‖ ≤ 2 := by
    calc ‖e x ^ A - 1‖ ≤ ‖e x ^ A‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hpos : 0 < ‖e x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-! ### Counting separated points -/

lemma sum_inv_sq_nat_le (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ 2 := by
  set K := s.sup id
  have hsub : s ⊆ Ioo 0 (K + 1) := by
    intro i hi
    rw [Finset.mem_Ioo]
    exact ⟨hs i hi, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  calc ∑ i ∈ s, ((i : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 0 (K + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (K + 1)
    _ = 2 := by norm_num

/-- Points `t_s ≥ δ`, pairwise `δ`-separated: `∑ 1/t_s² ≤ 2/δ²`. -/
lemma sum_inv_sq_sep {ι : Type*} (S : Finset ι) (t : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hpos : ∀ s ∈ S, δ ≤ t s)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → δ ≤ |t s - t s'|) :
    ∑ s ∈ S, 1 / t s ^ 2 ≤ 2 / δ ^ 2 := by
  set k : ι → ℕ := fun s => ⌊t s / δ⌋₊ with hk
  have hk1 : ∀ s ∈ S, 1 ≤ k s := by
    intro s hs
    have : (1 : ℝ) ≤ t s / δ := by rw [le_div_iff₀ hδ]; linarith [hpos s hs]
    exact Nat.le_floor (by exact_mod_cast this)
  have hkle : ∀ s ∈ S, (k s : ℝ) * δ ≤ t s := by
    intro s hs
    have h0 : 0 ≤ t s / δ := div_nonneg (by linarith [hpos s hs]) hδ.le
    have := Nat.floor_le h0
    rw [le_div_iff₀ hδ] at this
    exact this
  have hinj : Set.InjOn k S := by
    intro s hs s' hs' hss
    by_contra hne
    have h1 := Nat.floor_le (div_nonneg (by linarith [hpos s hs]) hδ.le : 0 ≤ t s / δ)
    have h2 := Nat.lt_floor_add_one (t s / δ)
    have h3 := Nat.floor_le (div_nonneg (by linarith [hpos s' hs']) hδ.le : 0 ≤ t s' / δ)
    have h4 := Nat.lt_floor_add_one (t s' / δ)
    have hkk : (⌊t s / δ⌋₊ : ℝ) = ⌊t s' / δ⌋₊ := by exact_mod_cast hss
    have hlt : |t s / δ - t s' / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have := hsep s hs s' hs' hne
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    linarith
  have hterm : ∀ s ∈ S, 1 / t s ^ 2 ≤ (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ := by
    intro s hs
    have hk0 : (0 : ℝ) < k s := by exact_mod_cast hk1 s hs
    have hkd := hkle s hs
    have hpos' : 0 < (k s : ℝ) * δ := by positivity
    have : ((k s : ℝ) * δ) ^ 2 ≤ t s ^ 2 := pow_le_pow_left₀ hpos'.le hkd 2
    calc 1 / t s ^ 2 ≤ 1 / ((k s : ℝ) * δ) ^ 2 := one_div_le_one_div_of_le (by positivity) this
      _ = (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ := by rw [mul_pow]; field_simp
  calc ∑ s ∈ S, 1 / t s ^ 2 ≤ ∑ s ∈ S, (1 / δ ^ 2) * ((k s : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (1 / δ ^ 2) * ∑ i ∈ S.image k, ((i : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ (1 / δ ^ 2) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_inv_sq_nat_le
        intro i hi
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
        exact hk1 s hs
    _ = 2 / δ ^ 2 := by ring

/-- Separated points on the circle: `∑_{s ≠ r} 1/‖x_r - x_s‖² ≤ 4/δ²`. -/
lemma sum_inv_sq_dist1_le {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (r : ι)
    (hr : r ∈ R) :
    ∑ s ∈ R.erase r, 1 / dist1 (x r - x s) ^ 2 ≤ 4 / δ ^ 2 := by
  set t : ι → ℝ := fun s => (x s - x r) - round (x s - x r) with ht
  have habs : ∀ s, dist1 (x r - x s) = |t s| := by
    intro s; rw [dist1_sub_comm]; rfl
  have hge : ∀ s ∈ R.erase r, δ ≤ |t s| := by
    intro s hs
    rw [← habs]
    obtain ⟨hne, hs'⟩ := Finset.mem_erase.mp hs
    exact hsep r hr s hs' (Ne.symm hne)
  have hsep' : ∀ s ∈ R.erase r, ∀ s' ∈ R.erase r, s ≠ s' → δ ≤ |t s - t s'| := by
    intro s hs s' hs' hne
    have h1 := hsep s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hne
    have h2 := dist1_le (x s - x s') (round (x s - x r) - round (x s' - x r))
    have : t s - t s' = (x s - x s') - (((round (x s - x r) - round (x s' - x r) : ℤ)) : ℝ) := by
      simp only [ht]; push_cast; ring
    rw [this]; linarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => 0 < t s)]
  have hP : ∑ s ∈ (R.erase r).filter (fun s => 0 < t s), 1 / dist1 (x r - x s) ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((R.erase r).filter (fun s => 0 < t s)) t δ hδ
      (by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        have := hge s hs1; rwa [abs_of_pos hs2] at this)
      (by
        intro s hs s' hs' hne
        exact hsep' s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 hne)
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro s hs
    rw [habs, abs_of_pos (Finset.mem_filter.mp hs).2]
  have hN : ∑ s ∈ (R.erase r).filter (fun s => ¬ 0 < t s), 1 / dist1 (x r - x s) ^ 2
      ≤ 2 / δ ^ 2 := by
    have := sum_inv_sq_sep ((R.erase r).filter (fun s => ¬ 0 < t s)) (fun s => - t s) δ hδ
      (by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        have := hge s hs1; rwa [abs_of_nonpos (not_lt.mp hs2)] at this)
      (by
        intro s hs s' hs' hne
        have := hsep' s (Finset.mem_filter.mp hs).1 s' (Finset.mem_filter.mp hs').1 hne
        rwa [show -t s - -t s' = -(t s - t s') by ring, abs_neg])
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl
    intro s hs
    rw [habs, abs_of_nonpos (not_lt.mp (Finset.mem_filter.mp hs).2)]
  have h4 : 4 / δ ^ 2 = 2 / δ ^ 2 + 2 / δ ^ 2 := by ring
  linarith

/-! ### The dual inequality -/

/-- The trapezoid kernel `K(θ) = ∑_{j<H} ∑_{m<A} e((M+m-j)θ)`. -/
noncomputable def kernel (M : ℤ) (A H : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ range H, ∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)

lemma norm_kernel_le_triv (M : ℤ) (A H : ℕ) (θ : ℝ) : ‖kernel M A H θ‖ ≤ H * A := by
  unfold kernel
  calc ‖∑ j ∈ range H, ∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)‖
      ≤ ∑ j ∈ range H, ‖∑ m ∈ range A, e (((M + m - j : ℤ) : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range H, ∑ m ∈ range A, ‖e (((M + m - j : ℤ) : ℝ) * θ)‖ :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ = H * A := by simp [norm_e]

lemma norm_kernel_le (M : ℤ) (A H : ℕ) (θ : ℝ) (hθ : 0 < dist1 θ) :
    ‖kernel M A H θ‖ ≤ 1 / (4 * dist1 θ ^ 2) := by
  unfold kernel
  have hrw : ∀ j m : ℕ, e (((M + m - j : ℤ) : ℝ) * θ) =
      e (M * θ) * (e (m * θ) * e (j * (-θ))) := by
    intro j m; rw [← e_add, ← e_add]; congr 1; push_cast; ring
  simp_rw [hrw]
  have hfac : (∑ j ∈ range H, ∑ m ∈ range A, e (M * θ) * (e (m * θ) * e (j * (-θ)))) =
      e (M * θ) * ((∑ m ∈ range A, e (m * θ)) * ∑ j ∈ range H, e (j * (-θ))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
  rw [hfac, norm_mul, norm_mul, norm_e, one_mul]
  have h1 := norm_sum_e_le A θ hθ
  have h2 := norm_sum_e_le H (-θ) (by rwa [dist1_neg])
  rw [dist1_neg] at h2
  calc ‖∑ m ∈ range A, e (m * θ)‖ * ‖∑ j ∈ range H, e (j * (-θ))‖
      ≤ (1 / (2 * dist1 θ)) * (1 / (2 * dist1 θ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (4 * dist1 θ ^ 2) := by field_simp; ring

lemma sum_sym_le {ι : Type*} (R : Finset ι) (u : ι → ℝ) (κ : ι → ι → ℝ)
    (hκ : ∀ r s, κ r s = κ s r) (hκ0 : ∀ r s, 0 ≤ κ r s) :
    ∑ r ∈ R, ∑ s ∈ R, u r * u s * κ r s ≤ ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by
  have h2 : ∑ r ∈ R, ∑ s ∈ R, u s ^ 2 * κ r s = ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by rw [hκ]))
  calc ∑ r ∈ R, ∑ s ∈ R, u r * u s * κ r s
      ≤ ∑ r ∈ R, ∑ s ∈ R, (u r ^ 2 * κ r s / 2 + u s ^ 2 * κ r s / 2) := by
        apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro s _
        have := hκ0 r s
        nlinarith [sq_nonneg (u r - u s), mul_nonneg this (sq_nonneg (u r - u s))]
    _ = (∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s) / 2 + (∑ r ∈ R, ∑ s ∈ R, u s ^ 2 * κ r s) / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 * κ r s := by rw [h2]; ring

/-- **Dual large sieve** for `δ`-separated points. -/
theorem dual_large_sieve {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (M : ℤ) (N : ℕ)
    (b : ι → ℂ) :
    ∑ n ∈ range N, ‖∑ r ∈ R, b r * e (((M + n : ℤ) : ℝ) * x r)‖ ^ 2
      ≤ (N + 2 / δ) * ∑ r ∈ R, ‖b r‖ ^ 2 := by
  set T : ℤ → ℂ := fun t => ∑ r ∈ R, b r * e ((t : ℝ) * x r) with hT
  show ∑ n ∈ range N, ‖T (M + n)‖ ^ 2 ≤ (N + 2 / δ) * ∑ r ∈ R, ‖b r‖ ^ 2
  set H := ⌈1 / δ⌉₊ with hHdef
  have hH1 : 1 ≤ H := Nat.ceil_pos.mpr (by positivity)
  have hHge : 1 / δ ≤ H := Nat.le_ceil _
  have hHlt : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  set A := N + H - 1 with hAdef
  have hAcast : (A : ℝ) = N + H - 1 := by
    rw [hAdef, Nat.cast_sub (by omega)]; push_cast; ring
  set X := ∑ n ∈ range N, ‖T (M + n)‖ ^ 2 with hX
  set B := ∑ r ∈ R, ‖b r‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  -- step 1: averaging over shifts
  have step1 : (H : ℝ) * X ≤ ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 := by
    have : (H : ℝ) * X = ∑ j ∈ range H, X := by simp
    rw [this]
    apply Finset.sum_le_sum
    intro j hj
    have hjH := Finset.mem_range.mp hj
    calc X = ∑ m ∈ Ico j (j + N), ‖T (M + m - j)‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, hX]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          congr 3; push_cast; ring
      _ ≤ ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
          · intros; positivity
  -- step 2: expansion
  have hexp : ∀ t : ℤ, ((‖T t‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ R ×ˢ R,
      b p.1 * (starRingEnd ℂ) (b p.2) * e ((t : ℝ) * (x p.1 - x p.2)) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_product]
    simp only [hT, map_sum, map_mul, conj_e, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    rw [show (t : ℝ) * (x r - x s) = t * x r + -(t * x s) by ring, e_add]; ring
  have step2 : ((∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ R ×ˢ R, b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2) := by
    simp_rw [Complex.ofReal_sum, hexp, kernel, Finset.mul_sum]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  -- step 3: bound the kernel
  set κ : ι → ι → ℝ := fun r s => if r = s then (H : ℝ) * A else 1 / (4 * dist1 (x r - x s) ^ 2)
    with hκ
  have hκsym : ∀ r s, κ r s = κ s r := by
    intro r s
    simp only [hκ]
    by_cases h : r = s
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), dist1_sub_comm]
  have hκ0 : ∀ r s, 0 ≤ κ r s := by
    intro r s; simp only [hκ]; split_ifs <;> positivity
  have hK : ∀ r ∈ R, ∀ s ∈ R, ‖kernel M A H (x r - x s)‖ ≤ κ r s := by
    intro r hr s hs
    simp only [hκ]
    split_ifs with h
    · exact norm_kernel_le_triv M A H _
    · exact norm_kernel_le M A H _ (lt_of_lt_of_le hδ (hsep r hr s hs h))
  have step3 : ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2 ≤
      ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
    set Y := ∑ j ∈ range H, ∑ m ∈ range A, ‖T (M + m - j)‖ ^ 2
    calc Y ≤ ‖(Y : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = ‖∑ p ∈ R ×ˢ R, b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2)‖ := by
          rw [step2]
      _ ≤ ∑ p ∈ R ×ˢ R, ‖b p.1 * (starRingEnd ℂ) (b p.2) * kernel M A H (x p.1 - x p.2)‖ :=
          norm_sum_le _ _
      _ = ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * ‖kernel M A H (x r - x s)‖ := by
          rw [Finset.sum_product]; simp
      _ ≤ ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
          apply Finset.sum_le_sum; intro r hr; apply Finset.sum_le_sum; intro s hs
          exact mul_le_mul_of_nonneg_left (hK r hr s hs) (by positivity)
  have step4 : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s ≤ (H * A + 1 / δ ^ 2) * B := by
    refine (sum_sym_le R (fun r => ‖b r‖) κ hκsym hκ0).trans ?_
    rw [hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [← Finset.mul_sum, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Finset.add_sum_erase _ _ hr]
    have hrr : κ r r = H * A := by simp [hκ]
    have herase : ∑ s ∈ R.erase r, κ r s = (1 / 4) * ∑ s ∈ R.erase r, 1 / dist1 (x r - x s) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hne : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
      simp only [hκ, if_neg hne]
      field_simp
    rw [hrr, herase]
    have := sum_inv_sq_dist1_le R x δ hδ hsep r hr
    have h4 : (1 / 4 : ℝ) * (4 / δ ^ 2) = 1 / δ ^ 2 := by field_simp
    nlinarith
  -- step 5: conclude
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hfin : (H : ℝ) * A + 1 / δ ^ 2 ≤ H * (N + 2 / δ) := by
    rw [hAcast]
    set d := 1 / δ with hd
    have hd2 : 1 / δ ^ 2 = d ^ 2 := by rw [hd]; field_simp
    have h2d : 2 / δ = 2 * d := by rw [hd]; ring
    rw [hd2, h2d]
    have hdpos : 0 < d := by rw [hd]; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hHge) (by linarith : (0:ℝ) ≤ d + 1 - H)]
  have : (H : ℝ) * X ≤ H * ((N + 2 / δ) * B) := by
    calc (H : ℝ) * X ≤ (H * A + 1 / δ ^ 2) * B := step1.trans (step3.trans step4)
      _ ≤ (H * (N + 2 / δ)) * B := mul_le_mul_of_nonneg_right hfin hB0
      _ = H * ((N + 2 / δ) * B) := by ring
  exact le_of_mul_le_mul_left this hHpos

/-- **Analytic large sieve** for `δ`-separated points: for `F` inside an interval of `N`
consecutive integers, `∑_r |∑_{n∈F} c_n e(n x_r)|² ≤ (N + 2/δ) ∑_{n∈F} |c_n|²`. -/
theorem large_sieve_points {ι : Type*} [DecidableEq ι] (R : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dist1 (x r - x s)) (M N : ℕ)
    (F : Finset ℕ) (hF : F ⊆ Ico M (M + N)) (c : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ F, c n * e (n * x r)‖ ^ 2 ≤ (N + 2 / δ) * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  set S : ι → ℂ := fun r => ∑ n ∈ F, c n * e (n * x r) with hS
  show ∑ r ∈ R, ‖S r‖ ^ 2 ≤ (N + 2 / δ) * ∑ n ∈ F, ‖c n‖ ^ 2
  set B := ∑ r ∈ R, ‖S r‖ ^ 2 with hB
  set C := ∑ n ∈ F, ‖c n‖ ^ 2 with hC
  set T : ℕ → ℂ := fun n => ∑ r ∈ R, (starRingEnd ℂ) (S r) * e (n * x r) with hT
  have hBC : (B : ℂ) = ∑ n ∈ F, c n * T n := by
    rw [hB, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  have hB0 : 0 ≤ B := by positivity
  have h1 : B ≤ ∑ n ∈ F, ‖c n‖ * ‖T n‖ := by
    calc B = ‖(B : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hB0]
      _ = ‖∑ n ∈ F, c n * T n‖ := by rw [hBC]
      _ ≤ ∑ n ∈ F, ‖c n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ F, ‖c n‖ * ‖T n‖ := by simp
  have h2 : B ^ 2 ≤ C * ∑ n ∈ F, ‖T n‖ ^ 2 :=
    (pow_le_pow_left₀ hB0 h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have h3 : ∑ n ∈ F, ‖T n‖ ^ 2 ≤ (N + 2 / δ) * B := by
    calc ∑ n ∈ F, ‖T n‖ ^ 2 ≤ ∑ n ∈ Ico M (M + N), ‖T n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF (by intros; positivity)
      _ = ∑ i ∈ range N, ‖∑ r ∈ R, (starRingEnd ℂ) (S r) * e ((((M : ℤ) + i : ℤ) : ℝ) * x r)‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [hT]; push_cast; rfl
      _ ≤ (N + 2 / δ) * ∑ r ∈ R, ‖(starRingEnd ℂ) (S r)‖ ^ 2 :=
          dual_large_sieve R x δ hδ hsep M N _
      _ = (N + 2 / δ) * B := by simp [hB]
  have hK : 0 ≤ (N : ℝ) + 2 / δ := by positivity
  rcases hB0.lt_or_eq with hBpos | hBz
  · have : B * B ≤ (C * (N + 2 / δ)) * B := by
      calc B * B = B ^ 2 := by ring
        _ ≤ C * ((N + 2 / δ) * B) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = (C * (N + 2 / δ)) * B := by ring
    have := le_of_mul_le_mul_right this hBpos
    linarith
  · rw [← hBz]; positivity

/-- Farey fractions `a/q`, `q ≤ Q`, `(a,q) = 1`, are `1/Q²`-separated. -/
lemma farey_sep (Q : ℕ) (q a q' a' : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a < q)
    (hc : a.Coprime q) (hq' : 1 ≤ q') (hqQ' : q' ≤ Q) (ha' : a' < q') (hc' : a'.Coprime q')
    (hne : ¬ (q = q' ∧ a = a')) :
    1 / (Q : ℝ) ^ 2 ≤ dist1 ((a : ℝ) / q - (a' : ℝ) / q') := by
  set k := round ((a : ℝ) / q - (a' : ℝ) / q')
  set z : ℤ := a * q' - a' * q - k * q * q' with hz
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hval : (a : ℝ) / q - (a' : ℝ) / q' - k = (z : ℝ) / (q * q') := by
    rw [hz]; push_cast; field_simp
  have hz0 : z ≠ 0 := by
    intro h0
    have hqdvd : (q : ℤ) ∣ (a : ℤ) * q' := ⟨a' + k * q', by rw [hz] at h0; linarith⟩
    have hqdvd' : (q' : ℤ) ∣ (a' : ℤ) * q := ⟨a - k * q, by rw [hz] at h0; linarith⟩
    have c1 : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hc.symm)
    have c2 : IsCoprime (q' : ℤ) (a' : ℤ) := (Nat.isCoprime_iff_coprime.mpr hc'.symm)
    have d1 : (q : ℤ) ∣ q' := c1.dvd_of_dvd_mul_left hqdvd
    have d2 : (q' : ℤ) ∣ q := c2.dvd_of_dvd_mul_left hqdvd'
    have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d1)
      (Int.natCast_dvd_natCast.mp d2)
    subst hqq
    have h2 : ((a : ℤ) - a' - k * q) * q = 0 := by rw [hz] at h0; linarith
    have h3 : (a : ℤ) - a' = k * q := by
      have := (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast (by omega : q ≠ 0))
      linarith
    have hk : k = 0 := by
      have hlt1 : (a : ℤ) - a' < q := by omega
      have hlt2 : -(q : ℤ) < (a : ℤ) - a' := by omega
      rw [h3] at hlt1 hlt2
      have hqz : (0 : ℤ) < q := by exact_mod_cast hq
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hkn | hkp
      · nlinarith
      · nlinarith
    rw [hk, zero_mul] at h3
    exact hne ⟨rfl, by omega⟩
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have := Int.one_le_abs hz0
    exact_mod_cast this
  unfold dist1
  rw [hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q')]
  have hQ : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

/-- **Analytic large sieve, Farey form**:
`∑_{q ≤ Q} ∑_{a mod q, (a,q)=1} |∑_{n∈F} c_n e(an/q)|² ≤ (N + 2Q²) ∑ |c_n|²`
for `F` contained in `N` consecutive integers. -/
theorem large_sieve_farey (Q M N : ℕ) (F : Finset ℕ) (hF : F ⊆ Ico M (M + N)) (c : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖∑ n ∈ F, c n * e (n * ((a : ℝ) / q))‖ ^ 2 ≤ (N + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ; simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    positivity
  set R := (Finset.Icc 1 Q).sigma (fun q => (range q).filter (fun a => a.Coprime q))
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have := large_sieve_points R (fun p => (p.2 : ℝ) / p.1) (1 / (Q : ℝ) ^ 2) (by positivity)
    (by
      rintro ⟨q, a⟩ hr ⟨q', a'⟩ hs hne
      simp only [R, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hr hs
      apply farey_sep Q q a q' a' hr.1.1 hr.1.2 hr.2.1 hr.2.2 hs.1.1 hs.1.2 hs.2.1 hs.2.2
      rintro ⟨rfl, rfl⟩; exact hne rfl) M N F hF c
  rw [Finset.sum_sigma] at this
  have h2 : 2 / (1 / (Q : ℝ) ^ 2) = 2 * (Q : ℝ) ^ 2 := by field_simp
  rw [h2] at this
  exact this

/-! ### Montgomery's lemma and the arithmetic large sieve -/

/-- Reduced residues `0 ≤ a < q`, `(a,q) = 1`. -/
def U (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

lemma card_U (q : ℕ) : (U q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime, U]
  congr 1
  apply Finset.filter_congr
  intro a _
  exact Nat.coprime_comm

/-- Orthogonality: `∑_{a<p} e(a(b-b')/p) = p·[b = b']` for `b, b' < p`. -/
lemma sum_e_orth (p b b' : ℕ) (hb : b < p) (hb' : b' < p) :
    ∑ a ∈ range p, e (a * (((b : ℝ) - b') / p)) = if b = b' then (p : ℂ) else 0 := by
  have hp : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  split_ifs with h
  · subst h; simp [e_zero]
  · set θ : ℝ := ((b : ℝ) - b') / p
    have hpow : e θ ^ p = 1 := by
      rw [← e_nat_mul]
      have : (p : ℝ) * θ = (((b : ℤ) - b' : ℤ) : ℝ) := by
        simp only [θ]; push_cast; field_simp
      rw [this, e_int]
    have hd : 0 < dist1 θ := by
      unfold dist1
      apply abs_pos.mpr
      intro h0
      have : ((b : ℤ) - b' - round θ * p : ℤ) = 0 := by
        have h1 : θ * p = (round θ : ℝ) * p := congrArg (· * (p : ℝ)) (sub_eq_zero.mp h0)
        simp only [θ] at h1
        field_simp at h1
        exact_mod_cast (by linarith : ((b : ℝ) - b' - (round θ : ℝ) * p) = 0)
      have hk : round θ = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hkn | hkp
        · have : (round θ) * (p : ℤ) ≤ -p := by nlinarith
          omega
        · have : (p : ℤ) ≤ (round θ) * (p : ℤ) := by nlinarith
          omega
      rw [hk] at this
      omega
    have h4 := four_dist1_le_norm_e_sub_one θ
    have hne : e θ ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at h4; linarith
    simp_rw [e_nat_mul]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

lemma e_mod (n p a : ℕ) (hp : 0 < p) :
    e (n * ((a : ℝ) / p)) = e ((n % p : ℕ) * ((a : ℝ) / p)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have : (n : ℝ) * ((a : ℝ) / p) = (n % p : ℕ) * ((a : ℝ) / p) + (((n / p * a : ℕ) : ℤ) : ℝ) := by
    have h := Nat.mod_add_div n p
    have h' : (n : ℝ) = (n % p : ℕ) + p * (n / p : ℕ) := by exact_mod_cast h.symm
    have h2 : ((((n / p * a : ℕ) : ℤ) : ℝ)) = ((n / p : ℕ) : ℝ) * a := by
      rw [Int.cast_natCast, Nat.cast_mul]
    rw [h2, h']; field_simp
  rw [this, e_add_int]

/-- Discrete Parseval for `ℤ/p`. -/
lemma parseval_mod (p : ℕ) (Z : ℕ → ℂ) :
    ∑ a ∈ range p, ‖∑ b ∈ range p, Z b * e (b * ((a : ℝ) / p))‖ ^ 2
      = p * ∑ b ∈ range p, ‖Z b‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, conj_e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b ∈ range p, ∀ b' ∈ range p, ∑ a ∈ range p, Z b * e (b * ((a : ℝ) / p)) *
      ((starRingEnd ℂ) (Z b') * e (-(b' * ((a : ℝ) / p))))
      = Z b * (starRingEnd ℂ) (Z b') * (if b = b' then (p : ℂ) else 0) := by
    intro b hb b' hb'
    rw [← sum_e_orth p b b' (Finset.mem_range.mp hb) (Finset.mem_range.mp hb'), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [show (a : ℝ) * (((b : ℝ) - b') / p) = b * ((a : ℝ) / p) + -(b' * ((a : ℝ) / p)) by ring,
      e_add]
    ring
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.sum_comm, Finset.sum_congr rfl (this b hb)]
  simp [hb]
  ring

/-- **Montgomery's lemma, prime modulus**: if the support of `c` avoids the classes `Ω` mod `p`,
then `ω/(p-ω) |∑ c_n e(nβ)|² ≤ ∑_{(a,p)=1} |∑ c_n e(n(β + a/p))|²`. -/
lemma montgomery_prime (p : ℕ) (hp : p.Prime) (Ω : Finset ℕ) (hΩ : Ω ⊆ range p)
    (F : Finset ℕ) (c : ℕ → ℂ) (hF : ∀ n ∈ F, n % p ∉ Ω) (β : ℝ) :
    (Ω.card : ℝ) / (p - Ω.card) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 ≤
      ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 := by
  have hp0 : 0 < p := hp.pos
  set d : ℕ → ℂ := fun n => c n * e (n * β) with hd
  set Z : ℕ → ℂ := fun b => ∑ n ∈ F.filter (fun n => n % p = b), d n with hZ
  have hS : ∀ a : ℕ, ∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p)) =
      ∑ b ∈ range p, Z b * e (b * ((a : ℝ) / p)) := by
    intro a
    have : ∀ n : ℕ, c n * e (n * (β + (a : ℝ) / p)) = d n * e ((n % p : ℕ) * ((a : ℝ) / p)) := by
      intro n; rw [hd, ← e_mod n p a hp0, mul_add, e_add]; ring
    simp_rw [this]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % p) (t := range p)
      (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp0))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hZ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [(Finset.mem_filter.mp hn).2]
  have hS0 : ∑ n ∈ F, c n * e (n * β) = ∑ b ∈ range p, Z b := by
    have := hS 0
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, e_zero, mul_one] at this
    exact this
  have hZΩ : ∀ b ∈ Ω, Z b = 0 := by
    intro b hb
    rw [hZ]; apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hnF, hnb⟩ := Finset.mem_filter.mp hn
    exact absurd (hnb ▸ hb) (hF n hnF)
  set W := ∑ b ∈ range p, ‖Z b‖ ^ 2 with hW
  set s0 := ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 with hs0
  have hωp : Ω.card ≤ p := by simpa using Finset.card_le_card hΩ
  have hcs : s0 ≤ (p - Ω.card) * W := by
    have hsplit : ∑ b ∈ range p, Z b = ∑ b ∈ range p \ Ω, Z b := by
      rw [← Finset.sum_sdiff hΩ, Finset.sum_eq_zero hZΩ, add_zero]
    have hcard : ((range p \ Ω).card : ℝ) = p - Ω.card := by
      rw [Finset.card_sdiff_of_subset hΩ, Finset.card_range, Nat.cast_sub hωp]
    calc s0 = ‖∑ b ∈ range p \ Ω, Z b‖ ^ 2 := by rw [hs0, hS0, hsplit]
      _ ≤ (∑ b ∈ range p \ Ω, ‖Z b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (range p \ Ω).card * ∑ b ∈ range p \ Ω, ‖Z b‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (p - Ω.card) * W := by
          rw [hcard]; apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => by positivity)
          · rw [← hcard]; positivity
  have hpars : ∑ a ∈ range p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 = p * W := by
    simp_rw [hS]; exact parseval_mod p Z
  have hsplit : ∑ a ∈ range p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 =
      s0 + ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2 := by
    rw [U, ← Finset.sum_filter_add_sum_filter_not (range p) (fun a => a.Coprime p), add_comm]
    congr 1
    have : (range p).filter (fun a => ¬ a.Coprime p) = {0} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hc⟩
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not] at hc
        exact Nat.eq_zero_of_dvd_of_lt hc ha
      · rintro rfl; exact ⟨hp0, by rw [Nat.coprime_zero_left]; exact hp.one_lt.ne'⟩
    rw [this, Finset.sum_singleton]; simp [hs0]
  have hω : (Ω.card : ℝ) ≤ p := by exact_mod_cast hωp
  have hW0 : 0 ≤ W := by positivity
  set T := ∑ a ∈ U p, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / p))‖ ^ 2
  have hT : T = p * W - s0 := by linarith
  rcases (sub_nonneg.mpr hω).lt_or_eq with hpos | hzero
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos, hT]
    have hp0' : (0 : ℝ) ≤ p := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcs hp0']
  · rw [← hzero, _root_.div_zero, zero_mul, hT]
    rw [← hzero, zero_mul] at hcs
    nlinarith

/-- Chinese remainder theorem for reduced fractions mod 1. -/
lemma sum_U_mul (q1 q2 : ℕ) (h1 : 0 < q1) (h2 : 0 < q2) (hc : q1.Coprime q2) (f : ℝ → ℝ)
    (hf : ∀ x (k : ℕ), f (x + k) = f x) :
    ∑ c ∈ U (q1 * q2), f ((c : ℝ) / ((q1 * q2 : ℕ) : ℝ)) =
      ∑ a1 ∈ U q1, ∑ a2 ∈ U q2, f ((a1 : ℝ) / q1 + (a2 : ℝ) / q2) := by
  have hm0 : 0 < q1 * q2 := Nat.mul_pos h1 h2
  set g : ℕ × ℕ → ℕ := fun p => (p.1 * q2 + p.2 * q1) % (q1 * q2) with hg
  have hq1 : (q1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have hq2 : (q2 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have hval : ∀ a1 a2 : ℕ, f ((a1 : ℝ) / q1 + (a2 : ℝ) / q2) =
      f ((g (a1, a2) : ℝ) / ((q1 * q2 : ℕ) : ℝ)) := by
    intro a1 a2
    have hmod := Nat.mod_add_div (a1 * q2 + a2 * q1) (q1 * q2)
    have hcast : ((a1 * q2 + a2 * q1 : ℕ) : ℝ) = (g (a1, a2) : ℝ) +
        ((q1 * q2 : ℕ) : ℝ) * (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) := by
      rw [hg]; exact_mod_cast hmod.symm
    have h3 : (a1 : ℝ) / q1 + (a2 : ℝ) / q2 =
        ((a1 * q2 + a2 * q1 : ℕ) : ℝ) / ((q1 * q2 : ℕ) : ℝ) := by
      push_cast; field_simp
    have h4 : (a1 : ℝ) / q1 + (a2 : ℝ) / q2 = (g (a1, a2) : ℝ) / ((q1 * q2 : ℕ) : ℝ) +
        (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) := by
      rw [h3, hcast, add_div, mul_div_cancel_left₀]
      exact_mod_cast hm0.ne'
    rw [h4, hf]
  have hinj : Set.InjOn g ↑(U q1 ×ˢ U q2) := by
    rintro ⟨a1, a2⟩ hp ⟨b1, b2⟩ hq heq
    simp only [Finset.mem_coe, Finset.mem_product, U, Finset.mem_filter,
      Finset.mem_range] at hp hq
    have hmod : (a1 * q2 + a2 * q1) ≡ (b1 * q2 + b2 * q1) [MOD q1 * q2] := heq
    have e1 : a1 * q2 ≡ b1 * q2 [MOD q1] := by
      have := hmod.of_mul_right q2
      unfold Nat.ModEq at this ⊢
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    have e2 : a2 * q1 ≡ b2 * q1 [MOD q2] := by
      have := hmod.of_mul_left q1
      unfold Nat.ModEq at this ⊢
      rwa [add_comm (a1 * q2), add_comm (b1 * q2), Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right] at this
    have f1 := Nat.ModEq.cancel_right_of_coprime (by exact hc) e1
    have f2 := Nat.ModEq.cancel_right_of_coprime (by exact hc.symm) e2
    unfold Nat.ModEq at f1 f2
    rw [Nat.mod_eq_of_lt hp.1.1, Nat.mod_eq_of_lt hq.1.1] at f1
    rw [Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] at f2
    rw [f1, f2]
  have hmaps : ∀ p ∈ U q1 ×ˢ U q2, g p ∈ U (q1 * q2) := by
    rintro ⟨a1, a2⟩ hp
    simp only [Finset.mem_product, U, Finset.mem_filter, Finset.mem_range] at hp
    simp only [U, Finset.mem_filter, Finset.mem_range, hg]
    refine ⟨Nat.mod_lt _ hm0, ?_⟩
    have hA : Nat.Coprime (a1 * q2 + a2 * q1) q1 :=
      (Nat.coprime_add_mul_right_left (a1 * q2) q1 a2).mpr (Nat.Coprime.mul_left hp.1.2 hc.symm)
    have hB : Nat.Coprime (a1 * q2 + a2 * q1) q2 := by
      rw [add_comm]
      exact (Nat.coprime_add_mul_right_left (a2 * q1) q2 a1).mpr (Nat.Coprime.mul_left hp.2.2 hc)
    have hcop := Nat.Coprime.mul_right hA hB
    unfold Nat.Coprime at hcop ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
  have himage : (U q1 ×ˢ U q2).image g = U (q1 * q2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; exact hmaps p hp
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_U, card_U, card_U,
        Nat.totient_mul hc]
  rw [← himage, Finset.sum_image hinj, Finset.sum_product]
  exact Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => (hval a1 a2).symm))

/-- The local sieve factor `h(p) = ω(p)/(p - ω(p))`. -/
noncomputable def hfac (Ω : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((Ω p).card : ℝ) / (p - (Ω p).card)

lemma hfac_nonneg (Ω : ℕ → Finset ℕ) (p : ℕ) (h : Ω p ⊆ range p) : 0 ≤ hfac Ω p := by
  unfold hfac
  have : (Ω p).card ≤ p := by simpa using Finset.card_le_card h
  have : ((Ω p).card : ℝ) ≤ p := by exact_mod_cast this
  apply div_nonneg (by positivity); linarith

/-- **Montgomery's lemma** for squarefree moduli:
`∏_{p | q} h(p) · |∑ c_n e(nβ)|² ≤ ∑_{(a,q)=1} |∑ c_n e(n(β + a/q))|²`. -/
theorem montgomery (Ω : ℕ → Finset ℕ) (F : Finset ℕ) (c : ℕ → ℂ) :
    ∀ q : ℕ, 0 < q → Squarefree q → (∀ p ∈ q.primeFactors, Ω p ⊆ range p) →
    (∀ n ∈ F, ∀ p ∈ q.primeFactors, n % p ∉ Ω p) → ∀ β : ℝ,
    (∏ p ∈ q.primeFactors, hfac Ω p) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2 ≤
      ∑ a ∈ U q, ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / q))‖ ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq0 hsq hΩ hF β
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have : q = 1 := by omega
    subst this
    have hU : U 1 = {0} := by decide
    simp [hU]
  · set p := q.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set q' := q / p with hq'def
    have hpq : p * q' = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hq'0 : 0 < q' := by
      rcases Nat.eq_zero_or_pos q' with h | h
      · rw [h, mul_zero] at hpq; omega
      · exact h
    have hcop : p.Coprime q' := by
      rw [hp.coprime_iff_not_dvd]
      rintro ⟨t, ht⟩
      have : p * p ∣ q := ⟨t, by rw [← hpq, ht]; ring⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    have hq'lt : q' < q := Nat.div_lt_self hq0 hp.one_lt
    have hsq' : Squarefree q' := hsq.squarefree_of_dvd ⟨p, by rw [← hpq]; ring⟩
    have hpf : q.primeFactors = {p} ∪ q'.primeFactors := by
      rw [← hpq, Nat.Coprime.primeFactors_mul hcop, hp.primeFactors]
    have hdisj : Disjoint {p} q'.primeFactors := by
      rw [← hp.primeFactors]; exact hcop.disjoint_primeFactors
    have hsub : q'.primeFactors ⊆ q.primeFactors := by rw [hpf]; exact Finset.subset_union_right
    have hpmem : p ∈ q.primeFactors := by rw [hpf]; simp
    rw [hpf, Finset.prod_union hdisj, Finset.prod_singleton]
    set f : ℝ → ℝ := fun x => ‖∑ n ∈ F, c n * e (n * (β + x))‖ ^ 2 with hfdef
    have hfper : ∀ x (k : ℕ), f (x + k) = f x := by
      intro x k; simp only [hfdef]; congr 2; refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [show (n : ℝ) * (β + (x + k)) = n * (β + x) + ((n * k : ℕ) : ℤ) by push_cast; ring,
        e_add_int]
    have hcrt := sum_U_mul p q' hp.pos hq'0 hcop f hfper
    rw [hpq] at hcrt
    show _ ≤ ∑ a ∈ U q, f ((a : ℝ) / q)
    rw [hcrt, Finset.sum_comm]
    have hih := ih q' hq'lt hq'0 hsq' (fun p hp => hΩ p (hsub hp))
      (fun n hn p hp => hF n hn p (hsub hp)) β
    have hh0 := hfac_nonneg Ω p (hΩ p hpmem)
    calc hfac Ω p * (∏ x ∈ q'.primeFactors, hfac Ω x) * ‖∑ n ∈ F, c n * e (n * β)‖ ^ 2
        ≤ hfac Ω p * ∑ a ∈ U q', ‖∑ n ∈ F, c n * e (n * (β + (a : ℝ) / q'))‖ ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hih hh0
      _ = ∑ a2 ∈ U q', hfac Ω p * ‖∑ n ∈ F, c n * e (n * (β + (a2 : ℝ) / q'))‖ ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ a2 ∈ U q', ∑ a1 ∈ U p, f ((a1 : ℝ) / p + (a2 : ℝ) / q') := by
          apply Finset.sum_le_sum
          intro a2 _
          have := montgomery_prime p hp (Ω p) (hΩ p hpmem) F c (fun n hn => hF n hn p hpmem)
            (β + (a2 : ℝ) / q')
          refine this.trans (le_of_eq (Finset.sum_congr rfl (fun a1 _ => ?_)))
          simp only [hfdef]
          rw [show β + (a2 : ℝ) / q' + (a1 : ℝ) / p = β + ((a1 : ℝ) / p + (a2 : ℝ) / q') by ring]

/-- **Arithmetic large sieve (Montgomery)**: if `A ⊆ [M, M+N)` avoids the residue classes
`Ω p` mod every prime `p ≤ Q`, then `|A| · L ≤ N + 2Q²` with
`L = ∑_{q ≤ Q squarefree} ∏_{p | q} ω(p)/(p - ω(p))`. -/
theorem arith_large_sieve (Q M N : ℕ) (A : Finset ℕ) (hA : A ⊆ Ico M (M + N))
    (Ω : ℕ → Finset ℕ) (hΩ : ∀ p, p.Prime → p ≤ Q → Ω p ⊆ range p)
    (hAΩ : ∀ n ∈ A, ∀ p, p.Prime → p ≤ Q → n % p ∉ Ω p) :
    (A.card : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Ω p
      ≤ N + 2 * (Q : ℝ) ^ 2 := by
  have hfarey := large_sieve_farey Q M N A hA (fun _ => 1)
  simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hfarey
  have hmont : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree, (∏ p ∈ q.primeFactors, hfac Ω p) *
      (A.card : ℝ) ^ 2 ≤ ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 := by
    intro q hq
    obtain ⟨hq1, hsq⟩ := Finset.mem_filter.mp hq
    have hqQ := Finset.mem_Icc.mp hq1
    have hpf : ∀ p ∈ q.primeFactors, p.Prime ∧ p ≤ Q := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.le_of_mem_primeFactors hp).trans hqQ.2⟩
    have := montgomery Ω A (fun _ => 1) q hqQ.1 hsq
      (fun p hp => hΩ p (hpf p hp).1 (hpf p hp).2)
      (fun n hn p hp => hAΩ n hn p (hpf p hp).1 (hpf p hp).2) 0
    simp only [one_mul, mul_zero, e_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast] at this
    exact this
  set L := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Ω p
  have hL : L * (A.card : ℝ) ^ 2 ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := by
    calc L * (A.card : ℝ) ^ 2 = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          (∏ p ∈ q.primeFactors, hfac Ω p) * (A.card : ℝ) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 :=
          Finset.sum_le_sum hmont
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ U q, ‖∑ n ∈ A, e (n * ((a : ℝ) / q))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := hfarey
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp; positivity
  · have hApos : (0 : ℝ) < A.card := by exact_mod_cast hpos
    have : (A.card * L) * A.card ≤ (N + 2 * (Q : ℝ) ^ 2) * A.card := by nlinarith
    exact le_of_mul_le_mul_right this hApos


/-! ### Brun–Titchmarsh for `Λ` from the arithmetic large sieve -/

/-- The sieved residue class `{0}`. -/
def Om0 : ℕ → Finset ℕ := fun _ => {0}

theorem sum_inv_le_two_sqfree (Q : ℕ) :
    ∑ n ∈ Finset.Icc 1 Q, (1:ℝ) / n ≤
      2 * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1:ℝ) / q := by
  classical
  have hdec : ∀ n ∈ Finset.Icc 1 Q, ∃ p : ℕ × ℕ,
      p ∈ ((Finset.Icc 1 Q).filter Squarefree) ×ˢ (Finset.Icc 1 Q) ∧ p.2 ^ 2 * p.1 = n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
    refine ⟨(a, b), ?_, hab⟩
    have hb2 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    have h1 : b ^ 2 ≤ n := by rw [← hab]; exact Nat.le_mul_of_pos_right _ ha
    have h2 : a ≤ n := by rw [← hab]; exact Nat.le_mul_of_pos_left _ (by positivity)
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨ha, by omega⟩, hsq⟩, hb, by omega⟩
  choose! φ hφ hφeq using hdec
  set S := (Finset.Icc 1 Q).filter Squarefree
  have hinj : Set.InjOn φ (Finset.Icc 1 Q) := by
    intro x hx y hy hxy
    rw [← hφeq x hx, ← hφeq y hy, hxy]
  calc ∑ n ∈ Finset.Icc 1 Q, (1:ℝ) / n
        = ∑ n ∈ Finset.Icc 1 Q,
            (fun p : ℕ × ℕ => (1:ℝ) / p.1 * (1 / ((p.2:ℝ) ^ 2))) (φ n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hc : ((n:ℕ):ℝ) = ((φ n).2:ℝ) ^ 2 * (φ n).1 := by exact_mod_cast (hφeq n hn).symm
        simp only
        rw [hc]; ring
    _ = ∑ p ∈ (Finset.Icc 1 Q).image φ, (1:ℝ) / p.1 * (1 / ((p.2:ℝ) ^ 2)) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => (1:ℝ) / p.1 * (1 / ((p.2:ℝ) ^ 2))) hinj).symm
    _ ≤ ∑ p ∈ S ×ˢ Finset.Icc 1 Q, (1:ℝ) / p.1 * (1 / ((p.2:ℝ) ^ 2)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_image] at hp
          obtain ⟨n, hn, rfl⟩ := hp
          exact hφ n hn
        · intro _ _ _; positivity
    _ = (∑ q ∈ S, (1:ℝ) / q) * ∑ m ∈ Finset.Icc 1 Q, 1 / ((m:ℝ) ^ 2) := by
        rw [Finset.sum_product, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    _ ≤ (∑ q ∈ S, (1:ℝ) / q) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => by positivity))
        have := sum_inv_sq_nat_le (Finset.Icc 1 Q)
          (fun i hi => by rw [Finset.mem_Icc] at hi; omega)
        simpa [one_div] using this
    _ = _ := by ring

theorem hfac_Om0_ge (p : ℕ) (hp : p.Prime) : (1:ℝ) / p ≤ hfac Om0 p := by
  unfold hfac Om0
  simp only [Finset.card_singleton, Nat.cast_one]
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem sieve_L_ge (Q : ℕ) :
    (1 / 2 : ℝ) * Real.log (Q + 1) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Om0 p := by
  have h1 : Real.log (Q + 1) ≤ ∑ n ∈ Finset.Icc 1 Q, (1:ℝ) / n := by
    have := log_add_one_le_harmonic Q
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have h2 := sum_inv_le_two_sqfree Q
  have h3 : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (1:ℝ) / q ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Om0 p := by
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.mem_filter] at hq
    have hprod : ((q:ℕ):ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq.2]
    rw [hprod, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      rw [← one_div]
      exact hfac_Om0_ge p (Nat.prime_of_mem_primeFactors hp)
  linarith

theorem vM_le_log_two_mul (A n : ℕ) (hn : n ≤ 2 * A) :
    (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (2 * A) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp only [ArithmeticFunction.map_zero]
    rcases Nat.eq_zero_or_pos A with hA | hA
    · subst hA; simp
    · apply Real.log_nonneg
      have : (1:ℝ) ≤ A := by exact_mod_cast hA
      linarith
  · refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hpos) ?_)
    exact_mod_cast hn

/-- Prime powers in `(A, 2A]` with smallest prime factor `≤ Q`: at most `Q` of them. -/
theorem card_small_pp (A H Q : ℕ) (hHA : H ≤ A) :
    (((Finset.Ioc A (A + H)).filter (fun n => ¬ Q < n.minFac)).filter IsPrimePow).card ≤ Q := by
  set T := ((Finset.Ioc A (A + H)).filter (fun n => ¬ Q < n.minFac)).filter IsPrimePow
  have hmaps : ∀ n ∈ T, n.minFac ∈ Finset.Icc 1 Q := by
    intro n hn
    simp only [T, Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    exact ⟨Nat.minFac_pos n, by omega⟩
  have hinj : Set.InjOn Nat.minFac T := by
    have key : ∀ n ∈ T, ∀ n' ∈ T, n.minFac = n'.minFac → n < n' → False := by
      intro n hn n' hn' heq hlt
      simp only [T, Finset.mem_filter, Finset.mem_Ioc] at hn hn'
      have e1 := hn.2.minFac_pow_factorization_eq
      have e2 := hn'.2.minFac_pow_factorization_eq
      have hpp : 2 ≤ n.minFac := (Nat.minFac_prime (by
        intro h1; rw [h1] at hn; exact not_isPrimePow_one hn.2)).two_le
      obtain ⟨p, hp⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, k = n.factorization n.minFac := ⟨_, rfl⟩
      obtain ⟨k', hk'⟩ : ∃ k, k = n'.factorization n'.minFac := ⟨_, rfl⟩
      rw [← hk] at e1
      rw [← hk', ← heq] at e2
      rw [← hp] at e1 e2 hpp
      have hkk : k < k' := by
        by_contra hc
        push Not at hc
        have : p ^ k' ≤ p ^ k := Nat.pow_le_pow_right (by omega) hc
        rw [e1, e2] at this
        omega
      have h3 : p ^ (k + 1) ≤ p ^ k' := Nat.pow_le_pow_right (by omega) hkk
      have h5 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hpp
      have h6 : 2 * n ≤ n' := by
        calc 2 * n = p ^ k * 2 := by rw [e1]; ring
          _ ≤ p ^ k * p := h5
          _ = p ^ (k + 1) := (pow_succ p k).symm
          _ ≤ p ^ k' := h3
          _ = n' := e2
      omega
    intro n hn n' hn' heq
    rcases lt_trichotomy n n' with h | h | h
    · exact (key n hn n' hn' heq h).elim
    · exact h
    · exact (key n' hn' n hn heq.symm h).elim
  calc T.card ≤ (Finset.Icc 1 Q).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Q := by simp

theorem bt_core (A H : ℕ) (hA : 32 ≤ A) (hAH : A ^ 9 ≤ H ^ 10) (hHA : H ≤ A) :
    ∑ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 56 * H := by
  set Q := Nat.sqrt H with hQ
  have hQ1 : Q * Q ≤ H := Nat.sqrt_le H
  have hQ2 : H < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt H
  have hH1 : 1 ≤ H := by
    by_contra h
    have : H = 0 := by omega
    rw [this] at hAH
    have : 0 < A ^ 9 := by positivity
    simp at hAH; omega
  have hQpos : 1 ≤ Q := by
    by_contra h
    have : Q = 0 := by omega
    rw [this] at hQ2; omega
  -- A^9 < 4^10 Q^20
  have hAQ : A ^ 9 < 4 ^ 10 * Q ^ 20 := by
    have h1 : H ^ 10 < ((Q + 1) * (Q + 1)) ^ 10 := Nat.pow_lt_pow_left hQ2 (by norm_num)
    have h2 : (Q + 1) * (Q + 1) ≤ 4 * Q ^ 2 := by nlinarith
    have h3 : ((Q + 1) * (Q + 1)) ^ 10 ≤ (4 * Q ^ 2) ^ 10 := Nat.pow_le_pow_left h2 10
    have h4 : (4 * Q ^ 2) ^ 10 = 4 ^ 10 * Q ^ 20 := by ring
    omega
  have hAr : (32:ℝ) ≤ A := by exact_mod_cast hA
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQpos
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs : 9 * Real.log A ≤ 20 * Real.log 2 + 20 * Real.log Q := by
    have h0 : A ^ 9 ≤ 2 ^ 20 * Q ^ 20 := by
      calc A ^ 9 ≤ 4 ^ 10 * Q ^ 20 := hAQ.le
        _ = 2 ^ 20 * Q ^ 20 := by norm_num
    have h0' : (A:ℝ) ^ 9 ≤ (2:ℝ) ^ 20 * (Q:ℝ) ^ 20 := by exact_mod_cast h0
    have h := Real.log_le_log (by positivity) h0'
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  have hlog32 : 5 * Real.log 2 ≤ Real.log A := by
    have := Real.log_le_log (by norm_num) hAr
    rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at this
    push_cast at this; linarith
  have hlogQ : Real.log A / 4 ≤ Real.log Q := by linarith
  have hlogQ' : Real.log Q ≤ Q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogA_Q : Real.log A ≤ 3 * Q := by nlinarith
  have hlog2A : Real.log (2 * A) ≤ 2 * Real.log A := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hQH : (Q:ℝ) * Q ≤ H := by exact_mod_cast hQ1
  have hΛle : ∀ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 2 * Real.log A :=
    fun n hn => (vM_le_log_two_mul A n (by rw [Finset.mem_Ioc] at hn; omega)).trans hlog2A
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => Q < n.minFac)]
  -- sieved part
  set S := (Finset.Ioc A (A + H)).filter (fun n => Q < n.minFac)
  have hls := arith_large_sieve Q (A + 1) H S
    (by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hn ⊢
      omega)
    Om0 (by intro p hp _; simp [Om0, hp.pos])
    (by
      intro n hn p hp hpQ hmem
      simp only [Om0, Finset.mem_singleton] at hmem
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmem
      have := Nat.minFac_le_of_dvd hp.two_le hdvd
      omega)
  have hL := sieve_L_ge Q
  have hlogQ1 : Real.log Q ≤ Real.log (Q + 1) := Real.log_le_log (by linarith) (by linarith)
  set L := ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfac Om0 p
  have hLA : Real.log A / 8 ≤ L := by linarith
  have hcard : (S.card : ℝ) * (Real.log A / 8) ≤ 3 * H := by
    have h0 : (0:ℝ) ≤ S.card := by positivity
    calc (S.card : ℝ) * (Real.log A / 8) ≤ S.card * L := mul_le_mul_of_nonneg_left hLA h0
      _ ≤ H + 2 * (Q:ℝ) ^ 2 := hls
      _ ≤ 3 * H := by nlinarith
  have hS : ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 48 * H := by
    calc ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ ∑ n ∈ S, 2 * Real.log A :=
          Finset.sum_le_sum (fun n hn => hΛle n (Finset.mem_of_mem_filter n hn))
      _ = S.card * (2 * Real.log A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 16 * ((S.card : ℝ) * (Real.log A / 8)) := by ring
      _ ≤ 16 * (3 * H) := by linarith
      _ = 48 * H := by ring
  -- prime powers with a small prime factor
  set S' := (Finset.Ioc A (A + H)).filter (fun n => ¬ Q < n.minFac)
  have hS' : ∑ n ∈ S', (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 6 * H := by
    rw [← Finset.sum_filter_of_ne (p := IsPrimePow) (fun n _ hne => by
      by_contra h
      exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h))]
    have hc := card_small_pp A H Q hHA
    have hcr : ((S'.filter IsPrimePow).card : ℝ) ≤ Q := by exact_mod_cast hc
    calc ∑ n ∈ S'.filter IsPrimePow, (ArithmeticFunction.vonMangoldt n : ℝ)
          ≤ ∑ n ∈ S'.filter IsPrimePow, 2 * Real.log A :=
          Finset.sum_le_sum (fun n hn => hΛle n
            (Finset.mem_of_mem_filter n (Finset.mem_of_mem_filter n hn)))
      _ = (S'.filter IsPrimePow).card * (2 * Real.log A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * (2 * (3 * Q)) := by
          apply mul_le_mul hcr (by linarith) (by linarith) (by positivity)
      _ ≤ 6 * H := by nlinarith
  have : (0:ℝ) ≤ H := by positivity
  linarith

theorem sum_Ioc_vM_le_cheb (A B : ℕ) :
    ∑ n ∈ Finset.Ioc A B, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (Real.log 4 + 4) * B := by
  have h := Chebyshev.psi_le_const_mul_self (x := (B:ℝ)) (by positivity)
  unfold Chebyshev.psi at h
  rw [Nat.floor_natCast] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    omega
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- Brun–Titchmarsh, robust form. -/
theorem bt_gen : ∃ C : ℝ, 0 < C ∧ ∀ A H : ℕ, ∀ R : ℝ, 1 ≤ R → R ^ 10 ≤ A →
    ∑ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      C * (H + A / R + 1) := by
  set c := Real.log 4 + 4 with hc
  have hc0 : 0 < c := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  refine ⟨56 + 32 * c, by positivity, ?_⟩
  intro A H R hR hRA
  have hAR : 0 ≤ (A:ℝ) / R := by positivity
  have hH0 : (0:ℝ) ≤ H := by positivity
  have hcheb := sum_Ioc_vM_le_cheb A (A + H)
  push_cast at hcheb
  rcases Nat.lt_or_ge A 32 with hA | hA
  · have : (A:ℝ) ≤ 32 := by exact_mod_cast hA.le
    calc _ ≤ c * (A + H) := hcheb
      _ ≤ c * (32 * (H + A / R + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le; nlinarith
      _ ≤ (56 + 32 * c) * (H + A / R + 1) := by nlinarith
  set H' := max H ⌈(A:ℝ) / R⌉₊ with hH'
  have hceil : ((⌈(A:ℝ) / R⌉₊ : ℕ) : ℝ) < A / R + 1 := Nat.ceil_lt_add_one hAR
  have hH'le : (H' : ℝ) ≤ H + A / R + 1 := by
    rw [hH', Nat.cast_max]
    apply max_le <;> linarith
  rcases Nat.lt_or_ge A H' with hAH | hAH
  · have : (A:ℝ) < H' := by exact_mod_cast hAH
    calc _ ≤ c * (A + H) := hcheb
      _ ≤ c * (2 * (H + A / R + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hc0.le; linarith
      _ ≤ (56 + 32 * c) * (H + A / R + 1) := by nlinarith
  · have hA0 : (0:ℝ) < A := lt_of_lt_of_le (by norm_num) (show (32:ℝ) ≤ A by exact_mod_cast hA)
    have h9 : A ^ 9 ≤ H' ^ 10 := by
      have h1 : (A:ℝ) / R ≤ H' := by
        rw [hH', Nat.cast_max]; exact (Nat.le_ceil _).trans (le_max_right _ _)
      have hR10 : 0 < R ^ 10 := by positivity
      have h2 : (A:ℝ) ^ 9 ≤ ((A:ℝ) / R) ^ 10 := by
        rw [div_pow, le_div_iff₀ hR10]
        calc (A:ℝ) ^ 9 * R ^ 10 ≤ (A:ℝ) ^ 9 * A := mul_le_mul_of_nonneg_left hRA (by positivity)
          _ = (A:ℝ) ^ 10 := by ring
      have h3 : ((A:ℝ) / R) ^ 10 ≤ (H':ℝ) ^ 10 := pow_le_pow_left₀ hAR h1 10
      exact_mod_cast h2.trans h3
    have hcore := bt_core A H' hA h9 hAH
    have hsub : ∑ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) ≤
        ∑ n ∈ Finset.Ioc A (A + H'), (ArithmeticFunction.vonMangoldt n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_Ioc] at hn ⊢
        have : H ≤ H' := le_max_left _ _
        omega
      · intro n _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    calc _ ≤ 56 * (H':ℝ) := hsub.trans hcore
      _ ≤ 56 * (H + A / R + 1) := by linarith
      _ ≤ (56 + 32 * c) * (H + A / R + 1) := by nlinarith

/-! ### Mertens-type bound `∑ Λ(n)/n ≤ C log N` -/

theorem sum_vM_div_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤
      2 * (Real.log 4 + 4) * (Real.log N / Real.log 2 + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · have h1 : N = 1 := by omega
    subst h1
    have h0 : ∑ n ∈ Finset.Ioc 0 1, (ArithmeticFunction.vonMangoldt n : ℝ) / n = 0 := by simp
    have h0' : Real.log ((1:ℕ):ℝ) = 0 := by simp
    rw [h0, h0']
    norm_num
    positivity
  set M := N / 2 with hM
  have hMN : M < N := Nat.div_lt_self (by omega) (by norm_num)
  have hM1 : 1 ≤ M := by omega
  have hsplit := Finset.sum_Ioc_consecutive
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) / n) (Nat.zero_le M) hMN.le
  rw [← hsplit]
  have h1 := ih M hMN hM1
  have h2 : ∑ n ∈ Finset.Ioc M N, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤
      2 * (Real.log 4 + 4) := by
    calc ∑ n ∈ Finset.Ioc M N, (ArithmeticFunction.vonMangoldt n : ℝ) / n
          ≤ ∑ n ∈ Finset.Ioc M N, (ArithmeticFunction.vonMangoldt n : ℝ) / ((M:ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Ioc] at hn
          have : (M:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn.1
          exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) this
      _ = (∑ n ∈ Finset.Ioc M N, (ArithmeticFunction.vonMangoldt n : ℝ)) / ((M:ℝ) + 1) := by
          rw [Finset.sum_div]
      _ ≤ (Real.log 4 + 4) * N / ((M:ℝ) + 1) := by
          gcongr; exact sum_Ioc_vM_le_cheb M N
      _ ≤ 2 * (Real.log 4 + 4) := by
          rw [div_le_iff₀ (by positivity)]
          have : (N:ℝ) ≤ 2 * M + 1 := by exact_mod_cast (by omega : N ≤ 2 * M + 1)
          nlinarith
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have h3 : Real.log M + Real.log 2 ≤ Real.log N := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    have : (M:ℝ) * 2 ≤ N := by exact_mod_cast (by omega : M * 2 ≤ N)
    linarith
  calc _ ≤ 2 * (Real.log 4 + 4) * (Real.log M / Real.log 2 + 1) + 2 * (Real.log 4 + 4) :=
        add_le_add h1 h2
    _ = 2 * (Real.log 4 + 4) * ((Real.log M + Real.log 2) / Real.log 2 + 1) := by
        field_simp
    _ ≤ _ := by gcongr

theorem sum_vM_div_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ C * Real.log N := by
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * (Real.log 4 + 4) / Real.log 2, by positivity, ?_⟩
  intro N hN
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h := sum_vM_div_aux N (by omega)
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
  have h1 : Real.log N / Real.log 2 + 1 ≤ 2 * (Real.log N / Real.log 2) := by
    have : 1 ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    linarith
  calc _ ≤ 2 * (Real.log 4 + 4) * (Real.log N / Real.log 2 + 1) := h
    _ ≤ 2 * (Real.log 4 + 4) * (2 * (Real.log N / Real.log 2)) := by gcongr
    _ = _ := by ring

/-! ### The Schur row bound -/

/-- The Gaussian kernel `exp(-T₁²(log m - log n)²/4)`. -/
def Kg (T1 : ℝ) (m n : ℕ) : ℝ := Real.exp (-(T1 ^ 2 * (Real.log m - Real.log n) ^ 2 / 4))

theorem gauss_tail_scalar (j : ℕ) (x : ℝ) (hx : x ≤ ((j:ℝ) + 1) / 4) :
    Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * (2 * j + 5) ≤
      5 * Real.exp 7 * (1 / 2) ^ j := by
  have h1 : (2 * (j:ℝ) + 5) ≤ 5 * Real.exp j := by
    have := Real.add_one_le_exp (j:ℝ)
    have : (0:ℝ) ≤ j := by positivity
    linarith
  have h2 : Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * Real.exp j ≤
      Real.exp 7 * Real.exp (-(j:ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ((j:ℝ) - 5)]
  have h3 : Real.exp (-(j:ℝ)) ≤ (1 / 2) ^ j := by
    rw [show (-(j:ℝ)) = j * (-1) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hE : 0 ≤ Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) := by positivity
  calc Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * (2 * j + 5)
      ≤ Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * (5 * Real.exp j) :=
        mul_le_mul_of_nonneg_left h1 hE
    _ = 5 * (Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * Real.exp j) := by ring
    _ ≤ 5 * (Real.exp 7 * Real.exp (-(j:ℝ))) := by linarith
    _ ≤ 5 * (Real.exp 7 * (1 / 2) ^ j) := by
        gcongr
    _ = _ := by ring

theorem window_bound (CB : ℝ) (hCB : 0 < CB)
    (hbt : ∀ A H : ℕ, ∀ R : ℝ, 1 ≤ R → R ^ 10 ≤ A →
      ∑ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) ≤ CB * (H + A / R + 1))
    (T1 : ℝ) (hT1 : 4 ≤ T1) (N0 N1 m : ℕ) (hN0 : T1 ^ 10 ≤ N0) (hm : m ∈ Finset.Ioc N0 N1)
    (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ (Finset.Ioc N0 N1).filter (fun n : ℕ => |Real.log n - Real.log m| < x),
      (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤
      CB * Real.exp (2 * x) * (2 * x + 3 / T1) := by
  rw [Finset.mem_Ioc] at hm
  have hT1pos : 0 < T1 := by linarith
  have hT1_10 : T1 ≤ T1 ^ 10 := by
    calc T1 = T1 ^ 1 := (pow_one _).symm
      _ ≤ T1 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmr : (N0:ℝ) < m := by exact_mod_cast hm.1
  have hmT : T1 ≤ m := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  set ex := Real.exp x with hexdef
  set emx := Real.exp (-x) with hemxdef
  have hex : 0 < ex := Real.exp_pos x
  have hemx : 0 < emx := Real.exp_pos _
  have hexmx : ex * emx = 1 := by rw [hexdef, hemxdef, ← Real.exp_add]; simp
  have hemx1 : emx ≤ 1 := by rw [hemxdef]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hex1 : 1 ≤ ex := Real.one_le_exp hx
  set filt := (Finset.Ioc N0 N1).filter (fun n : ℕ => |Real.log n - Real.log m| < x) with hfilt
  have hmem : ∀ n ∈ filt, N0 < n ∧ (0:ℝ) < n ∧ (m:ℝ) * emx < n ∧ (n:ℝ) < m * ex := by
    intro n hn
    rw [hfilt, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, _⟩, hv⟩ := hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [abs_lt] at hv
    refine ⟨hn1, hnpos, ?_, ?_⟩
    · have : Real.log m + -x < Real.log n := by linarith
      calc (m:ℝ) * emx = Real.exp (Real.log m + -x) := by rw [Real.exp_add, Real.exp_log hm0]
        _ < Real.exp (Real.log n) := Real.exp_lt_exp.mpr this
        _ = n := Real.exp_log hnpos
    · have : Real.log n < Real.log m + x := by linarith
      calc (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
        _ < Real.exp (Real.log m + x) := Real.exp_lt_exp.mpr this
        _ = m * ex := by rw [Real.exp_add, Real.exp_log hm0]
  set F0 := ⌊(m:ℝ) * emx⌋₊ with hF0
  set F1 := ⌊(m:ℝ) * ex⌋₊ with hF1
  set A := max N0 F0 with hAdef
  set H := F1 - A with hHdef
  have hsub : filt ⊆ Finset.Ioc A (A + H) := by
    intro n hn
    obtain ⟨hn1, hnpos, hlo, hup⟩ := hmem n hn
    have h1 : F0 < n := (Nat.floor_lt (by positivity)).mpr hlo
    have h2 : n ≤ F1 := Nat.le_floor hup.le
    have hA : A < n := max_lt hn1 h1
    rw [Finset.mem_Ioc]
    exact ⟨hA, by omega⟩
  have hF01 : F0 ≤ F1 := Nat.floor_le_floor (by nlinarith)
  have hHle : (H:ℝ) ≤ m * ex - m * emx + 1 := by
    have h1 : H ≤ F1 - F0 := by have : F0 ≤ A := le_max_right _ _
                                omega
    have h2 : (H:ℝ) ≤ ((F1 - F0 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hF01] at h2
    have h3 : (F1:ℝ) ≤ m * ex := Nat.floor_le (by positivity)
    have h4 : (m:ℝ) * emx < F0 + 1 := Nat.lt_floor_add_one _
    linarith
  have hAm : (A:ℝ) ≤ m := by
    have : A ≤ m := max_le hm.1.le (Nat.floor_le_of_le (by nlinarith))
    exact_mod_cast this
  have hterm : ∀ n ∈ filt, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤
      ex / m * (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro n hn
    obtain ⟨_, hnpos, hlo, _⟩ := hmem n hn
    rw [div_eq_mul_one_div, mul_comm]
    apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
    rw [div_le_div_iff₀ hnpos hm0]
    nlinarith
  have hsum : ∑ n ∈ filt, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ CB * (H + A / T1 + 1) := by
    calc ∑ n ∈ filt, (ArithmeticFunction.vonMangoldt n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc A (A + H), (ArithmeticFunction.vonMangoldt n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ _ := hbt A H T1 (by linarith) (by
          have : (N0:ℝ) ≤ A := by exact_mod_cast le_max_left N0 F0
          linarith)
  have hexp2 : Real.exp (2 * x) = ex * ex := by rw [two_mul, Real.exp_add]
  have hdiff : ex - emx ≤ 2 * x * ex := by
    have h1 := Real.add_one_le_exp (-2 * x)
    have h2 : emx = ex * Real.exp (-2 * x) := by
      rw [hemxdef, hexdef, ← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hex.le]
  have hAT : (A:ℝ) / T1 ≤ m / T1 := div_le_div_of_nonneg_right hAm hT1pos.le
  have hinvm : 1 / (m:ℝ) ≤ 1 / T1 := one_div_le_one_div_of_le hT1pos hmT
  calc ∑ n ∈ filt, (ArithmeticFunction.vonMangoldt n : ℝ) / n
      ≤ ∑ n ∈ filt, ex / m * (ArithmeticFunction.vonMangoldt n : ℝ) := Finset.sum_le_sum hterm
    _ = ex / m * ∑ n ∈ filt, (ArithmeticFunction.vonMangoldt n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ ex / m * (CB * (H + A / T1 + 1)) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ex / m * (CB * ((m * ex - m * emx + 1) + m / T1 + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hCB.le
        linarith
    _ = CB * (ex * (ex - emx) + 2 * ex * (1 / m) + ex / T1) := by
        field_simp
        ring
    _ ≤ CB * (ex * (2 * x * ex) + 2 * (ex * ex) * (1 / T1) + (ex * ex) / T1) := by
        apply mul_le_mul_of_nonneg_left _ hCB.le
        have e1 : ex * (ex - emx) ≤ ex * (2 * x * ex) := mul_le_mul_of_nonneg_left hdiff hex.le
        have e2 : 2 * ex * (1 / m) ≤ 2 * (ex * ex) * (1 / T1) := by
          apply mul_le_mul _ hinvm (by positivity) (by positivity)
          nlinarith
        have e3 : ex / T1 ≤ (ex * ex) / T1 := div_le_div_of_nonneg_right (by nlinarith) hT1pos.le
        linarith
    _ = CB * Real.exp (2 * x) * (2 * x + 3 / T1) := by rw [hexp2]; ring

theorem schur_row : ∃ C : ℝ, 0 < C ∧ ∀ T1 : ℝ, 4 ≤ T1 → ∀ N0 N1 m : ℕ, T1 ^ 10 ≤ N0 →
    m ∈ Finset.Ioc N0 N1 →
    ∑ n ∈ Finset.Ioc N0 N1, (ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n ≤ C / T1 := by
  obtain ⟨CB, hCB, hbt⟩ := bt_gen
  refine ⟨CB * (5 * Real.exp 7) * 2, by positivity, ?_⟩
  intro T1 hT1 N0 N1 m hN0 hm
  have hT1pos : 0 < T1 := by linarith
  have hmI := Finset.mem_Ioc.mp hm
  set F := Finset.Ioc N0 N1 with hF
  set J := ⌊T1 * Real.log N1⌋₊ + 1 with hJ
  have hw0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n :=
    fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmN : (m:ℝ) ≤ N1 := by exact_mod_cast hmI.2
  -- step A
  have hA : ∀ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n ≤
      ∑ j ∈ Finset.range J, if T1 * |Real.log n - Real.log m| < j + 1 then
        Real.exp (-((j:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) else 0 := by
    intro n hn
    have hnI := Finset.mem_Ioc.mp hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnN : (n:ℝ) ≤ N1 := by exact_mod_cast hnI.2
    set v := |Real.log n - Real.log m| with hv
    set j0 := ⌊T1 * v⌋₊ with hj0
    have hv0 : 0 ≤ v := abs_nonneg _
    have hj0le : (j0:ℝ) ≤ T1 * v := Nat.floor_le (by positivity)
    have hj0lt : T1 * v < j0 + 1 := Nat.lt_floor_add_one _
    have hvN : v ≤ Real.log N1 := by
      have a1 := Real.log_nonneg hn1
      have a2 := Real.log_nonneg hm1
      have a3 := Real.log_le_log (by linarith) hnN
      have a4 := Real.log_le_log (by linarith) hmN
      rw [hv, abs_le]; constructor <;> linarith
    have hj0J : j0 ∈ Finset.range J := by
      rw [Finset.mem_range]
      have : j0 ≤ ⌊T1 * Real.log N1⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left hvN hT1pos.le)
      omega
    have hK : Kg T1 m n ≤ Real.exp (-((j0:ℝ) ^ 2 / 4)) := by
      unfold Kg
      apply Real.exp_le_exp.mpr
      have h1 : (j0:ℝ) ^ 2 ≤ (T1 * v) ^ 2 := pow_le_pow_left₀ (by positivity) hj0le 2
      have h2 : (T1 * v) ^ 2 = T1 ^ 2 * (Real.log m - Real.log n) ^ 2 := by
        rw [hv, mul_pow, sq_abs]; ring
      linarith
    have hnn : ∀ j ∈ Finset.range J, 0 ≤ (if T1 * v < j + 1 then
        Real.exp (-((j:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) else 0) := by
      intro j _
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hw0 n)
      · exact le_refl _
    calc (ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n
        ≤ Real.exp (-((j0:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hK (hw0 n)
      _ = if T1 * v < j0 + 1 then
            Real.exp (-((j0:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n)
          else 0 := by rw [if_pos hj0lt]
      _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ => if T1 * v < j + 1 then
            Real.exp (-((j:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) else 0)
            hnn hj0J
  -- step B
  have hB : ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n ≤
      ∑ j ∈ Finset.range J, Real.exp (-((j:ℝ) ^ 2 / 4)) *
        ∑ n ∈ F.filter (fun n : ℕ => |Real.log n - Real.log m| < ((j:ℝ) + 1) / T1),
          (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
    calc _ ≤ ∑ n ∈ F, ∑ j ∈ Finset.range J, (if T1 * |Real.log n - Real.log m| < j + 1 then
            Real.exp (-((j:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) else 0) :=
          Finset.sum_le_sum hA
      _ = ∑ j ∈ Finset.range J, ∑ n ∈ F, (if T1 * |Real.log n - Real.log m| < j + 1 then
            Real.exp (-((j:ℝ) ^ 2 / 4)) * ((ArithmeticFunction.vonMangoldt n : ℝ) / n) else 0) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          have hiff : T1 * |Real.log n - Real.log m| < j + 1 ↔
              |Real.log n - Real.log m| < ((j:ℝ) + 1) / T1 := by
            rw [lt_div_iff₀ hT1pos, mul_comm]
          by_cases h : |Real.log n - Real.log m| < ((j:ℝ) + 1) / T1
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  -- step C, D
  have hC : ∀ j ∈ Finset.range J, Real.exp (-((j:ℝ) ^ 2 / 4)) *
        ∑ n ∈ F.filter (fun n : ℕ => |Real.log n - Real.log m| < ((j:ℝ) + 1) / T1),
          (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤
        CB / T1 * (5 * Real.exp 7 * (1 / 2) ^ j) := by
    intro j _
    set x := ((j:ℝ) + 1) / T1 with hx
    have hx0 : 0 ≤ x := by positivity
    have hW := window_bound CB hCB hbt T1 hT1 N0 N1 m hN0 hm x hx0
    have hx4 : x ≤ ((j:ℝ) + 1) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hT1
    have hs := gauss_tail_scalar j x hx4
    have hE0 : 0 ≤ Real.exp (-((j:ℝ) ^ 2 / 4)) := (Real.exp_pos _).le
    have heq : 2 * x + 3 / T1 = (2 * j + 5) / T1 := by rw [hx]; field_simp; ring
    calc Real.exp (-((j:ℝ) ^ 2 / 4)) *
          ∑ n ∈ F.filter (fun n : ℕ => |Real.log n - Real.log m| < x),
            (ArithmeticFunction.vonMangoldt n : ℝ) / n
        ≤ Real.exp (-((j:ℝ) ^ 2 / 4)) * (CB * Real.exp (2 * x) * (2 * x + 3 / T1)) :=
          mul_le_mul_of_nonneg_left hW hE0
      _ = CB / T1 * (Real.exp (-((j:ℝ) ^ 2 / 4)) * Real.exp (2 * x) * (2 * j + 5)) := by
          rw [heq]; field_simp
      _ ≤ CB / T1 * (5 * Real.exp 7 * (1 / 2) ^ j) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  calc _ ≤ _ := hB
    _ ≤ ∑ j ∈ Finset.range J, CB / T1 * (5 * Real.exp 7 * (1 / 2) ^ j) := Finset.sum_le_sum hC
    _ = CB / T1 * (5 * Real.exp 7) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ CB / T1 * (5 * Real.exp 7) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
    _ = CB * (5 * Real.exp 7) * 2 / T1 := by ring

/-! ### Gaussian-weighted mean value -/

/-- `e^{-iut}`. -/
def ee (u t : ℝ) : ℂ := Complex.exp (-(u:ℂ) * I * (t:ℂ))

theorem norm_ee (u t : ℝ) : ‖ee u t‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

theorem continuous_ee (u : ℝ) : Continuous (fun t : ℝ => ee u t) := by
  unfold ee
  fun_prop

theorem cpow_eq_ee (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (n:ℂ) ^ (-((t:ℂ) * I)) = ee (Real.log n) t := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.natCast_log]
  unfold ee
  congr 1
  ring

theorem ee_conj_gauss (u v t T1 : ℝ) :
    ee u t * (starRingEnd ℂ) (ee v t) * ((Real.exp (-(t ^ 2 / T1 ^ 2)) : ℝ) : ℂ) =
      Complex.exp (-(1 / (T1:ℂ) ^ 2) * (t:ℂ) ^ 2 + (-(((u - v : ℝ) : ℂ) * I)) * (t:ℂ) + 0) := by
  unfold ee
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem gauss_hb (T1 : ℝ) (hT1 : 0 < T1) : (-(1 / (T1:ℂ) ^ 2)).re < 0 := by
  have h : (1 / (T1:ℂ) ^ 2) = ((1 / T1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.neg_re, Complex.ofReal_re]
  have : 0 < 1 / T1 ^ 2 := by positivity
  linarith

theorem gauss_term (a : ℝ) (T1 : ℝ) (hT1 : 0 < T1) :
    ∫ t : ℝ, Complex.exp (-(1 / (T1:ℂ) ^ 2) * (t:ℂ) ^ 2 + (-((a:ℂ) * I)) * (t:ℂ) + 0) =
      ((Real.pi * T1 ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((Real.exp (-(T1 ^ 2 * a ^ 2 / 4)) : ℝ) : ℂ) := by
  rw [integral_cexp_quadratic (gauss_hb T1 hT1)]
  have hT : (T1:ℂ) ≠ 0 := by exact_mod_cast hT1.ne'
  congr 1
  · congr 1
    push_cast
    field_simp
  · rw [Complex.ofReal_exp]
    congr 1
    have hsq : (-((a:ℂ) * I)) ^ 2 = -(a:ℂ) ^ 2 := by
      rw [neg_sq, mul_pow, Complex.I_sq]; ring
    rw [hsq]
    push_cast
    field_simp
    ring

theorem gauss_mv (F : Finset ℕ) (b : ℕ → ℂ) (u : ℕ → ℝ) (T1 : ℝ) (hT1 : 0 < T1) :
    ∫ t in (-T1)..T1, ‖∑ n ∈ F, b n * ee (u n) t‖ ^ 2 ≤
      Real.exp 1 * (2 * T1) * ∑ m ∈ F, ∑ n ∈ F,
        ‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4)) := by
  set D := fun t : ℝ => ∑ n ∈ F, b n * ee (u n) t with hD
  set w := fun t : ℝ => Real.exp (-(t ^ 2 / T1 ^ 2)) with hw
  set g := fun t : ℝ => ‖D t‖ ^ 2 * w t with hg
  set q := fun (m n : ℕ) (t : ℝ) => b m * (starRingEnd ℂ) (b n) *
      Complex.exp (-(1 / (T1:ℂ) ^ 2) * (t:ℂ) ^ 2 + (-(((u m - u n : ℝ) : ℂ) * I)) * (t:ℂ) + 0)
    with hq
  have hpt : ∀ t, ((g t : ℝ) : ℂ) = ∑ m ∈ F, ∑ n ∈ F, q m n t := by
    intro t
    simp only [hg, hD, hw, hq]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, ← ee_conj_gauss (u m) (u n) t T1]
    ring
  have hqi : ∀ m n, Integrable (q m n) := by
    intro m n
    exact (integrable_cexp_quadratic' (gauss_hb T1 hT1) _ _).const_mul _
  have hfun : (fun t => ((g t : ℝ) : ℂ)) = fun t => ∑ m ∈ F, ∑ n ∈ F, q m n t := funext hpt
  have hgc : Integrable (fun t => ((g t : ℝ) : ℂ)) := by
    rw [hfun]
    apply integrable_finsetSum
    intro m _
    apply integrable_finsetSum
    intro n _
    exact hqi m n
  have hgi : Integrable g := by
    have := hgc.re
    simpa using this
  have hint : ((∫ t, g t : ℝ) : ℂ) = ∑ m ∈ F, ∑ n ∈ F, b m * (starRingEnd ℂ) (b n) *
      (((Real.pi * T1 ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4)) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal, hfun, integral_finsetSum _ (fun m _ => integrable_finsetSum _
      (fun n _ => hqi m n))]
    apply Finset.sum_congr rfl
    intro m _
    rw [integral_finsetSum _ (fun n _ => hqi m n)]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hq]
    rw [integral_const_mul, gauss_term _ T1 hT1]
  have hnormG : ‖((Real.pi * T1 ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ ≤ 2 * T1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h12 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    rw [h12, ← Real.sqrt_eq_rpow]
    calc √(Real.pi * T1 ^ 2) ≤ √((2 * T1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [Real.pi_le_four])
      _ = 2 * T1 := Real.sqrt_sq (by linarith)
  have hgle : ∫ t, g t ≤ 2 * T1 * ∑ m ∈ F, ∑ n ∈ F,
      ‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4)) := by
    have h1 : ∫ t, g t = (((∫ t, g t : ℝ)) : ℂ).re := by simp
    rw [h1, hint]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ ‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4)) := by positivity
    calc ‖b m‖ * ‖b n‖ * (‖((Real.pi * T1 ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ *
          Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4)))
        = (‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4))) *
            ‖((Real.pi * T1 ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ := by ring
      _ ≤ (‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4))) * (2 * T1) :=
          mul_le_mul_of_nonneg_left hnormG h0
      _ = _ := by ring
  have hDcont : Continuous D := by
    simp only [hD]
    exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_ee (u n)))
  have hgcont : Continuous g := by
    simp only [hg, hw]
    fun_prop
  have hw1 : ∀ t ∈ Set.Icc (-T1) T1, ‖D t‖ ^ 2 ≤ Real.exp 1 * g t := by
    intro t ht
    have ht2 : t ^ 2 ≤ T1 ^ 2 := by nlinarith [ht.1, ht.2]
    have hwt : Real.exp (-1) ≤ w t := by
      simp only [hw]
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, div_le_one (by positivity)]
      exact ht2
    calc ‖D t‖ ^ 2 = Real.exp 1 * (Real.exp (-1) * ‖D t‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp 1 * (w t * ‖D t‖ ^ 2) := by gcongr
      _ = Real.exp 1 * g t := by simp only [hg]; ring
  calc ∫ t in (-T1)..T1, ‖D t‖ ^ 2 ≤ ∫ t in (-T1)..T1, Real.exp 1 * g t :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hDcont.norm.pow 2).intervalIntegrable _ _)
          ((continuous_const.mul hgcont).intervalIntegrable _ _) hw1
    _ = Real.exp 1 * ∫ t in (-T1)..T1, g t := intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp 1 * ∫ t, g t := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_le_integral hgi (Eventually.of_forall (fun t => by positivity))
    _ ≤ Real.exp 1 * (2 * T1 * ∑ m ∈ F, ∑ n ∈ F,
          ‖b m‖ * ‖b n‖ * Real.exp (-(T1 ^ 2 * (u m - u n) ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hgle (Real.exp_pos _).le
    _ = _ := by ring

theorem L2 : ∃ C : ℝ, 0 < C ∧ ∀ T1 : ℝ, 4 ≤ T1 → ∀ N0 N1 : ℕ, T1 ^ 10 ≤ N0 →
    ∀ B : ℝ, 0 ≤ B → ∀ b : ℕ → ℂ,
    (∀ n ∈ Finset.Ioc N0 N1, ‖b n‖ ≤ B * ((ArithmeticFunction.vonMangoldt n : ℝ) / n)) →
    ∫ t in (-T1)..T1, ‖∑ n ∈ Finset.Ioc N0 N1, b n * ee (Real.log n) t‖ ^ 2 ≤
      C * B ^ 2 * Real.log N1 := by
  obtain ⟨CS, hCS, hsch⟩ := schur_row
  obtain ⟨CM, hCM, hmert⟩ := sum_vM_div_le
  refine ⟨Real.exp 1 * 2 * CS * CM, by positivity, ?_⟩
  intro T1 hT1 N0 N1 hN0 B hB b hb
  have hT1pos : 0 < T1 := by linarith
  set F := Finset.Ioc N0 N1 with hF
  have hlogN1 : 0 ≤ Real.log N1 := Real.log_natCast_nonneg N1
  rcases Nat.lt_or_ge N1 2 with hN1 | hN1
  · have hN0' : 1 ≤ N0 := by
      have : (1:ℝ) ≤ N0 := le_trans (one_le_pow₀ (by linarith)) hN0
      exact_mod_cast this
    have hFe : F = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hFe]
    simp only [Finset.sum_empty, norm_zero]
    norm_num
    positivity
  have hrow : ∀ m ∈ F, ∑ n ∈ F, ‖b n‖ * Kg T1 m n ≤ B * (CS / T1) := by
    intro m hm
    calc ∑ n ∈ F, ‖b n‖ * Kg T1 m n
        ≤ ∑ n ∈ F, B * ((ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hb n hn) (Real.exp_pos _).le
      _ = B * ∑ n ∈ F, (ArithmeticFunction.vonMangoldt n : ℝ) / n * Kg T1 m n := by
          rw [Finset.mul_sum]
      _ ≤ B * (CS / T1) := mul_le_mul_of_nonneg_left (hsch T1 hT1 N0 N1 m hN0 hm) hB
  have hcol : ∑ m ∈ F, ‖b m‖ ≤ B * (CM * Real.log N1) := by
    calc ∑ m ∈ F, ‖b m‖ ≤ ∑ m ∈ F, B * ((ArithmeticFunction.vonMangoldt m : ℝ) / m) :=
          Finset.sum_le_sum hb
      _ = B * ∑ m ∈ F, (ArithmeticFunction.vonMangoldt m : ℝ) / m := by rw [Finset.mul_sum]
      _ ≤ B * ∑ m ∈ Finset.Ioc 0 N1, (ArithmeticFunction.vonMangoldt m : ℝ) / m := by
          apply mul_le_mul_of_nonneg_left _ hB
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [hF, Finset.mem_Ioc] at hm ⊢
            omega
          · intro m _ _
            exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg m)
      _ ≤ B * (CM * Real.log N1) := mul_le_mul_of_nonneg_left (hmert N1 hN1) hB
  have hg := gauss_mv F b (fun n => Real.log n) T1 hT1pos
  have hdouble : ∑ m ∈ F, ∑ n ∈ F, ‖b m‖ * ‖b n‖ *
      Real.exp (-(T1 ^ 2 * (Real.log m - Real.log n) ^ 2 / 4)) ≤
      (B * (CS / T1)) * (B * (CM * Real.log N1)) := by
    calc _ = ∑ m ∈ F, ‖b m‖ * ∑ n ∈ F, ‖b n‖ * Kg T1 m n := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          unfold Kg
          ring
      _ ≤ ∑ m ∈ F, ‖b m‖ * (B * (CS / T1)) :=
          Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_left (hrow m hm) (norm_nonneg _))
      _ = (∑ m ∈ F, ‖b m‖) * (B * (CS / T1)) := by rw [Finset.sum_mul]
      _ ≤ (B * (CM * Real.log N1)) * (B * (CS / T1)) :=
          mul_le_mul_of_nonneg_right hcol (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := hg
    _ ≤ Real.exp 1 * (2 * T1) * ((B * (CS / T1)) * (B * (CM * Real.log N1))) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = Real.exp 1 * 2 * CS * CM * B ^ 2 * Real.log N1 := by
        field_simp

/-! ### Derivatives of Dirichlet polynomials -/

/-- The Dirichlet polynomial `∑_{n ∈ F} c_n n^{-it}`. -/
def Dp (F : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ := ∑ n ∈ F, c n * ee (Real.log n) t

/-- Coefficients of the derivative. -/
def cD (c : ℕ → ℂ) : ℕ → ℂ := fun n => c n * (-((Real.log n : ℝ) : ℂ) * I)

theorem hasDerivAt_ee (u t : ℝ) :
    HasDerivAt (fun s : ℝ => ee u s) ((-(u:ℂ) * I) * ee u t) t := by
  have h1 : HasDerivAt (fun s : ℂ => -(u:ℂ) * I * s) (-(u:ℂ) * I * 1) (t:ℂ) :=
    (hasDerivAt_id (t:ℂ)).const_mul (-(u:ℂ) * I)
  have h2 := h1.cexp.comp_ofReal
  have h3 : Complex.exp (-(u:ℂ) * I * (t:ℂ)) * (-(u:ℂ) * I * 1) = (-(u:ℂ) * I) * ee u t := by
    unfold ee; ring
  exact h2.congr_deriv h3

theorem hasDerivAt_Dp (F : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (Dp F c) (Dp F (cD c) t) t := by
  have h := HasDerivAt.sum (u := F) (A := fun n s => c n * ee (Real.log n) s)
    (fun n _ => (hasDerivAt_ee (Real.log n) t).const_mul (c n))
  have hfun : (∑ i ∈ F, fun s => c i * ee (Real.log i) s) = Dp F c := by
    funext s
    simp [Dp, Finset.sum_apply]
  rw [hfun] at h
  refine h.congr_deriv ?_
  unfold Dp cD
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem continuous_Dp (F : Finset ℕ) (c : ℕ → ℂ) : Continuous (Dp F c) := by
  unfold Dp
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_ee _))

/-! ### Gallagher's lemma -/

theorem gallagher_pt (f g f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf'c : Continuous f')
    (hfc : Continuous f) (hgc : Continuous g) (hfg : ∀ t, |f' t| ≤ g t) (δ : ℝ) (hδ : 0 < δ)
    (t0 : ℝ) :
    f t0 ≤ ∫ t in (t0 - δ / 2)..(t0 + δ / 2), (f t / δ + g t) := by
  have hab : t0 - δ / 2 ≤ t0 + δ / 2 := by linarith
  have hfi : ∀ x y, IntervalIntegrable f' volume x y := fun x y => hf'c.intervalIntegrable x y
  have hgi : ∀ x y, IntervalIntegrable g volume x y := fun x y => hgc.intervalIntegrable x y
  have hg0 : ∀ t, 0 ≤ g t := fun t => (abs_nonneg _).trans (hfg t)
  have hpt : ∀ t ∈ Set.Icc (t0 - δ / 2) (t0 + δ / 2),
      f t0 ≤ f t + ∫ s in (t0 - δ / 2)..(t0 + δ / 2), g s := by
    intro t ht
    rcases le_total t t0 with h | h
    · have e1 : ∫ s in t..t0, f' s = f t0 - f t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hfi _ _)
      have e2 : ∫ s in t..t0, f' s ≤ ∫ s in t..t0, g s :=
        intervalIntegral.integral_mono_on h (hfi _ _) (hgi _ _)
          (fun x _ => (le_abs_self _).trans (hfg x))
      have e3 : ∫ s in t..t0, g s ≤ ∫ s in (t0 - δ / 2)..(t0 + δ / 2), g s :=
        intervalIntegral.integral_mono_interval ht.1 h (by linarith)
          (Eventually.of_forall (fun x => by simpa using hg0 x)) (hgi _ _)
      linarith
    · have e1 : ∫ s in t0..t, f' s = f t - f t0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hfi _ _)
      have e2 : ∫ s in t0..t, (-g s) ≤ ∫ s in t0..t, f' s :=
        intervalIntegral.integral_mono_on h (hgi _ _).neg (hfi _ _)
          (fun x _ => by have := neg_abs_le (f' x); have := hfg x; linarith)
      rw [intervalIntegral.integral_neg] at e2
      have e3 : ∫ s in t0..t, g s ≤ ∫ s in (t0 - δ / 2)..(t0 + δ / 2), g s :=
        intervalIntegral.integral_mono_interval (by linarith) h ht.2
          (Eventually.of_forall (fun x => by simpa using hg0 x)) (hgi _ _)
      linarith
  have hint : ∫ _ in (t0 - δ / 2)..(t0 + δ / 2), f t0 ≤
      ∫ t in (t0 - δ / 2)..(t0 + δ / 2), (f t + ∫ s in (t0 - δ / 2)..(t0 + δ / 2), g s) :=
    intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
    ((hfc.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  have hba : t0 + δ / 2 - (t0 - δ / 2) = δ := by ring
  rw [hba] at hint
  rw [intervalIntegral.integral_add ((hfc.div_const δ).intervalIntegrable _ _) (hgi _ _),
    intervalIntegral.integral_div]
  set I := ∫ t in (t0 - δ / 2)..(t0 + δ / 2), f t
  set c := ∫ t in (t0 - δ / 2)..(t0 + δ / 2), g t
  have h2 : f t0 * δ ≤ I + δ * c := by linarith
  calc f t0 = (f t0 * δ) / δ := by field_simp
    _ ≤ (I + δ * c) / δ := by gcongr
    _ = I / δ + c := by field_simp

theorem sum_disjoint_intervals (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t)
    (P : Finset ℝ) (δ T1 : ℝ) (hδ : 0 < δ) (hT1 : 0 ≤ T1)
    (hP : ∀ t ∈ P, -T1 ≤ t - δ / 2 ∧ t + δ / 2 ≤ T1)
    (hsep : ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → δ ≤ |t - t'|) :
    ∑ t ∈ P, ∫ s in (t - δ / 2)..(t + δ / 2), h s ≤ ∫ s in (-T1)..T1, h s := by
  have hdisj : Set.Pairwise (↑P)
      (Function.onFun Disjoint fun t => Set.Ioc (t - δ / 2) (t + δ / 2)) := by
    intro t ht t' ht' hne
    rw [Function.onFun, Set.disjoint_left]
    intro s hs hs'
    rw [Set.mem_Ioc] at hs hs'
    have h1 := hsep t ht t' ht' hne
    have h2 : |t - t'| < δ := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  calc ∑ t ∈ P, ∫ s in (t - δ / 2)..(t + δ / 2), h s
      = ∑ t ∈ P, ∫ s in Set.Ioc (t - δ / 2) (t + δ / 2), h s := by
        apply Finset.sum_congr rfl
        intro t _
        rw [intervalIntegral.integral_of_le (by linarith)]
    _ = ∫ s in ⋃ t ∈ P, Set.Ioc (t - δ / 2) (t + δ / 2), h s := by
        rw [integral_biUnion_finset P (fun t _ => measurableSet_Ioc) hdisj
          (fun t _ => hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    _ ≤ ∫ s in Set.Ioc (-T1) T1, h s := by
        apply setIntegral_mono_set (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (Eventually.of_forall (fun x => by simpa using h0 x))
        apply LE.le.eventuallyLE
        exact Set.iUnion₂_subset (fun t ht => Set.Ioc_subset_Ioc (hP t ht).1 (hP t ht).2)
    _ = ∫ s in (-T1)..T1, h s := (intervalIntegral.integral_of_le (by linarith)).symm

/-! ### Assembly -/

theorem mv_core (CL : ℝ) (hCL : 0 < CL)
    (hL2 : ∀ T1 : ℝ, 4 ≤ T1 → ∀ N0 N1 : ℕ, T1 ^ 10 ≤ N0 → ∀ B : ℝ, 0 ≤ B → ∀ b : ℕ → ℂ,
      (∀ n ∈ Finset.Ioc N0 N1, ‖b n‖ ≤ B * ((ArithmeticFunction.vonMangoldt n : ℝ) / n)) →
      ∫ t in (-T1)..T1, ‖∑ n ∈ Finset.Ioc N0 N1, b n * ee (Real.log n) t‖ ^ 2 ≤
        CL * B ^ 2 * Real.log N1)
    (T : ℝ) (hT : 3 ≤ T) (N0 N1 : ℕ) (hN0 : (T + 3) ^ 10 ≤ (N0 : ℝ)) (hN01 : N0 < N1)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n)
    (P : Finset ℝ) (hPT : ∀ t ∈ P, |t| ≤ T)
    (hPsep : ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → 1 / Real.log (T + 3) ≤ |t - t'|) :
    ∑ t ∈ P, ‖Dp (Finset.Ioc N0 N1) a t‖ ^ 2 ≤ 3 * CL * Real.log N1 ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.Ioc N0 N1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log N1 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / Real.log (T + 3) := ⟨_, rfl⟩
  rw [← hF, ← hL]
  have hlT : 1 ≤ Real.log (T + 3) := by
    have h1 : Real.exp 1 ≤ T + 3 := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hlT
  have hN1r : (T + 3) ^ 10 < (N1 : ℝ) := lt_of_le_of_lt hN0 (by exact_mod_cast hN01)
  have hLT : Real.log (T + 3) ≤ L := by
    have h1 : T + 3 ≤ (T + 3) ^ 10 := by
      calc T + 3 = (T + 3) ^ 1 := (pow_one _).symm
        _ ≤ (T + 3) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hL]
    exact Real.log_le_log (by linarith) (by linarith)
  have hLpos : 0 < L := by linarith
  have h1δ : 1 / δ = Real.log (T + 3) := by rw [hδ, one_div_one_div]
  have hT10 : (T + 1) ^ 10 ≤ (N0 : ℝ) :=
    le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 10) hN0
  have hDc := continuous_Dp F a
  have hD'c := continuous_Dp F (cD a)
  have hfd : ∀ t, HasDerivAt (fun s => ‖Dp F a s‖ ^ 2)
      (2 * inner ℝ (Dp F a t) (Dp F (cD a) t)) t := fun t => (hasDerivAt_Dp F a t).norm_sq
  have hfg : ∀ t, |2 * inner ℝ (Dp F a t) (Dp F (cD a) t)| ≤
      L * ‖Dp F a t‖ ^ 2 + ‖Dp F (cD a) t‖ ^ 2 / L := by
    intro t
    have h1 := abs_real_inner_le_norm (Dp F a t) (Dp F (cD a) t)
    have h2 : 2 * (‖Dp F a t‖ * ‖Dp F (cD a) t‖) ≤
        L * ‖Dp F a t‖ ^ 2 + ‖Dp F (cD a) t‖ ^ 2 / L := by
      have key : L * ‖Dp F a t‖ ^ 2 + ‖Dp F (cD a) t‖ ^ 2 / L -
          2 * (‖Dp F a t‖ * ‖Dp F (cD a) t‖) = (L * ‖Dp F a t‖ - ‖Dp F (cD a) t‖) ^ 2 / L := by
        field_simp
        ring
      have : 0 ≤ (L * ‖Dp F a t‖ - ‖Dp F (cD a) t‖) ^ 2 / L := by positivity
      linarith
    rw [abs_mul, abs_two]
    linarith
  have hfc : Continuous (fun s => ‖Dp F a s‖ ^ 2) := hDc.norm.pow 2
  have hgc : Continuous (fun s => L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L) :=
    (continuous_const.mul (hDc.norm.pow 2)).add ((hD'c.norm.pow 2).div_const L)
  have hf'c : Continuous (fun s => 2 * inner ℝ (Dp F a s) (Dp F (cD a) s)) :=
    continuous_const.mul (hDc.inner hD'c)
  have hpt : ∀ t ∈ P, ‖Dp F a t‖ ^ 2 ≤ ∫ s in (t - δ / 2)..(t + δ / 2),
      (‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) :=
    fun t _ => gallagher_pt (fun s => ‖Dp F a s‖ ^ 2)
      (fun s => L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)
      (fun s => 2 * inner ℝ (Dp F a s) (Dp F (cD a) s)) hfd hf'c hfc hgc hfg δ hδpos t
  have hhc : Continuous (fun s => ‖Dp F a s‖ ^ 2 / δ +
      (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) := (hfc.div_const δ).add hgc
  have hh0 : ∀ s, 0 ≤ ‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L) :=
    fun s => add_nonneg (div_nonneg (by positivity) hδpos.le)
      (add_nonneg (mul_nonneg hLpos.le (by positivity)) (div_nonneg (by positivity) hLpos.le))
  have hsum : ∑ t ∈ P, ∫ s in (t - δ / 2)..(t + δ / 2),
      (‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) ≤
      ∫ s in (-(T + 1))..(T + 1),
      (‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) :=
    sum_disjoint_intervals _ hhc hh0 P δ (T + 1) hδpos (by linarith)
      (fun t ht => by
        have := abs_le.mp (hPT t ht)
        constructor <;> linarith)
      (fun t ht t' ht' hne => by rw [hδ]; exact hPsep t ht t' ht' hne)
  have hI0 : (∫ s in (-(T + 1))..(T + 1), ‖Dp F a s‖ ^ 2) ≤ CL * 1 ^ 2 * L := by
    rw [hL, hF]
    exact hL2 (T + 1) (by linarith) N0 N1 hT10 1 zero_le_one a
      (fun n _ => by rw [one_mul]; exact ha n)
  have hI1 : (∫ s in (-(T + 1))..(T + 1), ‖Dp F (cD a) s‖ ^ 2) ≤ CL * L ^ 2 * L := by
    rw [hL, hF]
    refine hL2 (T + 1) (by linarith) N0 N1 hT10 (Real.log N1) (Real.log_natCast_nonneg N1)
      (cD a) (fun n hn => ?_)
    have hn' := Finset.mem_Ioc.mp hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlogN : Real.log n ≤ Real.log N1 :=
      Real.log_le_log (by linarith) (by exact_mod_cast hn'.2)
    unfold cD
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlogn]
    calc ‖a n‖ * Real.log n ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / n * Real.log N1 :=
          mul_le_mul (ha n) hlogN hlogn (by positivity)
      _ = _ := by ring
  have hint : ∫ s in (-(T + 1))..(T + 1),
      (‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) =
      (∫ s in (-(T + 1))..(T + 1), ‖Dp F a s‖ ^ 2) / δ +
        L * (∫ s in (-(T + 1))..(T + 1), ‖Dp F a s‖ ^ 2) +
        (∫ s in (-(T + 1))..(T + 1), ‖Dp F (cD a) s‖ ^ 2) / L := by
    have hc0 : Continuous (fun s => ‖Dp F a s‖ ^ 2 / δ) := by fun_prop
    have hc1 : Continuous (fun s => L * ‖Dp F a s‖ ^ 2) := by fun_prop
    have hc2 : Continuous (fun s => ‖Dp F (cD a) s‖ ^ 2 / L) := by fun_prop
    rw [intervalIntegral.integral_add (hc0.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _), intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
    ring
  set I0 := ∫ s in (-(T + 1))..(T + 1), ‖Dp F a s‖ ^ 2
  set I1 := ∫ s in (-(T + 1))..(T + 1), ‖Dp F (cD a) s‖ ^ 2
  have e1 : I0 / δ ≤ CL * L * L := by
    rw [div_eq_mul_one_div, h1δ]
    calc I0 * Real.log (T + 3) ≤ (CL * 1 ^ 2 * L) * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_right hI0 (by linarith)
      _ ≤ (CL * 1 ^ 2 * L) * L := mul_le_mul_of_nonneg_left hLT (by positivity)
      _ = CL * L * L := by ring
  have e2 : L * I0 ≤ CL * L * L := by
    calc L * I0 ≤ L * (CL * 1 ^ 2 * L) := mul_le_mul_of_nonneg_left hI0 hLpos.le
      _ = CL * L * L := by ring
  have e3 : I1 / L ≤ CL * L * L := by
    rw [div_le_iff₀ hLpos]
    calc I1 ≤ CL * L ^ 2 * L := hI1
      _ = CL * L * L * L := by ring
  calc ∑ t ∈ P, ‖Dp F a t‖ ^ 2
      ≤ ∑ t ∈ P, ∫ s in (t - δ / 2)..(t + δ / 2),
          (‖Dp F a s‖ ^ 2 / δ + (L * ‖Dp F a s‖ ^ 2 + ‖Dp F (cD a) s‖ ^ 2 / L)) :=
        Finset.sum_le_sum hpt
    _ ≤ _ := hsum
    _ = I0 / δ + L * I0 + I1 / L := hint
    _ ≤ CL * L * L + CL * L * L + CL * L * L := by linarith
    _ = 3 * CL * L ^ 2 := by ring

end HM

end OMAHoheisel
