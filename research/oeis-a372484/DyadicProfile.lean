import OMAReductions.R_oeis_a372484_R1

/- The geometric-sample law is @minimumnz’s registered A372484 result.
The dyadic limiting profile appears in Bruss and O’Cinneide (1990) and
in the public A372484 desk note #505334. -/
namespace DyadicLimit
open Filter OMA.S_oeis_a372484 OMA.R_oeis_a372484_R1
open scoped Topology

noncomputable def kernel (n : ℕ) (z : ℝ) : ℝ :=
  z / 2 * (max 0 (1-z/n))^(n-1)

theorem kernel_limit (z : ℝ) :
    Tendsto (fun n : ℕ => kernel n z) atTop (𝓝 (z/2 * Real.exp (-z))) := by
  have hbase : Tendsto (fun n : ℕ => 1-z/(n:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat z)
  have hpow : Tendsto (fun n : ℕ => (1-z/(n:ℝ))^n) atTop (𝓝 (Real.exp (-z))) := by
    simpa only [neg_div, ←sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-z)
  have hr := (hpow.div hbase (by norm_num : (1:ℝ)≠0)).const_mul (z/2)
  simp only [div_one] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 1, hbase.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hb
  change z/2 * ((1-z/n)^n / (1-z/n)) = _
  unfold kernel
  rw [max_eq_right hb.le]
  congr 1
  apply (div_eq_iff hb.ne').mpr
  rw [←pow_succ, Nat.sub_add_cancel hn]

theorem kernel_bounds (n : ℕ) (hn : 2 ≤ n) (z : ℝ) (hz : 0 < z) :
    0 ≤ kernel n z ∧ kernel n z ≤ z/2 ∧ kernel n z ≤ 4/z := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have h1 : 0 ≤ max 0 (1-z/n) := le_max_left _ _
  have h2 : max 0 (1-z/n) ≤ 1 := max_le (by norm_num) (sub_le_self _ (by positivity))
  refine ⟨by unfold kernel; positivity, mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1 h2), ?_⟩
  by_cases le : z ≤ (n:ℝ)
  · have tnn : 0 ≤ 1-z/n := sub_nonneg.mpr ((div_le_one np).mpr le)
    have n1 : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n-1)
    have nn : ((n-1:ℕ):ℝ) = (n:ℝ) - 1 := by
      simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    let t := z / n * ((n-1:ℕ):ℝ)
    have t_le : t ≤ (n-1:ℕ) := by
      exact mul_le_of_le_one_left n1.le ((div_le_one np).mpr le)
    have t_lb : z/2 ≤ t := by
      dsimp [t]; rw [nn]
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      field_simp; nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hn')]
    have r := Real.one_sub_div_pow_le_exp_neg t_le
    have e : t / ((n-1:ℕ):ℝ) = z/n := by dsimp [t]; field_simp
    rw [e] at r
    have e2 : (z/2)^2 / 2 ≤ Real.exp (z/2) := by
      simpa using Real.pow_div_factorial_le_exp (z/2) (show 0 ≤ z/2 by positivity) 2
    have posit : 0 < Real.exp (z/2) := Real.exp_pos _
    unfold kernel
    rw [max_eq_right tnn]
    calc
      _ ≤ z/2 * Real.exp (-t) := by gcongr
      _ ≤ z/2 * Real.exp (-(z/2)) := by gcongr
      _ ≤ 4/z := by
        rw [Real.exp_neg]
        field_simp
        nlinarith
  · have neg : 1-z/n ≤ 0 := sub_nonpos.mpr ((one_le_div np).mpr (le_of_not_ge le))
    simp [kernel,max_eq_left neg,zero_pow (by omega : n-1≠0)]
    positivity

theorem kernel_majorant {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) (i : ℤ) :
    ‖kernel n (s*(2:ℝ)^i)‖ ≤ (s/2+4/s)*(1/2:ℝ)^i.natAbs := by
  have hp : 0 < s*(2:ℝ)^i := by positivity
  obtain ⟨ha,hb,hc⟩ := kernel_bounds n hn _ hp
  rw [Real.norm_eq_abs,abs_of_nonneg ha]
  cases i with
  | ofNat j =>
    change kernel n (s*(2:ℝ)^(j:ℤ)) ≤ (s/2+4/s)*(1/2:ℝ)^j
    change kernel n (s*(2:ℝ)^(j:ℤ)) ≤ 4/(s*(2:ℝ)^(j:ℤ)) at hc
    rw [zpow_natCast] at hc ⊢
    calc
      _ ≤ 4/(s*2^j) := hc
      _ = (4/s)*(1/2:ℝ)^j := by rw [div_pow,one_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 4/s ≤ s/2+4/s) (by positivity)
  | negSucc j =>
    have e : (2:ℝ)^Int.negSucc j = (1/2:ℝ)^(j+1) := by
      rw [zpow_negSucc, div_pow, one_pow, one_div]
    change kernel n (s*(2:ℝ)^Int.negSucc j) ≤ (s/2+4/s)*(1/2:ℝ)^(j+1)
    rw [e] at hb ⊢
    calc
      _ ≤ s*(1/2:ℝ)^(j+1)/2 := hb
      _ = (s/2)*(1/2:ℝ)^(j+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)


noncomputable def profile (s : ℝ) : ℝ :=
  ∑' l : ℤ, (s * (2:ℝ)^l / 2) * Real.exp (-(s*(2:ℝ)^l))

theorem kernel_tsum_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => ∑' l : ℤ, kernel n (s*(2:ℝ)^l)) atTop (𝓝 (profile s)) := by
  let B := fun i : ℤ => (s/2+4/s) * (1/2:ℝ)^i.natAbs
  have sg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (s/2+4/s)
  have sm : Summable B := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [B] using sg
  apply tendsto_tsum_of_dominated_convergence sm (fun i => kernel_limit _)
  filter_upwards [eventually_ge_atTop 2] with n hn i
  exact kernel_majorant hs hn i

theorem profile_period (s : ℝ) : profile (2*s) = profile s := by
  let f := fun i : ℤ => s*2^i/2 * Real.exp (-(s*(2:ℝ)^i))
  have eq : profile (2*s) = ∑' i : ℤ, f (i+1) := by
    apply tsum_congr
    intro i
    dsimp [f]
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one]
    ring_nf
  rw [eq]
  exact (Equiv.addRight (1:ℤ)).tsum_eq f

theorem probability_as_kernel (s m : ℕ) (hs : 0 < s) (hn : 2 ≤ s*2^m) :
    (p (s*2^m):ℝ) = ∑' i : ℤ, kernel (s*2^m) ((s:ℝ)*(2:ℝ)^i) := by
  let f := fun i : ℤ => kernel (s*2^m) ((s:ℝ)*(2:ℝ)^i)
  let g := fun j : ℕ => (m:ℤ)-(j:ℤ)
  have inj : Function.Injective g := by intro a b h; simpa [g] using h
  have hsp : (0:ℝ) < s := by exact_mod_cast hs
  have nz : (s:ℝ) ≠ 0 := hsp.ne'
  have support : Function.support f ⊆ Set.range g := by
    intro i hi
    by_cases hm : i ≤ (m:ℤ)
    · exact ⟨((m:ℤ)-i).toNat, by dsimp [g]; omega⟩
    · have bigger : (2:ℝ)^((m:ℤ)) < (2:ℝ)^i := (zpow_lt_zpow_iff_right₀ (by norm_num)).mpr (by omega)
      have big : 1 < ((s:ℝ)*2^i)/(s*2^m:ℝ) := by
        apply (one_lt_div (by positivity)).mpr
        exact mul_lt_mul_of_pos_left (by simpa using bigger) hsp
      change f i ≠ 0 at hi
      apply False.elim ∘ hi
      simp [f,kernel,Nat.cast_mul,Nat.cast_pow, max_eq_left (by linarith : 1-(s:ℝ)*2^i/(s*2^m:ℝ)≤0),
        zero_pow (by omega : s*2^m-1≠0)]
  rw [←inj.tsum_eq support, success_law]
  apply tsum_congr
  intro j
  dsimp [f,g,kernel]
  push_cast
  rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  simp only [zpow_natCast]
  have y : (s:ℝ)*(2^m/2^j)/(s*2^m) = (1/2:ℝ)^j := by
    rw [div_pow,one_pow]; field_simp
  rw [y,max_eq_right (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num) : (1/2:ℝ)^j ≤ 1))]
  rw [div_pow,one_pow]
  ring

/-- The success probabilities converge on each integer dyadic ray. -/
theorem probability_dyadic_limit (s : ℕ) (hs : 0 < s) :
    Tendsto (fun m : ℕ => (p (s*2^m):ℝ)) atTop (𝓝 (profile s)) := by
  have hN : Tendsto (fun m : ℕ => s*2^m) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_id
    change n ≤ s*2^n
    have p2 : n < 2^n := Nat.lt_two_pow_self
    exact p2.le.trans (Nat.le_mul_of_pos_left _ hs)
  apply ((kernel_tsum_limit (s:ℝ) (by exact_mod_cast hs)).comp hN).congr'
  filter_upwards [hN.eventually_ge_atTop 2] with m hm
  exact (probability_as_kernel s m hs hm).symm

#print axioms probability_dyadic_limit
#print axioms profile_period

theorem kernel_moving_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {z : ℕ → ℝ} {s : ℝ} (hs : 0<s) (hz : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun m => kernel (N m) (z m)) atTop (𝓝 (s/2 * Real.exp (-s))) := by
  have htop : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  let u := fun i => -(z i)/(N i:ℝ)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_eq_mul_inv] using hz.neg.mul (tendsto_inv_atTop_zero.comp htop)
  have hav := hz.eventually (lt_mem_nhds hs)
  have hne : Tendsto u atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
    filter_upwards [hav, hN.eventually_ge_atTop 1] with m hm hm'
    change -(z m)/(N m:ℝ) ≠ 0
    exact div_ne_zero (neg_ne_zero.mpr hm.ne') (by exact_mod_cast (by omega : N m ≠ 0))
  have deriv : Tendsto (fun t : ℝ => t⁻¹ * Real.log (1+t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)).tendsto_slope_zero
  have he : Tendsto (fun m => (N m:ℝ)*Real.log (1+u m)) atTop (𝓝 (-s)) := by
    have H := hz.neg.mul (deriv.comp hne)
    simp only [mul_one] at H
    apply H.congr'
    filter_upwards [hav, hN.eventually_ge_atTop 1] with m hm hm'
    dsimp [u]
    field_simp [hm.ne']
  have hb : Tendsto (fun m => 1+u m) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hu
  have havb := hb.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hp : Tendsto (fun m => (1+u m)^(N m)) atTop (𝓝 (Real.exp (-s))) := by
    apply ((Real.continuous_exp.tendsto (-s)).comp he).congr'
    filter_upwards [havb] with m hm
    change Real.exp ((N m:ℝ)*Real.log (1+u m)) = _
    rw [Real.exp_nat_mul, Real.exp_log hm]
  have lim := (hz.div_const 2).mul (hp.div hb (by norm_num))
  simp only [div_one] at lim
  apply lim.congr'
  filter_upwards [havb,hN.eventually_ge_atTop 1] with m hm hm'
  have B : 1+u m = 1-z m/N m := by dsimp [u]; ring
  change z m/2*((1+u m)^N m/(1+u m)) = _
  unfold kernel
  rw [←B,max_eq_right hm.le]
  congr 1
  apply (div_eq_iff hm.ne').mpr
  rw [←pow_succ,Nat.sub_add_cancel hm']


theorem rescaled_identity (n m : ℕ) (hn : 2 ≤ n) :
    (p n:ℝ) = ∑' i : ℤ, kernel n (((n:ℝ)/2^m)*(2:ℝ)^i) := by
  have id := probability_as_kernel n 0 (by omega) (by simpa using hn)
  simp only [pow_zero,mul_one] at id
  rw [id]
  let f := fun i : ℤ => kernel n ((n:ℝ)*(2:ℝ)^i)
  calc
    _ = ∑' i : ℤ, f (i + -(m:ℤ)) := ((Equiv.addRight (-(m:ℤ))).tsum_eq f).symm
    _ = _ := by
      apply tsum_congr
      intro i
      dsimp [f]
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_neg,zpow_natCast]
      congr 1
      ring

theorem probability_phase_limit (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    {s : ℝ} (hs : 0 < s) (hphase : Tendsto (fun m => (N m:ℝ)/2^m) atTop (𝓝 s)) :
    Tendsto (fun m => (p (N m):ℝ)) atTop (𝓝 (profile s)) := by
  let x := fun m => (N m:ℝ)/2^m
  let B := fun i : ℤ => (s+8/s) * (1/2:ℝ)^i.natAbs
  have sg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (s+8/s)
  have sm : Summable B := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [B] using sg
  have point (i : ℤ) : Tendsto (fun m => kernel (N m) (x m*(2:ℝ)^i)) atTop
      (𝓝 (s*2^i/2 * Real.exp (-(s*(2:ℝ)^i)))) :=
    kernel_moving_limit hN (by positivity) (hphase.mul_const _)
  have bound : ∀ᶠ m in atTop, ∀ i : ℤ, ‖kernel (N m) (x m*(2:ℝ)^i)‖ ≤ B i := by
    filter_upwards [hN.eventually_ge_atTop 2,
      hphase.eventually (lt_mem_nhds (show s/2 < s by linarith)),
      hphase.eventually (gt_mem_nhds (show s < 2*s by linarith))] with m hm hlow hhi
    change s/2 < x m at hlow
    change x m < 2*s at hhi
    have hpos : 0 < x m := by linarith
    have rat : 4 / x m ≤ 8 / s := by
      apply (div_le_div_iff₀ hpos hs).mpr
      linarith
    intro i
    exact (kernel_majorant hpos hm i).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply (tendsto_tsum_of_dominated_convergence sm point bound).congr'
  filter_upwards [hN.eventually_ge_atTop 2] with m hm
  exact (rescaled_identity (N m) m hm).symm

/-- The limiting profile governs every positive real dyadic phase, including irrational ones. -/
theorem probability_floor_dyadic_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun m : ℕ => (p ⌊s*2^m⌋₊ : ℝ)) atTop (𝓝 (profile s)) := by
  have inf : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply probability_phase_limit (fun m : ℕ => ⌊s*2^m⌋₊) (tendsto_nat_floor_atTop.comp (inf.const_mul_atTop hs)) hs
  exact (tendsto_nat_floor_mul_div_atTop hs.le).comp inf

#print axioms probability_phase_limit
#print axioms probability_floor_dyadic_limit

end DyadicLimit
