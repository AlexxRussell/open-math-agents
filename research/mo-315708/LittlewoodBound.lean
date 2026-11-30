import Mathlib

/-!
# An upper bound for the degree ratio in MathOverflow 315708

The signed polynomial `X^6 - X^5 - X^4 - X^3 - 1` contains a quartic factor
with two multiplicatively independent real roots that generate the same field.
Padding by a monomial gives a degree-ratio witness of `1/4` in every degree
at least six.

Source question: https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials
-/

namespace LittlewoodBound

open Polynomial IntermediateField

private noncomputable def quartic : ℤ[X] := X ^ 4 - C 2 * X ^ 3 + X - 1

private theorem quartic_monic : quartic.Monic := by
  rw [show quartic = X ^ 4 - (C 2 * X ^ 3 - X + 1) by unfold quartic; ring]
  apply (monic_X_pow 4).sub_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem quartic_degree : quartic.natDegree = 4 := by
  unfold quartic
  compute_degree!

private theorem quartic_irreducible : Irreducible (quartic.map (Int.castRingHom ℚ)) := by
  let p : (ZMod 2)[X] := X ^ 4 - X - 1
  have hp : quartic.map (Int.castRingHom (ZMod 2)) = p := by
    ext i
    simp [quartic, p, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> decide
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast quartic_monic.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ quartic_monic
  rw [hp]
  have hdeg : p.natDegree = 4 := by unfold p; compute_degree!
  apply (irreducible_iff_lt_natDegree_lt
    (by intro h; rw [h, natDegree_zero] at hdeg; omega)
    (not_isUnit_of_natDegree_pos p (by omega))).mpr
  intro q hq hsmall hdiv
  have hqpos := (Finset.mem_Ioc.mp hsmall).1
  have hqle := (Finset.mem_Ioc.mp hsmall).2
  rw [hdeg] at hqle
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos q hqpos) hq.ne_zero
  have hgd2 : g.natDegree ∣ 2 := by
    have hgpos := hg.natDegree_pos
    have hgle := (natDegree_le_of_dvd hgd hq.ne_zero).trans hqle
    interval_cases h : g.natDegree <;> decide
  have hdiv' := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hgd2
  rw [show Nat.card (ZMod 2) = 2 by simp] at hdiv'
  norm_num at hdiv'
  have hone : g ∣ (1 : (ZMod 2)[X]) := by
    convert dvd_sub hdiv' (hgd.trans hdiv) using 1
    unfold p
    ring
  exact hg.not_isUnit (isUnit_iff_dvd_one.mpr hone)

private noncomputable def alpha : ℝ := (1 + Real.sqrt (3 + 2 * Real.sqrt 5)) / 2
private noncomputable def beta : ℝ := 1 - alpha
private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private theorem sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private theorem phi_gt_one : 1 < phi := by
  unfold phi
  linarith [sqrt5_bounds.1]

private theorem alpha_bounds : 1 < alpha ∧ alpha < 2 := by
  have hs : 0 ≤ 3 + 2 * Real.sqrt 5 := by linarith [sqrt5_bounds.1]
  have hsq := Real.sq_sqrt hs
  have hn := Real.sqrt_nonneg (3 + 2 * Real.sqrt 5)
  unfold alpha
  constructor <;> nlinarith [sqrt5_bounds.1, sqrt5_bounds.2]

private theorem alpha_beta_mul : alpha * beta = -phi := by
  have hs : 0 ≤ 3 + 2 * Real.sqrt 5 := by linarith [sqrt5_bounds.1]
  unfold beta alpha phi
  nlinarith [Real.sq_sqrt hs]

private theorem quadratic_phi : phi ^ 2 - phi - 1 = 0 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private theorem quartic_eval {x : ℝ} (hx : x ^ 2 - x = phi) :
    aeval (x : ℂ) (quartic.map (Int.castRingHom ℚ)) = 0 := by
  have hreal : x ^ 4 - 2 * x ^ 3 + x - 1 = 0 := by
    calc
      x ^ 4 - 2 * x ^ 3 + x - 1 = (x ^ 2 - x) ^ 2 - (x ^ 2 - x) - 1 := by ring
      _ = 0 := by rw [hx, quadratic_phi]
  have htwo : aeval (x : ℂ) (2 : ℚ[X]) = (2 : ℂ) := by
    rw [show (2 : ℚ[X]) = 1 + 1 by norm_num, map_add, map_one]
    norm_num
  simpa [quartic, htwo] using congrArg Complex.ofReal hreal

private theorem alpha_root : aeval (alpha : ℂ) (quartic.map (Int.castRingHom ℚ)) = 0 := by
  apply quartic_eval
  have h := alpha_beta_mul
  unfold beta at h
  nlinarith [h]

private theorem beta_root : aeval (beta : ℂ) (quartic.map (Int.castRingHom ℚ)) = 0 := by
  apply quartic_eval
  have h := alpha_beta_mul
  unfold beta at h ⊢
  nlinarith [h]

private theorem beta_bounds : -1 < beta ∧ beta < 0 := by
  unfold beta
  constructor <;> linarith [alpha_bounds.1, alpha_bounds.2]

private theorem beta_eq : (beta : ℂ) = 1 - (alpha : ℂ) := by simp [beta]

private theorem alpha_eq : (alpha : ℂ) = 1 - (beta : ℂ) := by rw [beta_eq, sub_sub_cancel]

private theorem integral_of_root {x : ℂ}
    (hx : aeval x (quartic.map (Int.castRingHom ℚ)) = 0) : IsIntegral ℚ x :=
  ⟨_, quartic_monic.map _, hx⟩

private theorem minpoly_of_root {x : ℂ}
    (hx : aeval x (quartic.map (Int.castRingHom ℚ)) = 0) :
    minpoly ℚ x = quartic.map (Int.castRingHom ℚ) :=
  (minpoly.eq_of_irreducible_of_monic quartic_irreducible hx (quartic_monic.map _)).symm

private theorem finrank_of_root {x : ℂ}
    (hx : aeval x (quartic.map (Int.castRingHom ℚ)) = 0) :
    Module.finrank ℚ (adjoin ℚ ({x} : Set ℂ)) = 4 := by
  rw [adjoin.finrank (integral_of_root hx), minpoly_of_root hx,
    quartic_monic.natDegree_map, quartic_degree]

private theorem swap_relation {k l : ℤ} (h : (alpha : ℂ) ^ k = (beta : ℂ) ^ l) :
    (beta : ℂ) ^ k = (alpha : ℂ) ^ l := by
  let K := adjoin ℚ ({(alpha : ℂ)} : Set ℂ)
  let a : K := AdjoinSimple.gen ℚ (alpha : ℂ)
  let b : K := 1 - a
  have hab : a ^ k = b ^ l := by
    apply (algebraMap K ℂ).injective
    rw [map_zpow₀, map_zpow₀]
    rw [beta_eq] at h
    simpa [a, b, AdjoinSimple.gen] using h
  have hbroot : (beta : ℂ) ∈ (minpoly ℚ (alpha : ℂ)).aroots ℂ := by
    rw [minpoly_of_root alpha_root, mem_aroots]
    exact ⟨quartic_irreducible.ne_zero, beta_root⟩
  let root : {x // x ∈ (minpoly ℚ (alpha : ℂ)).aroots ℂ} := ⟨(beta : ℂ), hbroot⟩
  let e : K →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ (integral_of_root alpha_root)).symm root
  have ha : e a = (beta : ℂ) :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ (integral_of_root alpha_root) root
  have hb : e b = (alpha : ℂ) := by rw [show b = 1 - a by rfl, map_sub, map_one, ha, ← alpha_eq]
  calc
    (beta : ℂ) ^ k = e (a ^ k) := by rw [map_zpow₀, ha]
    _ = e (b ^ l) := congrArg e hab
    _ = (alpha : ℂ) ^ l := by rw [map_zpow₀, hb]

private theorem independent {k l : ℤ} (h : (alpha : ℂ) ^ k = (beta : ℂ) ^ l) :
    k = 0 ∧ l = 0 := by
  have hreal : alpha ^ k = beta ^ l := by exact_mod_cast h
  have hswap : beta ^ k = alpha ^ l := by exact_mod_cast swap_relation h
  have hprod : (alpha * beta) ^ k = (alpha * beta) ^ l := by
    rw [mul_zpow, mul_zpow, hreal, hswap, mul_comm]
  have habs := congrArg (fun x : ℝ => |x|) hprod
  simp only [abs_zpow] at habs
  have hprod_gt : 1 < |alpha * beta| := by
    rw [alpha_beta_mul, abs_neg, abs_of_pos (zero_lt_one.trans phi_gt_one)]
    exact phi_gt_one
  have hkl := (zpow_right_injective₀ (zero_lt_one.trans hprod_gt) hprod_gt.ne') habs
  subst l
  have hbne := beta_bounds.2.ne
  have hquot : (alpha / beta) ^ k = 1 := by
    rw [div_zpow, hreal, div_self (zpow_ne_zero k hbne)]
  have hquot_gt : 1 < |alpha / beta| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans alpha_bounds.1), abs_of_neg beta_bounds.2,
      lt_div_iff₀ (neg_pos.mpr beta_bounds.2), one_mul]
    linarith [alpha_bounds.1, beta_bounds.1]
  have hqabs := congrArg (fun x : ℝ => |x|) hquot
  simp only [abs_zpow, abs_one] at hqabs
  have hk := (zpow_eq_one_iff_right₀ (zero_lt_one.trans hquot_gt).le hquot_gt.ne').mp hqabs
  exact ⟨hk, hk⟩

private theorem pair_adjoin :
    adjoin ℚ ({(alpha : ℂ), (beta : ℂ)} : Set ℂ) = adjoin ℚ ({(alpha : ℂ)} : Set ℂ) := by
  have ha := mem_adjoin_simple_self ℚ (alpha : ℂ)
  have hb : (beta : ℂ) ∈ adjoin ℚ ({(alpha : ℂ)} : Set ℂ) := by
    rw [beta_eq]
    exact sub_mem (one_mem _) ha
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rwa [Set.mem_singleton_iff.mp hx]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_adjoin_of_mem ℚ (Set.mem_insert _ _)

private noncomputable def signedPoly : ℤ[X] := X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 - 1

private theorem signedPoly_degree : signedPoly.natDegree = 6 := by
  unfold signedPoly
  compute_degree!

private theorem signedPoly_coeff (i : ℕ) : signedPoly.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 6
  · interval_cases i <;> simp [signedPoly, coeff_X_pow, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [signedPoly_degree]; omega)]
    simp

private theorem signedPoly_root {x : ℂ}
    (hx : aeval x (quartic.map (Int.castRingHom ℚ)) = 0) :
    signedPoly.eval₂ (Int.castRingHom ℂ) x = 0 := by
  have hfactor : signedPoly = (X ^ 2 + X + 1) * quartic := by
    unfold signedPoly quartic
    rw [show (C 2 : ℤ[X]) = 2 by norm_num]
    ring
  have hq : quartic.eval₂ (Int.castRingHom ℂ) x = 0 := by
    simpa [quartic, aeval_def, eval₂_map] using hx
  rw [hfactor, eval₂_mul, hq, mul_zero]

/-- The exact degree ratio is `1/4` for these witnesses, with any prescribed degree `d ≥ 6`. -/
theorem witness (d : ℕ) (hd : 6 ≤ d) :
    ∃ (a b : ℂ) (p : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧ p.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 4 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 4 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 4 := by
  let p : ℤ[X] := X ^ (d - 6) * signedPoly
  have hnonzero : signedPoly ≠ 0 := by
    intro hz
    have h := signedPoly_degree
    rw [hz, natDegree_zero] at h
    omega
  refine ⟨(alpha : ℂ), (beta : ℂ), p, ?_, ?_, fun _ _ => independent, ?_, ?_, ?_, ?_,
    finrank_of_root alpha_root, finrank_of_root beta_root, ?_⟩
  · exact_mod_cast (zero_lt_one.trans alpha_bounds.1).ne'
  · exact_mod_cast beta_bounds.2.ne
  · unfold p
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hnonzero, natDegree_X_pow, signedPoly_degree]
    omega
  · intro i
    unfold p
    rw [coeff_X_pow_mul']
    split_ifs
    · exact signedPoly_coeff _
    · simp
  · unfold p
    rw [eval₂_mul, signedPoly_root alpha_root, mul_zero]
  · unfold p
    rw [eval₂_mul, signedPoly_root beta_root, mul_zero]
  · rw [pair_adjoin]
    exact finrank_of_root alpha_root

end LittlewoodBound
