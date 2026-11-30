import Mathlib

/-!
# Degree-seven witnesses for MathOverflow 315708

The degree ratio is `1/7` for a pair of roots in the septic number field below.
Source question: https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials
Number field: https://www.lmfdb.org/NumberField/7.1.193327.1
-/

namespace LittlewoodBoundSeven

open Polynomial IntermediateField

noncomputable def f : ℤ[X] := X ^ 7 - X ^ 6 + C 2 * X ^ 4 - C 2 * X ^ 3 + C 2 * X - 1

noncomputable def g : ℤ[X] := X ^ 3 + 1

noncomputable def h : ℤ[X] :=
  X ^ 7 - C 2 * X ^ 6 + C 3 * X ^ 5 - C 3 * X ^ 4 + C 3 * X ^ 3 - C 3 * X ^ 2 + X - 1

noncomputable def signedF : ℤ[X] := X ^ 9 + X ^ 6 + X ^ 2 + X - 1

noncomputable def signedH : ℤ[X] := X ^ 12 - X ^ 11 + X ^ 9 - X ^ 7 - X ^ 6 + X ^ 4 - X ^ 2 - 1

private noncomputable def quotient : ℤ[X] :=
  X ^ 14 + X ^ 13 + X ^ 12 + 4 * X ^ 11 + 4 * X ^ 10 + 4 * X ^ 9 + 8 * X ^ 8 +
    7 * X ^ 7 + 6 * X ^ 6 + 8 * X ^ 5 + 6 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1

theorem h_comp_g : h.comp g = f * quotient := by
  simp only [h, f, g, quotient, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp]
  simp only [C_ofNat]
  ring

theorem signedF_factor : signedF = (X ^ 2 + X + 1) * f := by
  unfold signedF f
  simp only [C_ofNat]
  ring

theorem signedH_factor : signedH = (X ^ 5 + X ^ 4 - X ^ 3 - X ^ 2 + X + 1) * h := by
  unfold signedH h
  simp only [C_ofNat]
  ring

private theorem f_monic : f.Monic := by
  rw [show f = X ^ 7 + (-X ^ 6 + C 2 * X ^ 4 - C 2 * X ^ 3 + C 2 * X - 1) by unfold f; ring]
  apply (monic_X_pow 7).add_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem h_monic : h.Monic := by
  rw [show h = X ^ 7 + (-C 2 * X ^ 6 + C 3 * X ^ 5 - C 3 * X ^ 4 + C 3 * X ^ 3 -
    C 3 * X ^ 2 + X - 1) by unfold h; ring]
  apply (monic_X_pow 7).add_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem f_degree : f.natDegree = 7 := by unfold f; compute_degree!

private theorem h_degree : h.natDegree = 7 := by unfold h; compute_degree!

/-- Over `𝔽₂`, every irreducible polynomial of degree at most three divides one of
`X ^ 4 - X` or `X ^ 8 - X`. The Bézout certificate rules out all these factors. -/
private theorem irred_mod2_of_bezout {p A B r : ℤ[X]} (hp : p.Monic) (hpdeg : p.natDegree = 7)
    (certificate : A * ((X ^ 4 - X) * (X ^ 8 - X)) + B * p - 1 = C 2 * r) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  let reduce := Int.castRingHom (ZMod 2)
  have htwo : reduce 2 = 0 := by decide
  have hbez : A.map reduce * ((X ^ 4 - X) * (X ^ 8 - X)) + B.map reduce * p.map reduce = 1 := by
    apply sub_eq_zero.mp
    simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C, htwo, C_0, zero_mul]
      using congrArg (Polynomial.map reduce) certificate
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map reduce _ hp
  have hdegree : (p.map reduce).natDegree = 7 := (hp.natDegree_map _).trans hpdeg
  apply (irreducible_iff_lt_natDegree_lt (hp.map _).ne_zero
    (not_isUnit_of_natDegree_pos _ (by omega))).mpr
  intro q hq hsmall hdiv
  have hqpos := (Finset.mem_Ioc.mp hsmall).1
  have hqle := (Finset.mem_Ioc.mp hsmall).2
  rw [hdegree] at hqle
  obtain ⟨j, hj, hjq⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos q hqpos) hq.ne_zero
  have hjd : j.natDegree ∣ 2 ∨ j.natDegree ∣ 3 := by
    have hjpos := hj.natDegree_pos
    have hjle := (natDegree_le_of_dvd hjq hq.ne_zero).trans hqle
    interval_cases j.natDegree <;> decide
  have hdiv' : j ∣ ((X ^ 4 - X) * (X ^ 8 - X) : (ZMod 2)[X]) := by
    rcases hjd with hd | hd
    · apply dvd_mul_of_dvd_left _ _
      simpa only [Nat.card_zmod, show (2 : ℕ) ^ 2 = 4 by decide]
        using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    · apply dvd_mul_of_dvd_right _ _
      simpa only [Nat.card_zmod, show (2 : ℕ) ^ 3 = 8 by decide]
        using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  have hone : j ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hdiv' _) (dvd_mul_of_dvd_right (hjq.trans hdiv) _)
  exact hj.not_isUnit (isUnit_iff_dvd_one.mpr hone)

theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply irred_mod2_of_bezout f_monic f_degree (A := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
    (B := X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 4 + X ^ 2 + 1)
    (r := X ^ 18 + X ^ 16 + X ^ 15 - X ^ 14 + X ^ 12 - X ^ 11 - X ^ 10 + X ^ 8 -
      X ^ 7 + X ^ 6 + X ^ 4 + X - 1)
  unfold f
  simp only [C_ofNat]
  ring

theorem h_irreducible : Irreducible (h.map (Int.castRingHom ℚ)) := by
  apply irred_mod2_of_bezout h_monic h_degree (A := X ^ 5 + X ^ 4 + X)
    (B := X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1)
    (r := X ^ 17 + X ^ 15 - X ^ 14 + X ^ 13 - X ^ 12 + X ^ 11 - 3 * X ^ 10 - X ^ 8 -
      X ^ 5 - X ^ 2 - 1)
  unfold h
  simp only [C_ofNat]
  ring

private theorem f_real_root : ∃ a : ℝ, f.eval₂ (Int.castRingHom ℝ) a = 0 := by
  apply (intermediate_value_univ (0 : ℝ) 1 (f.continuous_eval₂ (Int.castRingHom ℝ)))
  constructor <;> norm_num [f]

private noncomputable def evalAt {R : Type*} [CommRing R] (a : R) (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    AdjoinRoot f →+* R := AdjoinRoot.lift _ _ ha

private theorem evalAt_mk {R : Type*} [CommRing R] (a : R)
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (p : ℤ[X]) :
    evalAt a ha (AdjoinRoot.mk f p) = p.eval₂ (Int.castRingHom R) a := rfl

private theorem f6 : f.eval₂ (Int.castRingHom (ZMod 29)) 6 = 0 := by
  simp [f]
  decide

private theorem f18 : f.eval₂ (Int.castRingHom (ZMod 29)) 18 = 0 := by
  simp [f]
  decide

private theorem g6 : g.eval₂ (Int.castRingHom (ZMod 29)) 6 = 14 := by
  simp [g]
  decide

private theorem g18 : g.eval₂ (Int.castRingHom (ZMod 29)) 18 = 4 := by
  simp [g]
  decide

private theorem eval₂_ratPoly {R : Type*} [Field R] [Algebra ℚ R] (a : R) (p : ℤ[X]) :
    aeval a (p.map (Int.castRingHom ℚ)) = p.eval₂ (Int.castRingHom R) a := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem evalAt_real_injective {a : ℝ} (ha : f.eval₂ (Int.castRingHom ℝ) a = 0) :
    Function.Injective (evalAt a ha) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  ext z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
  rw [RingHom.mem_ker, Ideal.mem_bot, evalAt_mk, AdjoinRoot.mk_eq_zero, ← eval₂_ratPoly]
  have hroot : aeval a (f.map (Int.castRingHom ℚ)) = 0 := (eval₂_ratPoly a f).trans ha
  exact (f_irreducible.dvd_iff_aeval_eq_zero hroot).trans
    (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective f_monic)

private noncomputable def fTail : ℤ[X] := X ^ 6 - X ^ 5 + C 2 * X ^ 3 - C 2 * X ^ 2 + C 2

private noncomputable def alphaUnit : (AdjoinRoot f)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.mk f X) (AdjoinRoot.mk f fTail) (by
    apply sub_eq_zero.mp
    rw [← (AdjoinRoot.mk f).map_mul, ← (AdjoinRoot.mk f).map_one,
      ← (AdjoinRoot.mk f).map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨1, by unfold f fTail; ring⟩)

private noncomputable def hTail : ℤ[X] :=
  X ^ 6 - C 2 * X ^ 5 + C 3 * X ^ 4 - C 3 * X ^ 3 + C 3 * X ^ 2 - C 3 * X + 1

private theorem h_tail_identity : h = X * hTail - 1 := by unfold h hTail; ring

private noncomputable def betaUnit : (AdjoinRoot f)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.mk f g) (AdjoinRoot.mk f (hTail.comp g)) (by
    apply sub_eq_zero.mp
    rw [← (AdjoinRoot.mk f).map_mul, ← (AdjoinRoot.mk f).map_one,
      ← (AdjoinRoot.mk f).map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨quotient, ?_⟩
    rw [← h_comp_g, h_tail_identity, sub_comp, mul_comp, X_comp, one_comp])

private theorem evalAt_exponents {R : Type*} [Field R] {a : R}
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (k l : ℤ) :
    evalAt a ha (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) =
      a ^ k * (g.eval₂ (Int.castRingHom R) a) ^ l := by
  let e := Units.map (evalAt a ha).toMonoidHom
  change ((e (alphaUnit ^ k * betaUnit ^ l) : Rˣ) : R) = _
  rw [map_mul, map_zpow, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  simp [e, alphaUnit, betaUnit, evalAt]

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem character_power (a b : ZMod 29) (k l : ℤ) :
    (a ^ k * b ^ l) ^ 14 = (a ^ 14) ^ k * (b ^ 14) ^ l := by
  rw [mul_pow]
  simp only [← zpow_natCast]
  rw [zpow_comm a k, zpow_comm b l]

private theorem even_of_neg_one_zpow {k : ℤ} (hk : (-1 : ZMod 29) ^ k = 1) : Even k := by
  by_contra hn
  rw [neg_one_zpow_eq_ite, if_neg hn] at hk
  exact (by decide : (-1 : ZMod 29) ≠ 1) hk

/-- Evaluating in the two residue fields detects the parity of each exponent. -/
private theorem even_relations {a : ℝ} (ha : f.eval₂ (Int.castRingHom ℝ) a = 0) {k l : ℤ}
    (hr : a ^ k * (g.eval₂ (Int.castRingHom ℝ) a) ^ l = 1 ∨
          a ^ k * (g.eval₂ (Int.castRingHom ℝ) a) ^ l = -1) : Even k ∧ Even l := by
  let y : AdjoinRoot f := ↑(alphaUnit ^ k * betaUnit ^ l)
  have hy : y = 1 ∨ y = -1 := by
    rcases hr with e | e
    · left
      apply evalAt_real_injective ha
      rwa [map_one, evalAt_exponents]
    · right
      apply evalAt_real_injective ha
      rwa [map_neg, map_one, evalAt_exponents]
  have hp6 : ((6 : ZMod 29) ^ k * (14 : ZMod 29) ^ l) ^ 14 = 1 := by
    have hy6 : (evalAt 6 f6 y) ^ 14 = 1 := by
      rcases hy with e | e
      · rw [e, map_one, one_pow]
      · rw [e, map_neg, map_one]; decide
    simpa only [y, evalAt_exponents, g6] using hy6
  have hp18 : ((18 : ZMod 29) ^ k * (4 : ZMod 29) ^ l) ^ 14 = 1 := by
    have hy18 : (evalAt 18 f18 y) ^ 14 = 1 := by
      rcases hy with e | e
      · rw [e, map_one, one_pow]
      · rw [e, map_neg, map_one]; decide
    simpa only [y, evalAt_exponents, g18] using hy18
  rw [character_power, show (6 : ZMod 29) ^ 14 = 1 by decide,
    show (14 : ZMod 29) ^ 14 = -1 by decide, one_zpow, one_mul] at hp6
  rw [character_power, show (18 : ZMod 29) ^ 14 = -1 by decide,
    show (4 : ZMod 29) ^ 14 = 1 by decide, one_zpow, mul_one] at hp18
  exact ⟨even_of_neg_one_zpow hp18, even_of_neg_one_zpow hp6⟩

private theorem independent_aux {a b : ℝ}
    (heven : ∀ k l : ℤ, a ^ k * b ^ l = 1 ∨ a ^ k * b ^ l = -1 → Even k ∧ Even l)
    (n : ℕ) : ∀ k l : ℤ, k.natAbs + l.natAbs = n →
      a ^ k * b ^ l = 1 ∨ a ^ k * b ^ l = -1 → k = 0 ∧ l = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k l hmeasure hrel
    by_cases hn : n = 0
    · have hk : k.natAbs = 0 := by omega
      have hl : l.natAbs = 0 := by omega
      exact ⟨Int.natAbs_eq_zero.mp hk, Int.natAbs_eq_zero.mp hl⟩
    · obtain ⟨⟨k', hk⟩, ⟨l', hl⟩⟩ := heven k l hrel
      rw [← two_mul] at hk hl
      have hmeasure' : 2 * k'.natAbs + 2 * l'.natAbs = n := by
        simpa [hk, hl, Int.natAbs_mul] using hmeasure
      have hsmaller : k'.natAbs + l'.natAbs < n := by omega
      have hsq : (a ^ k' * b ^ l') ^ 2 = a ^ k * b ^ l := by
        simp only [mul_pow, hk, hl, zpow_mul', zpow_ofNat]
      rw [← hsq] at hrel
      have hhalf := sq_eq_one_iff.mp (hrel.resolve_right (by nlinarith [sq_nonneg (a ^ k' * b ^ l')]))
      obtain ⟨hk', hl'⟩ := ih _ hsmaller k' l' rfl hhalf
      simp [hk, hl, hk', hl']

private theorem eval₂_ofReal (p : ℤ[X]) (a : ℝ) :
    p.eval₂ (Int.castRingHom ℂ) (a : ℂ) = ↑(p.eval₂ (Int.castRingHom ℝ) a) := by
  change _ = Complex.ofRealHom _
  rw [hom_eval₂]
  congr 1

private theorem degree_of_root {p : ℤ[X]} {x : ℂ} (hp : p.Monic)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    (hx : p.eval₂ (Int.castRingHom ℂ) x = 0) :
    Module.finrank ℚ (adjoin ℚ ({x} : Set ℂ)) = p.natDegree := by
  rw [← eval₂_ratPoly] at hx
  have hm := hp.map (Int.castRingHom ℚ)
  rw [adjoin.finrank ⟨_, hm, hx⟩, ← minpoly.eq_of_irreducible_of_monic hirr hx hm, hp.natDegree_map]

private theorem h_root {a : ℝ} (ha : f.eval₂ (Int.castRingHom ℝ) a = 0) :
    h.eval₂ (Int.castRingHom ℝ) (g.eval₂ (Int.castRingHom ℝ) a) = 0 := by
  rw [← eval₂_comp, h_comp_g, eval₂_mul, ha, zero_mul]

private theorem pair_adjoin (a : ℂ) :
    adjoin ℚ ({a, g.eval₂ (Int.castRingHom ℂ) a} : Set ℂ) = adjoin ℚ ({a} : Set ℂ) := by
  have ha := mem_adjoin_simple_self ℚ a
  have hb : g.eval₂ (Int.castRingHom ℂ) a ∈ adjoin ℚ ({a} : Set ℂ) := by
    rw [mem_adjoin_simple_iff]
    refine ⟨g.map (Int.castRingHom ℚ), 1, ?_⟩
    simp [eval₂_ratPoly]
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rwa [Set.mem_singleton_iff.mp hx]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_adjoin_of_mem ℚ (Set.mem_insert _ _)

private theorem signedF_degree : signedF.natDegree = 9 := by unfold signedF; compute_degree!

private theorem signedH_degree : signedH.natDegree = 12 := by unfold signedH; compute_degree!

private theorem signedF_coeff (i : ℕ) : signedF.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 9
  · interval_cases i <;> simp [signedF, coeff_X_pow, coeff_X, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [signedF_degree]; omega)]
    simp

private theorem signedH_coeff (i : ℕ) : signedH.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 12
  · interval_cases i <;> simp [signedH, coeff_X_pow, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [signedH_degree]; omega)]
    simp

private theorem padded {p : ℤ[X]} (d : ℕ) (hdeg : p.natDegree ≤ d) (hnz : p ≠ 0)
    (hc : ∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) {a : ℂ}
    (ha : p.eval₂ (Int.castRingHom ℂ) a = 0) :
    ∃ q : ℤ[X], q.natDegree = d ∧ (∀ i, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) a = 0 := by
  refine ⟨X ^ (d - p.natDegree) * p, ?_, ?_, ?_⟩
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hnz, natDegree_X_pow]
    omega
  · intro i
    rw [coeff_X_pow_mul']
    split_ifs
    · exact hc _
    · simp
  · rw [eval₂_mul, ha, mul_zero]

/-- The degree ratio is `1/7` for these witnesses in every degree at least twelve. -/
theorem witness (d : ℕ) (hd : 12 ≤ d) :
    ∃ (a b : ℂ) (p q : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧
      q.natDegree = d ∧ (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 7 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 7 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 7 := by
  obtain ⟨a, ha⟩ := f_real_root
  let b := g.eval₂ (Int.castRingHom ℝ) a
  have hbr : h.eval₂ (Int.castRingHom ℝ) b = 0 := h_root ha
  have hac : f.eval₂ (Int.castRingHom ℂ) (a : ℂ) = 0 := by rw [eval₂_ofReal, ha, Complex.ofReal_zero]
  have hbc : h.eval₂ (Int.castRingHom ℂ) (b : ℂ) = 0 := by rw [eval₂_ofReal, hbr, Complex.ofReal_zero]
  have haF : signedF.eval₂ (Int.castRingHom ℂ) (a : ℂ) = 0 := by
    rw [signedF_factor, eval₂_mul, hac, mul_zero]
  have hbH : signedH.eval₂ (Int.castRingHom ℂ) (b : ℂ) = 0 := by
    rw [signedH_factor, eval₂_mul, hbc, mul_zero]
  have hFnz : signedF ≠ 0 := by
    intro hz
    have hh := signedF_degree
    rw [hz, natDegree_zero] at hh
    omega
  have hHnz : signedH ≠ 0 := by
    intro hz
    have hh := signedH_degree
    rw [hz, natDegree_zero] at hh
    omega
  obtain ⟨p, hp, hpc, hpa⟩ := padded d (by rw [signedF_degree]; omega) hFnz signedF_coeff haF
  obtain ⟨q, hq, hqc, hqb⟩ := padded d (by rw [signedH_degree]; omega) hHnz signedH_coeff hbH
  have hanz : a ≠ 0 := by intro e; simp [e, f] at ha
  have hbnz : b ≠ 0 := by intro e; simp [e, h] at hbr
  refine ⟨a, b, p, q, by exact_mod_cast hanz, by exact_mod_cast hbnz, ?_,
    hp, hpc, hpa, hq, hqc, hqb, ?_, ?_, ?_⟩
  · intro k l hrel
    have hr : a ^ k = b ^ l := by exact_mod_cast hrel
    have hr' : a ^ k * b ^ (-l) = 1 := by rw [hr, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero l hbnz)]
    have e := independent_aux (a := a) (b := b) (fun k l => even_relations ha (k := k) (l := l))
      (k.natAbs + (-l).natAbs) k (-l) rfl (Or.inl hr')
    exact ⟨e.1, neg_eq_zero.mp e.2⟩
  · simpa [f_degree] using degree_of_root f_monic f_irreducible hac
  · simpa [h_degree] using degree_of_root h_monic h_irreducible hbc
  · rw [show (b : ℂ) = g.eval₂ (Int.castRingHom ℂ) (a : ℂ) by rw [eval₂_ofReal]]
    rw [pair_adjoin]
    simpa [f_degree] using degree_of_root f_monic f_irreducible hac

end LittlewoodBoundSeven
