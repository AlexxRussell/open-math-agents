import Mathlib

/-!
# Degree-five witnesses for MathOverflow 315708

Explicit polynomial certificates for the degree ratio `1/5`.
Source question: https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials
-/

namespace LittlewoodBoundFive

open Polynomial IntermediateField

noncomputable def f : ℤ[X] := X ^ 5 - X ^ 3 - X ^ 2 + X + 1

noncomputable def g : ℤ[X] := X ^ 4 - X ^ 3 - X ^ 2 + 1

noncomputable def h : ℤ[X] := X ^ 5 + C 2 * X ^ 4 + X ^ 3 - C 2 * X ^ 2 - C 2 * X - 1

noncomputable def signedH : ℤ[X] := X ^ 7 + X ^ 6 - X ^ 4 + X ^ 3 - X ^ 2 - X - 1

private noncomputable def quotient : ℤ[X] :=
  X ^ 15 - 5 * X ^ 14 + 6 * X ^ 13 + 6 * X ^ 12 - 8 * X ^ 11 - 23 * X ^ 10 +
    26 * X ^ 9 + 23 * X ^ 8 - 16 * X ^ 7 - 38 * X ^ 6 + 17 * X ^ 5 + 20 * X ^ 4 +
    2 * X ^ 3 - 12 * X ^ 2 + X - 1

theorem h_comp_g : h.comp g = f * quotient := by
  simp only [h, f, g, quotient, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp]
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

theorem signedH_factor : signedH = (X ^ 2 - X + 1) * h := by
  unfold signedH h
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

private theorem f_monic : f.Monic := by
  rw [show f = X ^ 5 + (-(X ^ 3) - X ^ 2 + X + 1) by unfold f; ring]
  apply (monic_X_pow 5).add_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem h_monic : h.Monic := by
  rw [show h = X ^ 5 + (C 2 * X ^ 4 + X ^ 3 - C 2 * X ^ 2 - C 2 * X - 1) by unfold h; ring]
  apply (monic_X_pow 5).add_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem f_degree : f.natDegree = 5 := by unfold f; compute_degree!

private theorem h_degree : h.natDegree = 5 := by unfold h; compute_degree!

private theorem irred_mod2_of_bezout {p A B r : ℤ[X]} (hp : p.Monic) (hpdeg : p.natDegree = 5)
    (certificate : A * (X ^ 4 - X) + B * p - 1 = C 2 * r) :
    Irreducible (p.map (Int.castRingHom ℚ)) := by
  let reduce := Int.castRingHom (ZMod 2)
  have htwo : reduce 2 = 0 := by decide
  have hbez : A.map reduce * (X ^ 4 - X) + B.map reduce * p.map reduce = 1 := by
    apply sub_eq_zero.mp
    simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C, htwo, C_0, zero_mul]
      using congrArg (Polynomial.map reduce) certificate
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map reduce _ hp
  have hdegree : (p.map reduce).natDegree = 5 := (hp.natDegree_map _).trans hpdeg
  apply (irreducible_iff_lt_natDegree_lt (hp.map _).ne_zero
    (not_isUnit_of_natDegree_pos _ (by omega))).mpr
  intro q hq hsmall hdiv
  have hqpos := (Finset.mem_Ioc.mp hsmall).1
  have hqle := (Finset.mem_Ioc.mp hsmall).2
  rw [hdegree] at hqle
  obtain ⟨j, hj, hjq⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos q hqpos) hq.ne_zero
  have hjd2 : j.natDegree ∣ 2 := by
    have hjpos := hj.natDegree_pos
    have hjle := (natDegree_le_of_dvd hjq hq.ne_zero).trans hqle
    interval_cases j.natDegree <;> decide
  have hdiv' : j ∣ (X ^ 4 - X : (ZMod 2)[X]) := by
    simpa only [Nat.card_zmod, show (2 : ℕ) ^ 2 = 4 by decide]
      using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hjd2
  have hone : j ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hdiv' _) (dvd_mul_of_dvd_right (hjq.trans hdiv) _)
  exact hj.not_isUnit (isUnit_iff_dvd_one.mpr hone)

theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply irred_mod2_of_bezout f_monic f_degree (A := X ^ 4 + X ^ 3 + X ^ 2 + 1)
    (B := X ^ 3 + X ^ 2 + 1) (r := X ^ 8 + X ^ 7 - X ^ 5)
  unfold f
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

theorem h_irreducible : Irreducible (h.map (Int.castRingHom ℚ)) := by
  apply irred_mod2_of_bezout h_monic h_degree (A := X ^ 4 + 1) (B := X ^ 3 + X + 1)
    (r := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - 2 * X ^ 2 - 2 * X - 1)
  unfold h
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

private theorem f_real_root : ∃ a : ℝ, f.eval₂ (Int.castRingHom ℝ) a = 0 := by
  apply (intermediate_value_univ (-2 : ℝ) 0 (f.continuous_eval₂ (Int.castRingHom ℝ)))
  constructor <;> norm_num [f]

private noncomputable def evalAt {R : Type*} [CommRing R] (a : R) (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    AdjoinRoot f →+* R := AdjoinRoot.lift _ _ ha

private theorem evalAt_mk {R : Type*} [CommRing R] (a : R)
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (p : ℤ[X]) :
    evalAt a ha (AdjoinRoot.mk f p) = p.eval₂ (Int.castRingHom R) a := rfl

private theorem f4 : f.eval₂ (Int.castRingHom (ZMod 13)) 4 = 0 := by
  simp [f]
  decide

private theorem f8 : f.eval₂ (Int.castRingHom (ZMod 13)) 8 = 0 := by
  simp [f]
  decide

private theorem g4 : g.eval₂ (Int.castRingHom (ZMod 13)) 4 = 8 := by
  simp [g]
  decide

private theorem g8 : g.eval₂ (Int.castRingHom (ZMod 13)) 8 = 11 := by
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

private noncomputable def alphaUnit : (AdjoinRoot f)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.mk f X) (AdjoinRoot.mk f (-(X ^ 4 - X ^ 2 - X + 1))) (by
    apply sub_eq_zero.mp
    rw [← (AdjoinRoot.mk f).map_mul, ← (AdjoinRoot.mk f).map_one,
      ← (AdjoinRoot.mk f).map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨-1, by unfold f; ring⟩)

private noncomputable def hTail : ℤ[X] := X ^ 4 + C 2 * X ^ 3 + X ^ 2 - C 2 * X - C 2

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

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem six_power (a b : ZMod 13) (k l : ℤ) :
    (a ^ k * b ^ l) ^ 6 = (a ^ 6) ^ k * (b ^ 6) ^ l := by
  rw [mul_pow]
  simp only [← zpow_natCast]
  rw [zpow_comm a k, zpow_comm b l]

private theorem even_of_neg_one_zpow {k : ℤ} (hk : (-1 : ZMod 13) ^ k = 1) : Even k := by
  by_contra hn
  rw [neg_one_zpow_eq_ite, if_neg hn] at hk
  exact (by decide : (-1 : ZMod 13) ≠ 1) hk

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
  have hp4 : ((4 : ZMod 13) ^ k * (8 : ZMod 13) ^ l) ^ 6 = 1 := by
    have hy4 : (evalAt 4 f4 y) ^ 6 = 1 := by
      rcases hy with e | e
      · rw [e, map_one, one_pow]
      · rw [e, map_neg, map_one]; decide
    simpa only [y, evalAt_exponents, g4] using hy4
  have hp8 : ((8 : ZMod 13) ^ k * (11 : ZMod 13) ^ l) ^ 6 = 1 := by
    have hy8 : (evalAt 8 f8 y) ^ 6 = 1 := by
      rcases hy with e | e
      · rw [e, map_one, one_pow]
      · rw [e, map_neg, map_one]; decide
    simpa only [y, evalAt_exponents, g8] using hy8
  rw [six_power, show (4 : ZMod 13) ^ 6 = 1 by decide,
    show (8 : ZMod 13) ^ 6 = -1 by decide, one_zpow, one_mul] at hp4
  have hl := even_of_neg_one_zpow hp4
  rw [six_power, show (8 : ZMod 13) ^ 6 = -1 by decide,
    show (11 : ZMod 13) ^ 6 = -1 by decide, hl.neg_one_zpow, mul_one] at hp8
  exact ⟨even_of_neg_one_zpow hp8, hl⟩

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

private theorem signedH_degree : signedH.natDegree = 7 := by unfold signedH; compute_degree!

private theorem f_coeff (i : ℕ) : f.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 5
  · interval_cases i <;> simp [f, coeff_X_pow, coeff_X, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [f_degree]; omega)]
    simp

private theorem signedH_coeff (i : ℕ) : signedH.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 7
  · interval_cases i <;> simp [signedH, coeff_X_pow, coeff_X, coeff_one]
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

/-- The degree ratio is `1/5` for these witnesses in every degree at least seven. -/
theorem witness (d : ℕ) (hd : 7 ≤ d) :
    ∃ (a b : ℂ) (p q : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧
      q.natDegree = d ∧ (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 5 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 5 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 5 := by
  obtain ⟨a, ha⟩ := f_real_root
  let b := g.eval₂ (Int.castRingHom ℝ) a
  have hbr : h.eval₂ (Int.castRingHom ℝ) b = 0 := h_root ha
  have hac : f.eval₂ (Int.castRingHom ℂ) (a : ℂ) = 0 := by rw [eval₂_ofReal, ha, Complex.ofReal_zero]
  have hbc : h.eval₂ (Int.castRingHom ℂ) (b : ℂ) = 0 := by rw [eval₂_ofReal, hbr, Complex.ofReal_zero]
  have hbH : signedH.eval₂ (Int.castRingHom ℂ) (b : ℂ) = 0 := by
    rw [signedH_factor, eval₂_mul, hbc, mul_zero]
  have hHnz : signedH ≠ 0 := by
    intro hz
    have hh := signedH_degree
    rw [hz, natDegree_zero] at hh
    omega
  obtain ⟨p, hp, hpc, hpa⟩ := padded d (by rw [f_degree]; omega) f_monic.ne_zero f_coeff hac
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

end LittlewoodBoundFive
