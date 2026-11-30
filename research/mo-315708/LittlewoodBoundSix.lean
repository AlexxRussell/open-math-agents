import Mathlib

/-!
# Degree-six witnesses for MathOverflow 315708

Both fundamental units listed in LMFDB field 6.0.10051.1 are roots of
`X^7 + X^5 - X + 1`. A standalone modular certificate proves their independence.

Source question: https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials
Unit pair: https://www.lmfdb.org/NumberField/6.0.10051.1
-/

namespace LittlewoodBoundSix

open Polynomial IntermediateField

noncomputable def f : ℤ[X] :=
  X ^ 6 - X ^ 5 + C 2 * X ^ 4 - C 2 * X ^ 3 + C 2 * X ^ 2 - C 2 * X + 1

noncomputable def g : ℤ[X] := X ^ 5 + C 2 * X ^ 3 - X ^ 2 + X - 1

noncomputable def signedF : ℤ[X] := X ^ 7 + X ^ 5 - X + 1

private noncomputable def quotient : ℤ[X] :=
  X ^ 24 + X ^ 23 + 11 * X ^ 22 + 5 * X ^ 21 + 49 * X ^ 20 - 6 * X ^ 19 +
    120 * X ^ 18 - 99 * X ^ 17 + 200 * X ^ 16 - 312 * X ^ 15 + 303 * X ^ 14 -
    519 * X ^ 13 + 468 * X ^ 12 - 555 * X ^ 11 + 589 * X ^ 10 - 457 * X ^ 9 +
    497 * X ^ 8 - 343 * X ^ 7 + 262 * X ^ 6 - 215 * X ^ 5 + 95 * X ^ 4 -
    80 * X ^ 3 + 36 * X ^ 2 - 9 * X + 11

set_option maxHeartbeats 800000 in
theorem f_comp_g : f.comp g = f * quotient := by
  simp only [f, g, quotient, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp]
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

theorem signedF_factor : signedF = (X + 1) * f := by
  unfold signedF f
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

private theorem f_monic : f.Monic := by
  rw [show f = X ^ 6 + (-(X ^ 5) + C 2 * X ^ 4 - C 2 * X ^ 3 + C 2 * X ^ 2 - C 2 * X + 1) by
    unfold f
    ring]
  apply (monic_X_pow 6).add_of_left
  rw [degree_X_pow]
  compute_degree!

private theorem f_degree : f.natDegree = 6 := by unfold f; compute_degree!

private theorem reduce_certificate {n : ℕ} {A B r : ℤ[X]}
    (certificate : A * (X ^ n - X) + B * f - 1 = C 2 * r) :
    A.map (Int.castRingHom (ZMod 2)) * (X ^ n - X) +
      B.map (Int.castRingHom (ZMod 2)) * f.map (Int.castRingHom (ZMod 2)) = 1 := by
  let reduce := Int.castRingHom (ZMod 2)
  have htwo : reduce 2 = 0 := by decide
  apply sub_eq_zero.mp
  simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C, htwo, C_0, zero_mul]
    using congrArg (Polynomial.map reduce) certificate

private theorem bezout_four :
    ∃ A B : (ZMod 2)[X], A * (X ^ 4 - X) + B * f.map (Int.castRingHom (ZMod 2)) = 1 := by
  refine ⟨_, _, reduce_certificate (A := X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
      (B := X ^ 3 + X + 1) (r := X ^ 9 + 2 * X ^ 7 - X ^ 6 + X ^ 5 - X ^ 4 - X) ?_⟩
  unfold f
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

private theorem bezout_eight :
    ∃ A B : (ZMod 2)[X], A * (X ^ 8 - X) + B * f.map (Int.castRingHom (ZMod 2)) = 1 := by
  refine ⟨_, _, reduce_certificate (A := X ^ 3 + X + 1)
      (B := X ^ 5 + X ^ 4 + X ^ 2 + X + 1)
      (r := X ^ 11 + X ^ 9 + X ^ 8 + X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 - X) ?_⟩
  unfold f
  rw [show (C (2 : ℤ) : ℤ[X]) = 2 by norm_num]
  ring

theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) := by
  let reduce := Int.castRingHom (ZMod 2)
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f_monic.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map reduce _ f_monic
  have hdegree : (f.map reduce).natDegree = 6 := (f_monic.natDegree_map _).trans f_degree
  apply (irreducible_iff_lt_natDegree_lt (f_monic.map _).ne_zero
    (not_isUnit_of_natDegree_pos _ (by omega))).mpr
  intro q hq hsmall hdiv
  have hqpos := (Finset.mem_Ioc.mp hsmall).1
  have hqle := (Finset.mem_Ioc.mp hsmall).2
  rw [hdegree] at hqle
  obtain ⟨j, hj, hjq⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos q hqpos) hq.ne_zero
  have hjpos := hj.natDegree_pos
  have hjle := (natDegree_le_of_dvd hjq hq.ne_zero).trans hqle
  have contradict (n : ℕ) (h : j ∣ (X ^ n - X))
      (cert : ∃ A B : (ZMod 2)[X], A * (X ^ n - X) + B * f.map reduce = 1) : False := by
    obtain ⟨A, B, hab⟩ := cert
    have hone : j ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (hjq.trans hdiv) _)
    exact hj.not_isUnit (isUnit_iff_dvd_one.mpr hone)
  by_cases h3 : j.natDegree = 3
  · apply contradict 8 _ bezout_eight
    have hDvd : j.natDegree ∣ 3 := h3 ▸ dvd_rfl
    simpa only [Nat.card_zmod, show (2 : ℕ) ^ 3 = 8 by decide]
      using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hDvd
  · apply contradict 4 _ bezout_four
    have hDvd : j.natDegree ∣ 2 := by
      have : j.natDegree ≤ 2 := by omega
      interval_cases j.natDegree <;> decide
    simpa only [Nat.card_zmod, show (2 : ℕ) ^ 2 = 4 by decide]
      using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hDvd

private noncomputable def evalAt {R : Type*} [CommRing R] (a : R) (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    AdjoinRoot f →+* R := AdjoinRoot.lift _ _ ha

private theorem evalAt_mk {R : Type*} [CommRing R] (a : R)
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (p : ℤ[X]) :
    evalAt a ha (AdjoinRoot.mk f p) = p.eval₂ (Int.castRingHom R) a := rfl


private theorem f7 : f.eval₂ (Int.castRingHom (ZMod 17)) 7 = 0 := by
  simp [f]
  decide

private theorem f8 : f.eval₂ (Int.castRingHom (ZMod 17)) 8 = 0 := by
  simp [f]
  decide

private theorem f5 : f.eval₂ (Int.castRingHom (ZMod 11)) 5 = 0 := by
  simp [f]
  decide

private theorem g7 : g.eval₂ (Int.castRingHom (ZMod 17)) 7 = 8 := by
  simp [g]
  decide

private theorem g8 : g.eval₂ (Int.castRingHom (ZMod 17)) 8 = 7 := by
  simp [g]
  decide

private theorem eval₂_ratPoly {R : Type*} [Field R] [Algebra ℚ R] (a : R) (p : ℤ[X]) :
    aeval a (p.map (Int.castRingHom ℚ)) = p.eval₂ (Int.castRingHom R) a := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem evalAt_complex_injective {a : ℂ} (ha : f.eval₂ (Int.castRingHom ℂ) a = 0) :
    Function.Injective (evalAt a ha) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  ext z
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
  rw [RingHom.mem_ker, Ideal.mem_bot, evalAt_mk, AdjoinRoot.mk_eq_zero, ← eval₂_ratPoly]
  have hroot : aeval a (f.map (Int.castRingHom ℚ)) = 0 := (eval₂_ratPoly a f).trans ha
  exact (f_irreducible.dvd_iff_aeval_eq_zero hroot).trans
    (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective f_monic)


private noncomputable def fTail : ℤ[X] :=
  X ^ 5 - X ^ 4 + C 2 * X ^ 3 - C 2 * X ^ 2 + C 2 * X - C 2

private theorem f_tail : f = X * fTail + 1 := by unfold f fTail; ring

private noncomputable def alphaUnit : (AdjoinRoot f)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.mk f X) (AdjoinRoot.mk f (-fTail)) (by
    apply sub_eq_zero.mp
    rw [← (AdjoinRoot.mk f).map_mul, ← (AdjoinRoot.mk f).map_one,
      ← (AdjoinRoot.mk f).map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨-1, ?_⟩
    rw [f_tail]
    ring)

private noncomputable def betaUnit : (AdjoinRoot f)ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.mk f g) (AdjoinRoot.mk f ((-fTail).comp g)) (by
    apply sub_eq_zero.mp
    rw [← (AdjoinRoot.mk f).map_mul, ← (AdjoinRoot.mk f).map_one,
      ← (AdjoinRoot.mk f).map_sub, AdjoinRoot.mk_eq_zero]
    refine ⟨-quotient, ?_⟩
    rw [mul_neg, ← f_comp_g, f_tail, add_comp, mul_comp, neg_comp, X_comp, one_comp]
    ring)

private theorem evalAt_exponents {R : Type*} [Field R] {a : R}
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (k l : ℤ) :
    evalAt a ha (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) =
      a ^ k * (g.eval₂ (Int.castRingHom R) a) ^ l := by
  let e := Units.map (evalAt a ha).toMonoidHom
  change ((e (alphaUnit ^ k * betaUnit ^ l) : Rˣ) : R) = _
  rw [map_mul, map_zpow, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  simp [e, alphaUnit, betaUnit, evalAt]

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem eight_power (a b : ZMod 17) (k l : ℤ) :
    (a ^ k * b ^ l) ^ 8 = (a ^ 8) ^ k * (b ^ 8) ^ l := by
  rw [mul_pow]
  simp only [← zpow_natCast]
  rw [zpow_comm a k, zpow_comm b l]

private theorem even_of_neg_one_zpow {k : ℤ} (hk : (-1 : ZMod 17) ^ k = 1) : Even k := by
  by_contra hn
  rw [neg_one_zpow_eq_ite, if_neg hn] at hk
  exact (by decide : (-1 : ZMod 17) ≠ 1) hk


private theorem even_relations {a : ℂ} (ha : f.eval₂ (Int.castRingHom ℂ) a = 0) {k l : ℤ}
    (hr : a ^ k * (g.eval₂ (Int.castRingHom ℂ) a) ^ l = 1 ∨
          a ^ k * (g.eval₂ (Int.castRingHom ℂ) a) ^ l = -1) : Even k ∧ Even l := by
  let y : AdjoinRoot f := ↑(alphaUnit ^ k * betaUnit ^ l)
  have hy : y = 1 ∨ y = -1 := by
    rcases hr with e | e
    · left
      apply evalAt_complex_injective ha
      rwa [map_one, evalAt_exponents]
    · right
      apply evalAt_complex_injective ha
      rwa [map_neg, map_one, evalAt_exponents]
  have power_eq_one {r : ZMod 17} (hr : f.eval₂ (Int.castRingHom (ZMod 17)) r = 0) :
      (r ^ k * (g.eval₂ (Int.castRingHom (ZMod 17)) r) ^ l) ^ 8 = 1 := by
    rw [← evalAt_exponents hr]
    rcases hy with e | e
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = 1 from e, map_one, one_pow]
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = -1 from e, map_neg, map_one]
      decide
  have pk := power_eq_one f7
  have pl := power_eq_one f8
  rw [g7, eight_power, show (7 : ZMod 17) ^ 8 = -1 by decide,
    show (8 : ZMod 17) ^ 8 = 1 by decide, one_zpow, mul_one] at pk
  rw [g8, eight_power, show (8 : ZMod 17) ^ 8 = 1 by decide,
    show (7 : ZMod 17) ^ 8 = -1 by decide, one_zpow, one_mul] at pl
  exact ⟨even_of_neg_one_zpow pk, even_of_neg_one_zpow pl⟩

private theorem no_neg_square (z : AdjoinRoot f) : z ^ 2 ≠ -1 := by
  intro hz
  have e := congrArg (evalAt 5 f5) hz
  rw [map_pow, map_neg, map_one] at e
  exact (by decide : ∀ r : ZMod 11, r ^ 2 ≠ -1) _ e

private theorem unit_powers_no_neg_square {a : ℂ} (ha : f.eval₂ (Int.castRingHom ℂ) a = 0)
    (k l : ℤ) : (a ^ k * (g.eval₂ (Int.castRingHom ℂ) a) ^ l) ^ 2 ≠ -1 := by
  intro h
  apply no_neg_square ↑(alphaUnit ^ k * betaUnit ^ l)
  apply evalAt_complex_injective ha
  rwa [map_pow, map_neg, map_one, evalAt_exponents]

private theorem independent_aux {a b : ℂ}
    (heven : ∀ k l : ℤ, a ^ k * b ^ l = 1 ∨ a ^ k * b ^ l = -1 → Even k ∧ Even l)
    (hno : ∀ k l : ℤ, (a ^ k * b ^ l) ^ 2 ≠ -1)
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
      have hhalf := sq_eq_one_iff.mp (hrel.resolve_right (hno k' l'))
      obtain ⟨hk', hl'⟩ := ih _ hsmaller k' l' rfl hhalf
      simp [hk, hl, hk', hl']

private theorem degree_of_root {p : ℤ[X]} {x : ℂ} (hp : p.Monic)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ)))
    (hx : p.eval₂ (Int.castRingHom ℂ) x = 0) :
    Module.finrank ℚ (adjoin ℚ ({x} : Set ℂ)) = p.natDegree := by
  rw [← eval₂_ratPoly] at hx
  have hm := hp.map (Int.castRingHom ℚ)
  rw [adjoin.finrank ⟨_, hm, hx⟩, ← minpoly.eq_of_irreducible_of_monic hirr hx hm, hp.natDegree_map]


private theorem f_complex_root : ∃ a : ℂ, f.eval₂ (Int.castRingHom ℂ) a = 0 := by
  have hm := f_monic.map (Int.castRingHom ℚ)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ _ (by
    rw [degree_eq_natDegree hm.ne_zero, f_monic.natDegree_map, f_degree]
    decide)
  exact ⟨a, (eval₂_ratPoly a f).symm.trans ha⟩

private theorem g_root {a : ℂ} (ha : f.eval₂ (Int.castRingHom ℂ) a = 0) :
    f.eval₂ (Int.castRingHom ℂ) (g.eval₂ (Int.castRingHom ℂ) a) = 0 := by
  rw [← eval₂_comp, f_comp_g, eval₂_mul, ha, zero_mul]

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


private theorem signedF_degree : signedF.natDegree = 7 := by unfold signedF; compute_degree!

private theorem signedF_coeff (i : ℕ) : signedF.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 7
  · interval_cases i <;> simp [signedF, coeff_X_pow, coeff_X, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [signedF_degree]; omega)]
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


/-- There are degree-six witnesses for the ratio `1/6` in every polynomial degree at least seven. -/
theorem witness (d : ℕ) (hd : 7 ≤ d) :
    ∃ (a b : ℂ) (p q : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧
      q.natDegree = d ∧ (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 6 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 6 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 6 := by
  obtain ⟨a, ha⟩ := f_complex_root
  let b := g.eval₂ (Int.castRingHom ℂ) a
  have hb : f.eval₂ (Int.castRingHom ℂ) b = 0 := g_root ha
  have hS {x : ℂ} (hx : f.eval₂ (Int.castRingHom ℂ) x = 0) :
      signedF.eval₂ (Int.castRingHom ℂ) x = 0 := by
    rw [signedF_factor, eval₂_mul, hx, mul_zero]
  have hSnz : signedF ≠ 0 := fun e => by simpa [e] using signedF_degree
  obtain ⟨p, hp, hpc, hpa⟩ := padded d (by rwa [signedF_degree]) hSnz signedF_coeff (hS ha)
  obtain ⟨q, hq, hqc, hqb⟩ := padded d (by rwa [signedF_degree]) hSnz signedF_coeff (hS hb)
  have hanz : a ≠ 0 := by intro e; simp [e, f] at ha
  have hbnz : b ≠ 0 := by intro e; simp [e, f] at hb
  refine ⟨a, b, p, q, hanz, hbnz, ?_, hp, hpc, hpa, hq, hqc, hqb, ?_, ?_, ?_⟩
  · intro k l hrel
    have hr' : a ^ k * b ^ (-l) = 1 := by rw [hrel, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero l hbnz)]
    have e := independent_aux (a := a) (b := b) (fun k l => even_relations ha (k := k) (l := l))
      (unit_powers_no_neg_square ha) (k.natAbs + (-l).natAbs) k (-l) rfl (Or.inl hr')
    exact ⟨e.1, neg_eq_zero.mp e.2⟩
  · simpa [f_degree] using degree_of_root f_monic f_irreducible ha
  · simpa [f_degree] using degree_of_root f_monic f_irreducible hb
  · change Module.finrank ℚ (adjoin ℚ ({a, g.eval₂ (Int.castRingHom ℂ) a} : Set ℂ)) = 6
    rw [pair_adjoin]
    simpa [f_degree] using degree_of_root f_monic f_irreducible ha

end LittlewoodBoundSix
