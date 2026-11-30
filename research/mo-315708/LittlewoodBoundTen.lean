import Mathlib

/-!
# Degree-ten witnesses for MathOverflow 315708

Two independent conjugate units in one decic field are roots of the same
signed degree-twelve polynomial. Modulo 2 the minimal polynomial factors
as 5+5, while modulo 3 it factors as 2+4+4. The independence certificate
uses the two reductions at 97 and a reduction at 31.

Source: https://mathoverflow.net/questions/315708
-/

namespace LittlewoodBoundTen
open Polynomial IntermediateField UniqueFactorizationMonoid

noncomputable def f : ℤ[X] :=
  X ^ 10 - C 3 * X ^ 9 + C 5 * X ^ 8 - C 6 * X ^ 7 + C 7 * X ^ 6 - C 7 * X ^ 5 + C 6 * X ^ 4 - C 5 * X ^ 3 + C 4 * X ^ 2 - C 2 * X + 1

noncomputable def g : ℤ[X] :=
  -X ^ 9 + C 2 * X ^ 8 - C 2 * X ^ 7 + X ^ 6 - C 2 * X ^ 5 + C 2 * X ^ 4 - X ^ 3 + X ^ 2 - X

noncomputable def signedF : ℤ[X] :=
  X ^ 12 - X ^ 11 + X ^ 9 + X ^ 7 - X ^ 6 + X ^ 3 + X ^ 2 + 1

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private noncomputable def quotient : ℤ[X] :=
  X ^ 80 - 17 * X ^ 79 + 144 * X ^ 78 - 807 * X ^ 77 + 3370 * X ^ 76 - 11249 * X ^ 75 + 31563 * X ^ 74 - 77452 * X ^ 73 + 171433 * X ^ 72 - 349865 * X ^ 71 + 667642 * X ^ 70 - 1202053 * X ^ 69 + 2055773 * X ^ 68 - 3358624 * X ^ 67 + 5265563 * X ^ 66 - 7948973 * X ^ 65 + 11586990 * X ^ 64 - 16348659 * X ^ 63 + 22372943 * X ^ 62 - 29743514 * X ^ 61 + 38467726 * X ^ 60 - 48460369 * X ^ 59 + 59527567 * X ^ 58 - 71360289 * X ^ 57 + 83547977 * X ^ 56 - 95600185 * X ^ 55 + 106969410 * X ^ 54 - 117092464 * X ^ 53 + 125444706 * X ^ 52 - 131577219 * X ^ 51 + 135147218 * X ^ 50 - 135961189 * X ^ 49 + 133995137 * X ^ 48 - 129377501 * X ^ 47 + 122380960 * X ^ 46 - 113414217 * X ^ 45 + 102968761 * X ^ 44 - 91565604 * X ^ 43 + 79738500 * X ^ 42 - 67992926 * X ^ 41 + 56748477 * X ^ 40 - 46336396 * X ^ 39 + 37005879 * X ^ 38 - 28893787 * X ^ 37 + 22034511 * X ^ 36 - 16404213 * X ^ 35 + 11918962 * X ^ 34 - 8438224 * X ^ 33 + 5813512 * X ^ 32 - 3899679 * X ^ 31 + 2541573 * X ^ 30 - 1603276 * X ^ 29 + 981837 * X ^ 28 - 583660 * X ^ 27 + 332664 * X ^ 26 - 183474 * X ^ 25 + 99915 * X ^ 24 - 51411 * X ^ 23 + 25374 * X ^ 22 - 13933 * X ^ 21 + 7142 * X ^ 20 - 3135 * X ^ 19 + 2374 * X ^ 18 - 1494 * X ^ 17 + 402 * X ^ 16 - 516 * X ^ 15 + 418 * X ^ 14 + 49 * X ^ 13 + 77 * X ^ 12 - 120 * X ^ 11 - 73 * X ^ 10 + X ^ 9 + 47 * X ^ 8 + 34 * X ^ 7 - 2 * X ^ 6 - 16 * X ^ 5 - 11 * X ^ 4 + 6 * X ^ 2 + 4 * X + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem f_comp_g : f.comp g = f * quotient := by
  simp only [f, g, quotient, sub_comp, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp]
  simp only [C_ofNat]
  ring

theorem signedF_factor : signedF = (X + 1) ^ 2 * f := by
  simp only [signedF, f, C_ofNat]
  ring

private noncomputable def p2a : ℤ[X] :=
  X ^ 5 + X ^ 2 + 1

private noncomputable def p2b : ℤ[X] :=
  X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1

private noncomputable def p3a : ℤ[X] :=
  X ^ 2 + X - 1

private noncomputable def p3b : ℤ[X] :=
  X ^ 4 + X ^ 2 - X + 1

private noncomputable def p3c : ℤ[X] :=
  X ^ 4 - X ^ 3 - 1

private theorem f_degree : f.natDegree = 10 := by unfold f; compute_degree!
private theorem f_monic : f.Monic := by
  rw [Monic, leadingCoeff, f_degree]
  simp [f, coeff_X_pow, coeff_X, coeff_one]

private theorem p2a_degree : p2a.natDegree = 5 := by unfold p2a; compute_degree!
private theorem p2a_monic : p2a.Monic := by
  rw [Monic, leadingCoeff, p2a_degree]
  simp [p2a, coeff_X_pow, coeff_one]

private theorem p2b_degree : p2b.natDegree = 5 := by unfold p2b; compute_degree!
private theorem p2b_monic : p2b.Monic := by
  rw [Monic, leadingCoeff, p2b_degree]
  simp [p2b, coeff_X_pow, coeff_one]

private theorem p3a_degree : p3a.natDegree = 2 := by unfold p3a; compute_degree!
private theorem p3a_monic : p3a.Monic := by
  rw [Monic, leadingCoeff, p3a_degree]
  simp [p3a, coeff_X_pow, coeff_X, coeff_one]

private theorem p3b_degree : p3b.natDegree = 4 := by unfold p3b; compute_degree!
private theorem p3b_monic : p3b.Monic := by
  rw [Monic, leadingCoeff, p3b_degree]
  simp [p3b, coeff_X_pow, coeff_X, coeff_one]

private theorem p3c_degree : p3c.natDegree = 4 := by unfold p3c; compute_degree!
private theorem p3c_monic : p3c.Monic := by
  rw [Monic, leadingCoeff, p3c_degree]
  simp [p3c, coeff_X_pow, coeff_one]

private abbrev reduce (p : ℕ) := Int.castRingHom (ZMod p)

private theorem irred_of_bezout {p r : ℕ} [Fact p.Prime] {q A B E : ℤ[X]}
    (hq : q.Monic) (hpos : 0 < q.natDegree) (hbound : q.natDegree / 2 ≤ r) (hr : r ≤ 2)
    (hcert : A * (X ^ (p ^ r) - X) + B * q - 1 = C (p : ℤ) * E) :
    Irreducible (q.map (reduce p)) := by
  have hz : reduce p (p : ℤ) = 0 := by simp
  have hm := hq.map (reduce p)
  have hd := hq.natDegree_map (reduce p)
  have hbez : A.map (reduce p) * (X ^ (p ^ r) - X) + B.map (reduce p) * q.map (reduce p) = 1 := by
    apply sub_eq_zero.mp
    simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C, hz, C_0, zero_mul]
      using congrArg (Polynomial.map (reduce p)) hcert
  apply (irreducible_iff_lt_natDegree_lt hm.ne_zero
    (not_isUnit_of_natDegree_pos _ (hd.symm ▸ hpos))).mpr
  intro k hk hsmall hdiv
  have hkp := (Finset.mem_Ioc.mp hsmall).1
  have hkb := (Finset.mem_Ioc.mp hsmall).2
  rw [hd] at hkb
  obtain ⟨j, hj, hjk⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos k hkp) hk.ne_zero
  have hdivr : j.natDegree ∣ r := by
    have hj0 := hj.natDegree_pos
    have hjr := (natDegree_le_of_dvd hjk hk.ne_zero).trans (hkb.trans hbound)
    interval_cases r <;> interval_cases j.natDegree <;> decide
  have hjX : j ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) := by
    simpa only [Nat.card_zmod] using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdivr
  have hj1 : j ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hjX _) (dvd_mul_of_dvd_right (hjk.trans hdiv) _)
  exact hj.not_isUnit (isUnit_iff_dvd_one.mpr hj1)

private theorem p2a_irred : Irreducible (p2a.map (reduce 2)) := by
  apply irred_of_bezout (r := 2) p2a_monic (by rw [p2a_degree]; decide)
    (by rw [p2a_degree]) (by decide) (A := X)
    (B := 1) (E := X ^ 5)
  norm_num [p2a]
  ring

private theorem p2b_irred : Irreducible (p2b.map (reduce 2)) := by
  apply irred_of_bezout (r := 2) p2b_monic (by rw [p2b_degree]; decide)
    (by rw [p2b_degree]) (by decide) (A := X ^ 4)
    (B := X ^ 3 + X ^ 2 + 1) (E := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2)
  norm_num [p2b]
  ring

private theorem p3a_irred : Irreducible (p3a.map (reduce 3)) := by
  apply irred_of_bezout (r := 1) p3a_monic (by rw [p3a_degree]; decide)
    (by rw [p3a_degree]) (by decide) (A := -X + 1)
    (B := X ^ 2 + X - 1) (E := X ^ 3 - X)
  norm_num [p3a]
  ring

private theorem p3b_irred : Irreducible (p3b.map (reduce 3)) := by
  apply irred_of_bezout (r := 2) p3b_monic (by rw [p3b_degree]; decide)
    (by rw [p3b_degree]) (by decide) (A := X ^ 2 + X - 1)
    (B := -X ^ 7 - X ^ 6 - X ^ 5 + X ^ 3 + 1) (E := -X ^ 9)
  norm_num [p3b]
  ring

private theorem p3c_irred : Irreducible (p3c.map (reduce 3)) := by
  apply irred_of_bezout (r := 2) p3c_monic (by rw [p3c_degree]; decide)
    (by rw [p3c_degree]) (by decide) (A := X ^ 3 + X + 1)
    (B := -X ^ 8 - X ^ 7 + X ^ 6 - X ^ 4 + X ^ 3 - X ^ 2 - X - 1) (E := X ^ 10 + X ^ 7 - X ^ 6)
  norm_num [p3c]
  ring

private theorem f_mod2 : f.map (reduce 2) = p2a.map (reduce 2) * p2b.map (reduce 2) := by
  have h : f = p2a * p2b + C 2 * (-2 * X ^ 9 + 2 * X ^ 8 - 4 * X ^ 7 + 3 * X ^ 6 - 5 * X ^ 5 + 2 * X ^ 4 - 3 * X ^ 3 + X ^ 2 - X) := by
    simp only [f, p2a, p2b, C_ofNat]
    ring
  have hz : reduce 2 2 = 0 := by decide
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hz, C_0, zero_mul, add_zero]
    using congrArg (Polynomial.map (reduce 2)) h

private theorem f_mod3 : f.map (reduce 3) = p3a.map (reduce 3) * p3b.map (reduce 3) * p3c.map (reduce 3) := by
  have h : f = p3a * p3b * p3c + C 3 * (-X ^ 9 + 2 * X ^ 8 - 2 * X ^ 7 + 3 * X ^ 6 - 3 * X ^ 5 + 3 * X ^ 4 - 2 * X ^ 3 + X ^ 2) := by
    simp only [f, p3a, p3b, p3c, C_ofNat]
    ring
  have hz : reduce 3 3 = 0 := by decide
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hz, C_0, zero_mul, add_zero]
    using congrArg (Polynomial.map (reduce 3)) h

private theorem factors_deg2 :
    ((normalizedFactors (f.map (reduce 2))).map natDegree) = (5 ::ₘ 5 ::ₘ 0 : Multiset ℕ) := by
  rw [f_mod2, normalizedFactors_mul p2a_irred.ne_zero p2b_irred.ne_zero,
    normalizedFactors_irreducible p2a_irred, normalizedFactors_irreducible p2b_irred,
    (p2a_monic.map _).normalize_eq_self, (p2b_monic.map _).normalize_eq_self]
  simp [p2a_monic.natDegree_map, p2b_monic.natDegree_map, p2a_degree, p2b_degree]

private theorem factors_deg3 :
    ((normalizedFactors (f.map (reduce 3))).map natDegree) = (2 ::ₘ 4 ::ₘ 4 ::ₘ 0 : Multiset ℕ) := by
  rw [f_mod3, normalizedFactors_mul (mul_ne_zero p3a_irred.ne_zero p3b_irred.ne_zero) p3c_irred.ne_zero,
    normalizedFactors_mul p3a_irred.ne_zero p3b_irred.ne_zero,
    normalizedFactors_irreducible p3a_irred, normalizedFactors_irreducible p3b_irred,
    normalizedFactors_irreducible p3c_irred, (p3a_monic.map _).normalize_eq_self,
    (p3b_monic.map _).normalize_eq_self, (p3c_monic.map _).normalize_eq_self]
  simp [p3a_monic.natDegree_map, p3b_monic.natDegree_map, p3c_monic.natDegree_map,
    p3a_degree, p3b_degree, p3c_degree, Multiset.singleton_add]

private theorem degree_sum_factors {K : Type*} [Field K] [DecidableEq K] {q : K[X]} (hq : q.Monic) :
    ((normalizedFactors q).map natDegree).sum = q.natDegree := by
  rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors q), prod_normalizedFactors_eq hq.ne_zero,
    hq.normalize_eq_self]

private theorem degree_of_divisor_mod {p : ℕ} [Fact p.Prime] {q : ℤ[X]} (hq : q.Monic) (hdiv : q ∣ f) :
    q.natDegree ∈ (((normalizedFactors (f.map (reduce p))).map natDegree).powerset.map Multiset.sum) := by
  have hm := hq.map (reduce p)
  let s := normalizedFactors (q.map (reduce p))
  have hle : s ≤ normalizedFactors (f.map (reduce p)) :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero (f_monic.map _).ne_zero).mp
      (map_dvd (Polynomial.mapRingHom (reduce p)) hdiv)
  apply Multiset.mem_map.mpr
  refine ⟨s.map natDegree, Multiset.mem_powerset.mpr (Multiset.map_le_map hle), ?_⟩
  rw [show (s.map natDegree).sum = (q.map (reduce p)).natDegree from degree_sum_factors hm,
    hq.natDegree_map]

private theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f_monic.isPrimitive).mp
  have hf1 : f ≠ 1 := by intro hz; have hd := f_degree; rw [hz, natDegree_one] at hd; omega
  apply (f_monic.irreducible_iff_lt_natDegree_lt hf1).mpr
  intro q hq hsmall hdiv
  have hd0 := (Finset.mem_Ioc.mp hsmall).1
  have hd4 := (Finset.mem_Ioc.mp hsmall).2
  rw [f_degree] at hd4
  have hm2 := degree_of_divisor_mod (p := 2) hq hdiv
  rw [factors_deg2] at hm2
  have hposs : (((5 ::ₘ 5 ::ₘ 0 : Multiset ℕ).powerset).map Multiset.sum) =
      (0 ::ₘ 5 ::ₘ 5 ::ₘ 10 ::ₘ 0 : Multiset ℕ) := by decide
  have hq5 : q.natDegree = 5 := by
    rw [hposs] at hm2
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm2
    omega
  have hm3 := degree_of_divisor_mod (p := 3) hq hdiv
  rw [factors_deg3, hq5] at hm3
  exact (by decide : 5 ∉ ((2 ::ₘ 4 ::ₘ 4 ::ₘ (0 : Multiset ℕ)).powerset.map Multiset.sum)) hm3

private noncomputable def evalAt {R : Type*} [CommRing R] (a : R) (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    AdjoinRoot f →+* R := AdjoinRoot.lift _ _ ha

private theorem evalAt_mk {R : Type*} [CommRing R] (a : R)
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (p : ℤ[X]) :
    evalAt a ha (AdjoinRoot.mk f p) = p.eval₂ (Int.castRingHom R) a := rfl


private theorem f77 : f.eval₂ (Int.castRingHom (ZMod 97)) 77 = 0 := by
  simp [f]
  decide

private theorem f54 : f.eval₂ (Int.castRingHom (ZMod 97)) 54 = 0 := by
  simp [f]
  decide

private theorem f3 : f.eval₂ (Int.castRingHom (ZMod 31)) 3 = 0 := by
  simp [f]
  decide

private theorem g77 : g.eval₂ (Int.castRingHom (ZMod 97)) 77 = 54 := by
  simp [g]
  decide

private theorem g54 : g.eval₂ (Int.castRingHom (ZMod 97)) 54 = 77 := by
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
  X ^ 9 - C 3 * X ^ 8 + C 5 * X ^ 7 - C 6 * X ^ 6 + C 7 * X ^ 5 - C 7 * X ^ 4 + C 6 * X ^ 3 - C 5 * X ^ 2 + C 4 * X - C 2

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

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩

private theorem character_power (a b : ZMod 97) (k l : ℤ) :
    (a ^ k * b ^ l) ^ 48 = (a ^ 48) ^ k * (b ^ 48) ^ l := by
  rw [mul_pow]
  simp only [← zpow_natCast]
  rw [zpow_comm a k, zpow_comm b l]

private theorem even_of_neg_one_zpow {k : ℤ} (hk : (-1 : ZMod 97) ^ k = 1) : Even k := by
  by_contra hn
  rw [neg_one_zpow_eq_ite, if_neg hn] at hk
  exact (by decide : (-1 : ZMod 97) ≠ 1) hk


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
  have power_eq_one {r : ZMod 97} (hr : f.eval₂ (Int.castRingHom (ZMod 97)) r = 0) :
      (r ^ k * (g.eval₂ (Int.castRingHom (ZMod 97)) r) ^ l) ^ 48 = 1 := by
    rw [← evalAt_exponents hr]
    rcases hy with e | e
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = 1 from e, map_one, one_pow]
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = -1 from e, map_neg, map_one]
      decide
  have pk := power_eq_one f77
  have pl := power_eq_one f54
  rw [g77, character_power, show (77 : ZMod 97) ^ 48 = -1 by decide,
    show (54 : ZMod 97) ^ 48 = 1 by decide, one_zpow, mul_one] at pk
  rw [g54, character_power, show (54 : ZMod 97) ^ 48 = 1 by decide,
    show (77 : ZMod 97) ^ 48 = -1 by decide, one_zpow, one_mul] at pl
  exact ⟨even_of_neg_one_zpow pk, even_of_neg_one_zpow pl⟩

private theorem no_neg_square (z : AdjoinRoot f) : z ^ 2 ≠ -1 := by
  intro hz
  have e := congrArg (evalAt 3 f3) hz
  rw [map_pow, map_neg, map_one] at e
  exact (by decide : ∀ r : ZMod 31, r ^ 2 ≠ -1) _ e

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


private theorem signedF_degree : signedF.natDegree = 12 := by unfold signedF; compute_degree!

private theorem signedF_coeff (i : ℕ) : signedF.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 12
  · interval_cases i <;> simp [signedF, coeff_X_pow, coeff_one]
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


/-- There are degree-ten witnesses for the ratio `1/10` in every polynomial degree at least twelve. -/
theorem witness (d : ℕ) (hd : 12 ≤ d) :
    ∃ (a b : ℂ) (p q : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧
      q.natDegree = d ∧ (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 10 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 10 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 10 := by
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
  · change Module.finrank ℚ (adjoin ℚ ({a, g.eval₂ (Int.castRingHom ℂ) a} : Set ℂ)) = 10
    rw [pair_adjoin]
    simpa [f_degree] using degree_of_root f_monic f_irreducible ha

end LittlewoodBoundTen
