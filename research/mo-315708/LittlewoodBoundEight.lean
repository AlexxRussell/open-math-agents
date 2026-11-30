import Mathlib

/-!
# Degree-eight witnesses for MathOverflow 315708

The nontrivial involution of the root field sends one real root of the signed
octic to another real root. Their absolute values certify independence.

Source question: https://mathoverflow.net/questions/315708/independence-of-number-fields-generated-by-roots-of-littlewood-polynomials
-/

namespace LittlewoodBoundEight

open Polynomial IntermediateField UniqueFactorizationMonoid

noncomputable def f : ℤ[X] := X ^ 8 - X ^ 7 - X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 - 1

noncomputable def u : ℤ[X] := -X ^ 6 + C 2 * X ^ 4 - X ^ 3 - X ^ 2 - X - 1

private theorem f_degree : f.natDegree = 8 := by unfold f; compute_degree!

private theorem f_monic : f.Monic := by
  rw [Monic, leadingCoeff, f_degree]
  simp [f, coeff_X_pow, coeff_one]

private noncomputable def p3a : ℤ[X] := X ^ 4 + X ^ 2 + X + 1
private noncomputable def p3b : ℤ[X] := X ^ 4 - X ^ 3 + X ^ 2 + X - 1
private noncomputable def p5a : ℤ[X] := X ^ 2 - C 2 * X - C 2
private noncomputable def p5b : ℤ[X] := X ^ 3 + C 2 * X ^ 2 - X - 1
private noncomputable def p5c : ℤ[X] := X ^ 3 - X ^ 2 + X + C 2

private theorem p3a_degree : p3a.natDegree = 4 := by unfold p3a; compute_degree!
private theorem p3b_degree : p3b.natDegree = 4 := by unfold p3b; compute_degree!
private theorem p5a_degree : p5a.natDegree = 2 := by unfold p5a; compute_degree!
private theorem p5b_degree : p5b.natDegree = 3 := by unfold p5b; compute_degree!
private theorem p5c_degree : p5c.natDegree = 3 := by unfold p5c; compute_degree!

private theorem p3a_monic : p3a.Monic := by
  rw [Monic, leadingCoeff, p3a_degree]
  simp [p3a, coeff_X_pow, coeff_X, coeff_one]

private theorem p3b_monic : p3b.Monic := by
  rw [Monic, leadingCoeff, p3b_degree]
  simp [p3b, coeff_X_pow, coeff_X, coeff_one]

private theorem p5a_monic : p5a.Monic := by
  rw [Monic, leadingCoeff, p5a_degree]
  simp [p5a, coeff_X_pow, coeff_X]

private theorem p5b_monic : p5b.Monic := by
  rw [Monic, leadingCoeff, p5b_degree]
  simp [p5b, coeff_X_pow, coeff_X, coeff_one]

private theorem p5c_monic : p5c.Monic := by
  rw [Monic, leadingCoeff, p5c_degree]
  simp [p5c, coeff_X_pow, coeff_X]

private abbrev reduce (p : ℕ) := Int.castRingHom (ZMod p)

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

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

private theorem p3a_irred : Irreducible (p3a.map (reduce 3)) := by
  apply irred_of_bezout (r := 2) p3a_monic (by rw [p3a_degree]; decide)
    (by rw [p3a_degree]) (by decide) (A := -X ^ 2 + X + 1)
    (B := X ^ 7 - X ^ 6 + X ^ 5 - X ^ 3 + 1) (E := X ^ 9)
  norm_num [p3a]
  ring

private theorem p3b_irred : Irreducible (p3b.map (reduce 3)) := by
  apply irred_of_bezout (r := 2) p3b_monic (by rw [p3b_degree]; decide)
    (by rw [p3b_degree]) (by decide) (A := -X ^ 2 - 1)
    (B := X ^ 7 + X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 - 1) (E := X ^ 7 - X ^ 6)
  norm_num [p3b]
  ring

private theorem p5a_irred : Irreducible (p5a.map (reduce 5)) := by
  apply irred_of_bezout (r := 1) p5a_monic (by rw [p5a_degree]; decide)
    (by rw [p5a_degree]) (by decide) (A := 1 - X)
    (B := X ^ 4 + X ^ 3 - X ^ 2 + 2) (E := -X ^ 4 + X ^ 2 - X - 1)
  norm_num [p5a]
  ring

private theorem p5b_irred : Irreducible (p5b.map (reduce 5)) := by
  apply irred_of_bezout (r := 1) p5b_monic (by rw [p5b_degree]; decide)
    (by rw [p5b_degree]) (by decide) (A := -X ^ 2 - 1)
    (B := X ^ 4 - 2 * X ^ 3 + X ^ 2 + 2 * X - 1) (E := -X ^ 5 + X ^ 4 + X ^ 3 - X ^ 2)
  norm_num [p5b]
  ring

private theorem p5c_irred : Irreducible (p5c.map (reduce 5)) := by
  apply irred_of_bezout (r := 1) p5c_monic (by rw [p5c_degree]; decide)
    (by rw [p5c_degree]) (by decide) (A := 2 - 2 * X ^ 2)
    (B := 2 * X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + 2 * X - 2) (E := 2 * X ^ 4 - 1)
  norm_num [p5c]
  ring

private theorem f_mod3 : f.map (reduce 3) = p3a.map (reduce 3) * p3b.map (reduce 3) := by
  have h : f = p3a * p3b - C 3 * X ^ 6 := by
    unfold f p3a p3b
    simp only [C_ofNat]
    ring
  have hz : reduce 3 3 = 0 := by decide
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, hz, C_0, zero_mul, sub_zero] using congrArg (Polynomial.map (reduce 3)) h

private theorem f_mod5 : f.map (reduce 5) = p5a.map (reduce 5) * p5b.map (reduce 5) * p5c.map (reduce 5) := by
  have h : f = p5a * p5b * p5c + C 5 * (X ^ 6 - X ^ 5 + 4 * X ^ 3 + X ^ 2 - 2 * X - 1) := by
    unfold f p5a p5b p5c
    simp only [C_ofNat]
    ring
  have hz : reduce 5 5 = 0 := by decide
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hz, C_0, zero_mul, add_zero]
    using congrArg (Polynomial.map (reduce 5)) h

private theorem factors_deg3 :
    ((normalizedFactors (f.map (reduce 3))).map natDegree) = (4 ::ₘ 4 ::ₘ 0 : Multiset ℕ) := by
  rw [f_mod3, normalizedFactors_mul p3a_irred.ne_zero p3b_irred.ne_zero,
    normalizedFactors_irreducible p3a_irred, normalizedFactors_irreducible p3b_irred,
    (p3a_monic.map _).normalize_eq_self, (p3b_monic.map _).normalize_eq_self]
  simp [p3a_monic.natDegree_map, p3b_monic.natDegree_map, p3a_degree, p3b_degree]

private theorem factors_deg5 :
    ((normalizedFactors (f.map (reduce 5))).map natDegree) = (2 ::ₘ 3 ::ₘ 3 ::ₘ 0 : Multiset ℕ) := by
  rw [f_mod5, normalizedFactors_mul (mul_ne_zero p5a_irred.ne_zero p5b_irred.ne_zero) p5c_irred.ne_zero,
    normalizedFactors_mul p5a_irred.ne_zero p5b_irred.ne_zero,
    normalizedFactors_irreducible p5a_irred, normalizedFactors_irreducible p5b_irred,
    normalizedFactors_irreducible p5c_irred, (p5a_monic.map _).normalize_eq_self,
    (p5b_monic.map _).normalize_eq_self, (p5c_monic.map _).normalize_eq_self]
  simp [p5a_monic.natDegree_map, p5b_monic.natDegree_map, p5c_monic.natDegree_map,
    p5a_degree, p5b_degree, p5c_degree, Multiset.singleton_add]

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
  have hm3 := degree_of_divisor_mod (p := 3) hq hdiv
  rw [factors_deg3] at hm3
  have hposs : (((4 ::ₘ 4 ::ₘ 0 : Multiset ℕ).powerset).map Multiset.sum) =
      (0 ::ₘ 4 ::ₘ 4 ::ₘ 8 ::ₘ 0 : Multiset ℕ) := by decide
  have hq4 : q.natDegree = 4 := by
    rw [hposs] at hm3
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm3
    omega
  have hm5 := degree_of_divisor_mod (p := 5) hq hdiv
  rw [factors_deg5, hq4] at hm5
  exact (by decide : 4 ∉ ((2 ::ₘ 3 ::ₘ 3 ::ₘ (0 : Multiset ℕ)).powerset.map Multiset.sum)) hm5

private noncomputable def transformQuotient : ℤ[X] :=
  X ^ 40 + X ^ 39 - 14 * X ^ 38 - 6 * X ^ 37 + 99 * X ^ 36 + 2 * X ^ 35 - 417 * X ^ 34 + 115 * X ^
    33 + 1117 * X ^ 32 - 501 * X ^ 31 - 1868 * X ^ 30 + 857 * X ^ 29 + 1777 * X ^ 28 + 52 * X ^ 27
    - 519 * X ^ 26 - 2682 * X ^ 25 - 783 * X ^ 24 + 4479 * X ^ 23 + 1745 * X ^ 22 - 2213 * X ^ 21
    - 2843 * X ^ 20 - 1814 * X ^ 19 + 3053 * X ^ 18 + 3432 * X ^ 17 + 37 * X ^ 16 - 1627 * X ^ 15
    - 2394 * X ^ 14 - 22 * X ^ 13 + 1585 * X ^ 12 + 1608 * X ^ 11 + 1390 * X ^ 10 - 414 * X ^ 9 -
    600 * X ^ 8 - 180 * X ^ 7 + 101 * X ^ 6 + 1067 * X ^ 5 + 799 * X ^ 4 + 523 * X ^ 3 + 345 * X ^
    2 + 10 * X + 233

private noncomputable def involutionQuotient : ℤ[X] :=
  -X ^ 28 - X ^ 27 + 10 * X ^ 26 + 4 * X ^ 25 - 51 * X ^ 24 - 2 * X ^ 23 + 144 * X ^ 22 - 26 * X ^
    21 - 240 * X ^ 20 + 36 * X ^ 19 + 212 * X ^ 18 + 80 * X ^ 17 - 79 * X ^ 16 - 295 * X ^ 15 - 68
    * X ^ 14 + 280 * X ^ 13 + 196 * X ^ 12 - 79 * X ^ 11 - 308 * X ^ 10 - 68 * X ^ 9 + 104 * X ^ 8
    + 59 * X ^ 7 + 102 * X ^ 6 - 70 * X ^ 5 - 56 * X ^ 4 - 41 * X ^ 3 - 58 * X ^ 2 + 78 * X + 33

set_option maxHeartbeats 1500000 in
private theorem transform_identity :
    u ^ 8 - 2 * u ^ 7 - 4 * u ^ 6 + 8 * u ^ 5 + 32 * u ^ 3 + 64 * u ^ 2 - 256 =
      f * transformQuotient := by
  unfold f u transformQuotient
  simp only [C_ofNat]
  ring

set_option maxHeartbeats 1500000 in
private theorem involution_identity :
    -u ^ 6 + 8 * u ^ 4 - 8 * u ^ 3 - 16 * u ^ 2 - 32 * u - 64 - 128 * X =
      f * involutionQuotient := by
  unfold f u involutionQuotient
  simp only [C_ofNat]
  ring

private noncomputable def g : ℚ[X] := C (1 / 2) * u.map (Int.castRingHom ℚ)

private theorem eval₂_ratPoly {R : Type*} [Field R] [Algebra ℚ R] (a : R) (p : ℤ[X]) :
    aeval a (p.map (Int.castRingHom ℚ)) = p.eval₂ (Int.castRingHom R) a := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem f_eval (a : ℝ) : f.eval₂ (Int.castRingHom ℝ) a =
    a ^ 8 - a ^ 7 - a ^ 6 + a ^ 5 + a ^ 3 + a ^ 2 - 1 := by simp [f]

private theorem u_eval (a : ℝ) : u.eval₂ (Int.castRingHom ℝ) a =
    -a ^ 6 + 2 * a ^ 4 - a ^ 3 - a ^ 2 - a - 1 := by norm_num [u]

private theorem g_eval (a : ℝ) : aeval a g = (u.eval₂ (Int.castRingHom ℝ) a) / 2 := by
  norm_num [g, eval₂_ratPoly]
  ring

private theorem f_real_root : ∃ a : ℝ, (74 / 100 : ℝ) ≤ a ∧ a ≤ 3 / 4 ∧
    f.eval₂ (Int.castRingHom ℝ) a = 0 := by
  have h : (0 : ℝ) ∈ Set.Icc (f.eval₂ (Int.castRingHom ℝ) (74 / 100))
      (f.eval₂ (Int.castRingHom ℝ) (3 / 4)) := by
    constructor <;> norm_num [f]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (74 / 100 : ℝ) ≤ 3 / 4 by norm_num)
    (f.continuous_eval₂ (Int.castRingHom ℝ)).continuousOn h
  exact ⟨a, ha.1, ha.2, he⟩

private theorem g_bounds {a : ℝ} (hl : (74 / 100 : ℝ) ≤ a) (hh : a ≤ 3 / 4) :
    -(6 / 5 : ℝ) < aeval a g ∧ aeval a g < -(21 / 20 : ℝ) := by
  have h₁ (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 74 / 100) hl n
  have h₂ (n : ℕ) := pow_le_pow_left₀ (show 0 ≤ a by linarith) hh n
  rw [g_eval, u_eval]
  constructor <;> nlinarith [h₁ 2, h₁ 3, h₁ 4, h₁ 6, h₂ 2, h₂ 3, h₂ 4, h₂ 6]

private theorem g_root {a : ℝ} (hroot : f.eval₂ (Int.castRingHom ℝ) a = 0) :
    f.eval₂ (Int.castRingHom ℝ) (aeval a g) = 0 := by
  let e := eval₂RingHom (Int.castRingHom ℝ) a
  let v := u.eval₂ (Int.castRingHom ℝ) a
  have h := congrArg e transform_identity
  have hv : v ^ 8 - 2 * v ^ 7 - 4 * v ^ 6 + 8 * v ^ 5 + 32 * v ^ 3 + 64 * v ^ 2 - 256 = 0 := by
    simpa [e, v, hroot, eval₂_pow] using h
  calc
    f.eval₂ (Int.castRingHom ℝ) (aeval a g) =
        (v ^ 8 - 2 * v ^ 7 - 4 * v ^ 6 + 8 * v ^ 5 + 32 * v ^ 3 + 64 * v ^ 2 - 256) / 256 := by
      rw [f_eval, g_eval]
      change (v / 2) ^ 8 - (v / 2) ^ 7 - (v / 2) ^ 6 + (v / 2) ^ 5 +
        (v / 2) ^ 3 + (v / 2) ^ 2 - 1 = _
      ring
    _ = 0 := by rw [hv, zero_div]

private theorem g_involution {a : ℝ} (hroot : f.eval₂ (Int.castRingHom ℝ) a = 0) :
    aeval (aeval a g) g = a := by
  let e := eval₂RingHom (Int.castRingHom ℝ) a
  let v := u.eval₂ (Int.castRingHom ℝ) a
  have h := congrArg e involution_identity
  have hv : -v ^ 6 + 8 * v ^ 4 - 8 * v ^ 3 - 16 * v ^ 2 - 32 * v - 64 - 128 * a = 0 := by
    simpa [e, v, hroot, eval₂_pow] using h
  rw [g_eval, g_eval, u_eval]
  change (-(v / 2) ^ 6 + 2 * (v / 2) ^ 4 - (v / 2) ^ 3 - (v / 2) ^ 2 - v / 2 - 1) / 2 = a
  have heq : (-(v / 2) ^ 6 + 2 * (v / 2) ^ 4 - (v / 2) ^ 3 - (v / 2) ^ 2 - v / 2 - 1) / 2 - a =
      (-v ^ 6 + 8 * v ^ 4 - 8 * v ^ 3 - 16 * v ^ 2 - 32 * v - 64 - 128 * a) / 128 := by ring
  rw [hv, zero_div] at heq
  exact sub_eq_zero.mp heq

private theorem integral_and_minpoly {R : Type*} [Field R] [Algebra ℚ R] {a : R}
    (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    IsIntegral ℚ a ∧ minpoly ℚ a = f.map (Int.castRingHom ℚ) := by
  rw [← eval₂_ratPoly] at ha
  exact ⟨⟨_, f_monic.map _, ha⟩, (minpoly.eq_of_irreducible_of_monic f_irreducible ha (f_monic.map _)).symm⟩

private theorem swap_relation {a b : ℝ} (ha : f.eval₂ (Int.castRingHom ℝ) a = 0)
    (hb : f.eval₂ (Int.castRingHom ℝ) b = 0) (hbg : b = aeval a g) (hag : a = aeval b g)
    {k l : ℤ} (hrel : a ^ k = b ^ l) : b ^ k = a ^ l := by
  let K := adjoin ℚ ({a} : Set ℝ)
  let A : K := AdjoinSimple.gen ℚ a
  let B : K := aeval A g
  have hA : K.val A = a := rfl
  have hB : K.val B = b := calc
    K.val B = aeval (K.val A) g := (aeval_algHom_apply K.val A g).symm
    _ = b := by rw [hA, ← hbg]
  have hK : A ^ k = B ^ l := by
    apply K.val.injective
    rw [map_zpow₀, map_zpow₀]
    change K.val A ^ k = K.val B ^ l
    rwa [hA, hB]
  have hbroot : b ∈ (minpoly ℚ a).aroots ℝ := by
    rw [(integral_and_minpoly ha).2, mem_aroots, eval₂_ratPoly]
    exact ⟨f_irreducible.ne_zero, hb⟩
  let root : {x // x ∈ (minpoly ℚ a).aroots ℝ} := ⟨b, hbroot⟩
  let e : K →ₐ[ℚ] ℝ := (algHomAdjoinIntegralEquiv ℚ (integral_and_minpoly ha).1).symm root
  have heA : e A = b := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ (integral_and_minpoly ha).1 root
  have heB : e B = a := by
    rw [show B = aeval A g by rfl, ← aeval_algHom_apply e, heA, ← hag]
  have h := congrArg e hK
  simpa only [map_zpow₀, heA, heB] using h

private theorem independent {a b : ℝ} (ha : f.eval₂ (Int.castRingHom ℝ) a = 0) (hbg : b = aeval a g)
    (hal : (74 / 100 : ℝ) ≤ a) (hah : a ≤ 3 / 4) {k l : ℤ} (hrel : a ^ k = b ^ l) :
    k = 0 ∧ l = 0 := by
  have hb : f.eval₂ (Int.castRingHom ℝ) b = 0 := by rw [hbg]; exact g_root ha
  have hag : a = aeval b g := by rw [hbg, g_involution ha]
  have hsw := swap_relation ha hb hbg hag hrel
  have ha0 : 0 < a := by linarith
  have hbl : -(6 / 5 : ℝ) < b := hbg.symm ▸ (g_bounds hal hah).1
  have hbh : b < -(21 / 20 : ℝ) := hbg.symm ▸ (g_bounds hal hah).2
  have hb0 : b < 0 := by linarith
  have hprod : (a * b) ^ k = (a * b) ^ l := by rw [mul_zpow, mul_zpow, hrel, hsw, mul_comm]
  have hpa : 0 < |a * b| := abs_pos.mpr (mul_ne_zero ha0.ne' hb0.ne)
  have hpb : |a * b| < 1 := by
    rw [abs_mul, abs_of_pos ha0, abs_of_neg hb0]
    have h := mul_le_mul hah (show -b ≤ (6 / 5 : ℝ) by linarith) (by linarith) (by norm_num)
    linarith
  have h := congrArg (fun x : ℝ => |x|) hprod
  simp only [abs_zpow] at h
  have hkl := (zpow_right_injective₀ hpa hpb.ne) h
  subst l
  have hquot : (a / b) ^ k = 1 := by rw [div_zpow, hrel, div_self (zpow_ne_zero k hb0.ne)]
  have hqb : |a / b| < 1 := by
    rw [abs_div, abs_of_pos ha0, abs_of_neg hb0, div_lt_iff₀ (neg_pos.mpr hb0), one_mul]
    linarith
  have hq := congrArg (fun x : ℝ => |x|) hquot
  simp only [abs_zpow, abs_one] at hq
  have hk := (zpow_eq_one_iff_right₀ (abs_nonneg _) hqb.ne).mp hq
  exact ⟨hk, hk⟩

private theorem eval₂_ofReal (p : ℤ[X]) (a : ℝ) :
    p.eval₂ (Int.castRingHom ℂ) (a : ℂ) = ↑(p.eval₂ (Int.castRingHom ℝ) a) := by
  change _ = Complex.ofRealHom _
  rw [hom_eval₂]
  congr 1

private theorem degree_of_root {x : ℂ} (hx : f.eval₂ (Int.castRingHom ℂ) x = 0) :
    Module.finrank ℚ (adjoin ℚ ({x} : Set ℂ)) = 8 := by
  obtain ⟨hi, hm⟩ := integral_and_minpoly hx
  rw [adjoin.finrank hi, hm, f_monic.natDegree_map, f_degree]

private theorem pair_adjoin (a b : ℂ) (hbg : b = aeval a g) :
    adjoin ℚ ({a, b} : Set ℂ) = adjoin ℚ ({a} : Set ℂ) := by
  have ha := mem_adjoin_simple_self ℚ a
  have hb : b ∈ adjoin ℚ ({a} : Set ℂ) := by
    rw [mem_adjoin_simple_iff]
    exact ⟨g, 1, by simpa using hbg⟩
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · rwa [Set.mem_singleton_iff.mp hx]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact mem_adjoin_of_mem ℚ (Set.mem_insert _ _)

private theorem f_coeff (i : ℕ) : f.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 8
  · interval_cases i <;> simp [f, coeff_X_pow, coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [f_degree]; omega)]
    simp

/-- The same signed polynomial can witness the degree ratio `1/8` for each `d ≥ 8`. -/
theorem witness (d : ℕ) (hd : 8 ≤ d) :
    ∃ (a b : ℂ) (p : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧ p.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 8 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 8 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 8 := by
  obtain ⟨a, hal, hah, ha⟩ := f_real_root
  let b := aeval a g
  have hb := g_root ha
  have hac : f.eval₂ (Int.castRingHom ℂ) (a : ℂ) = 0 := by rw [eval₂_ofReal, ha, Complex.ofReal_zero]
  have hbc : f.eval₂ (Int.castRingHom ℂ) (b : ℂ) = 0 := by rw [eval₂_ofReal, hb, Complex.ofReal_zero]
  have haz : a ≠ 0 := by linarith
  have hbz : b ≠ 0 := by have h := (g_bounds hal hah).2; change b < _ at h; linarith
  have hgc : (b : ℂ) = aeval (a : ℂ) g :=
    (aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) a g).symm
  let p : ℤ[X] := X ^ (d - 8) * f
  refine ⟨a, b, p, by exact_mod_cast haz, by exact_mod_cast hbz, ?_, ?_, ?_, ?_, ?_,
    degree_of_root hac, degree_of_root hbc, ?_⟩
  · intro k l hrel
    have hr : a ^ k = b ^ l := by exact_mod_cast hrel
    exact independent ha rfl hal hah hr
  · unfold p
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) f_monic.ne_zero, natDegree_X_pow, f_degree]
    omega
  · intro i
    unfold p
    rw [coeff_X_pow_mul']
    split_ifs
    · exact f_coeff _
    · simp
  · unfold p
    rw [eval₂_mul, hac, mul_zero]
  · unfold p
    rw [eval₂_mul, hbc, mul_zero]
  · rw [pair_adjoin _ _ hgc]
    exact degree_of_root hac

end LittlewoodBoundEight
