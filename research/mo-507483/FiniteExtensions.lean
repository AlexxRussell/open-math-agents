import OMAStatements.S_mo_507483
import Mathlib

/-!
# Two additional cases of the reciprocal-exponent Legendre inequality

The registered statement covers n ≤ 4. This file proves the same bound
for n = 5 and n = 6. The substitution x = t^60 gives real polynomials.
For each subinterval [a/d,b/d], the change t = (a+bz)/(d(1+z)) gives
a polynomial in z with nonnegative coefficients after clearing the
positive denominator. Each coefficient certificate below is checked by
Lean's kernel using exact integer arithmetic.
-/

namespace OMA.Mo507483Finite

noncomputable section

open OMA.S_mo_507483

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) {j : ℝ} {e : ℕ}
    (he : (1 / 60 : ℝ) * e = 1 / j) :
    (x ^ (1 / 60 : ℝ)) ^ e = x ^ (1 / j) := by
  rw [← Real.rpow_mul_natCast hx, he]

private theorem cell_nonneg (P : ℝ → ℝ → ℝ)
    (hhom : ∀ v t : ℝ, P (v * t) v = v ^ 60 * P t 1)
    {a b d t : ℝ} (hd : 0 < d) (ha : a ≤ d * t) (hb : d * t < b)
    (hcert : ∀ z : ℝ, 0 ≤ z → 0 ≤ P (a + b * z) (d * (1 + z))) :
    0 ≤ P t 1 := by
  let z : ℝ := (d * t - a) / (b - d * t)
  have hpos : 0 < b - d * t := sub_pos.mpr hb
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) hpos.le
  have hv : 0 < d * (1 + z) := mul_pos hd (by linarith)
  have hz_eq : (b - d * t) * z = d * t - a := by
    dsimp [z]
    field_simp
  have hrewrite : a + b * z = d * (1 + z) * t := by linarith
  have h := hcert z hz
  rw [hrewrite, hhom] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hv _)

private def coefficientsAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: coefficientsAdd xs ys

private def coefficientsMulAffine (a b : ℤ) (xs : List ℤ) : List ℤ :=
  coefficientsAdd (xs.map (a * ·)) (0 :: xs.map (b * ·))

private def coefficientsMulAffinePow (a b : ℤ) (xs : List ℤ) : ℕ → List ℤ
  | 0 => xs
  | n + 1 => coefficientsMulAffine a b (coefficientsMulAffinePow a b xs n)

private def coefficientsTerm (a b d e : ℤ) (i j : ℕ) (c : ℤ) : List ℤ :=
  coefficientsMulAffinePow a b (coefficientsMulAffinePow d e [c] j) i

private noncomputable def evaluate (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + z * evaluate z cs

@[simp] private theorem evaluate_nil (z : ℝ) : evaluate z [] = 0 := rfl

@[simp] private theorem evaluate_cons (z : ℝ) (c : ℤ) (cs : List ℤ) :
    evaluate z (c :: cs) = (c : ℝ) + z * evaluate z cs := rfl

private theorem evaluate_add (z : ℝ) (xs ys : List ℤ) :
    evaluate z (coefficientsAdd xs ys) = evaluate z xs + evaluate z ys := by
  induction xs generalizing ys with
  | nil => simp [coefficientsAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [coefficientsAdd]
    | cons y ys =>
      simp [coefficientsAdd, ih]
      ring

private theorem evaluate_scale (z : ℝ) (a : ℤ) (xs : List ℤ) :
    evaluate z (xs.map (a * ·)) = (a : ℝ) * evaluate z xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    ring

private theorem evaluate_mulAffine (z : ℝ) (a b : ℤ) (xs : List ℤ) :
    evaluate z (coefficientsMulAffine a b xs) = ((a : ℝ) + (b : ℝ) * z) * evaluate z xs := by
  simp [coefficientsMulAffine, evaluate_add, evaluate_scale]
  ring

private theorem evaluate_mulAffinePow (z : ℝ) (a b : ℤ) (xs : List ℤ) (n : ℕ) :
    evaluate z (coefficientsMulAffinePow a b xs n) =
      ((a : ℝ) + (b : ℝ) * z) ^ n * evaluate z xs := by
  induction n with
  | zero => simp [coefficientsMulAffinePow]
  | succ n ih =>
    simp [coefficientsMulAffinePow, evaluate_mulAffine, ih, pow_succ]
    ring

private theorem evaluate_term (z : ℝ) (a b d e : ℤ) (i j : ℕ) (c : ℤ) :
    evaluate z (coefficientsTerm a b d e i j c) =
      (c : ℝ) * ((a : ℝ) + (b : ℝ) * z) ^ i * ((d : ℝ) + (e : ℝ) * z) ^ j := by
  simp [coefficientsTerm, evaluate_mulAffinePow]
  ring

private theorem evaluate_nonneg {z : ℝ} (hz : 0 ≤ z) (cs : List ℤ)
    (hc : cs.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ evaluate z cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact add_nonneg (by exact_mod_cast hc.1) (mul_nonneg hz (ih hc.2))

private abbrev Term := ℕ × ℕ × ℤ

private noncomputable def polynomialValue : List Term → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (i, j, c) :: terms, x, y => (c : ℝ) * x ^ i * y ^ j + polynomialValue terms x y

private def transformedCoefficients (a b d : ℤ) : List Term → List ℤ
  | [] => []
  | (i, j, c) :: terms =>
      coefficientsAdd (coefficientsTerm a b d d i j c) (transformedCoefficients a b d terms)

private theorem evaluate_transformed (a b d : ℤ) (terms : List Term) (z : ℝ) :
    evaluate z (transformedCoefficients a b d terms) =
      polynomialValue terms ((a : ℝ) + (b : ℝ) * z) ((d : ℝ) * (1 + z)) := by
  rw [mul_add, mul_one]
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    obtain ⟨i, j, c⟩ := term
    simp [transformedCoefficients, polynomialValue, evaluate_add, evaluate_term, ih]

private theorem certificate (a b d : ℤ) (terms : List Term)
    (h : (transformedCoefficients a b d terms).all (fun c => decide (0 ≤ c)) = true)
    (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ polynomialValue terms ((a : ℝ) + (b : ℝ) * z) ((d : ℝ) * (1 + z)) := by
  rw [← evaluate_transformed]
  exact evaluate_nonneg hz _ h


private def upper5Terms : List Term :=
  [(60, 0, 30), (30, 30, -210), (20, 40, 560), (15, 45, -630), (12, 48, 252)]

private def upper5 (x y : ℝ) : ℝ :=
  polynomialValue upper5Terms x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_5_upper_0 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ upper5 (0 + 1 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 0 1 2 upper5Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [upper5, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 0 1 2 upper5Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_5_upper_1 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ upper5 (2 + 3 * z) (4 * (1 + z)) := by
  have h : (transformedCoefficients 2 3 4 upper5Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [upper5, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 2 3 4 upper5Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_5_upper_2 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ upper5 (3 + 4 * z) (4 * (1 + z)) := by
  have h : (transformedCoefficients 3 4 4 upper5Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [upper5, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 3 4 4 upper5Terms h z hz

private theorem upper5_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ upper5 t 1 := by
  have hhom (v t : ℝ) : upper5 (v * t) v = v ^ 60 * upper5 t 1 := by
    simp only [upper5, upper5Terms, polynomialValue]
    ring
  rcases lt_or_eq_of_le h1 with h1 | rfl
  ·
    by_cases h0 : t < (1 / 2 : ℝ)
    · apply cell_nonneg upper5 hhom (by norm_num : (0:ℝ) < 2)
      · show (0 : ℝ) ≤ 2 * t
        linarith
      · show (2 : ℝ) * t < 1
        linarith
      · exact cert_5_upper_0
    ·
      by_cases h1 : t < (3 / 4 : ℝ)
      · apply cell_nonneg upper5 hhom (by norm_num : (0:ℝ) < 4)
        · show (2 : ℝ) ≤ 4 * t
          have := le_of_not_gt h0
          linarith
        · show (4 : ℝ) * t < 3
          linarith
        · exact cert_5_upper_1
      ·
        apply cell_nonneg upper5 hhom (by norm_num : (0:ℝ) < 4)
        · show (3 : ℝ) ≤ 4 * t
          have := le_of_not_gt h1
          linarith
        · show (4 : ℝ) * t < 4
          linarith
        · exact cert_5_upper_2
  · norm_num [upper5, upper5Terms, polynomialValue]

private def lower5Terms : List Term :=
  [(0, 60, 2), (60, 0, -30), (30, 30, 210), (20, 40, -560), (15, 45, 630), (12, 48, -252)]

private def lower5 (x y : ℝ) : ℝ :=
  polynomialValue lower5Terms x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_5_lower_0 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ lower5 (0 + 1 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 0 1 2 lower5Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [lower5, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 0 1 2 lower5Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_5_lower_1 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ lower5 (1 + 2 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 1 2 2 lower5Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [lower5, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 1 2 2 lower5Terms h z hz

private theorem lower5_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ lower5 t 1 := by
  have hhom (v t : ℝ) : lower5 (v * t) v = v ^ 60 * lower5 t 1 := by
    simp only [lower5, lower5Terms, polynomialValue]
    ring
  rcases lt_or_eq_of_le h1 with h1 | rfl
  ·
    by_cases h0 : t < (1 / 2 : ℝ)
    · apply cell_nonneg lower5 hhom (by norm_num : (0:ℝ) < 2)
      · show (0 : ℝ) ≤ 2 * t
        linarith
      · show (2 : ℝ) * t < 1
        linarith
      · exact cert_5_lower_0
    ·
      apply cell_nonneg lower5 hhom (by norm_num : (0:ℝ) < 2)
      · show (1 : ℝ) ≤ 2 * t
        have := le_of_not_gt h0
        linarith
      · show (2 : ℝ) * t < 2
        linarith
      · exact cert_5_lower_1
  · norm_num [lower5, lower5Terms, polynomialValue]

private def upper6Terms : List Term :=
  [(60, 0, -42), (30, 30, 420), (20, 40, -1680), (15, 45, 3150), (12, 48, -2772), (10, 50, 924)]

private def upper6 (x y : ℝ) : ℝ :=
  polynomialValue upper6Terms x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_6_upper_0 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ upper6 (0 + 1 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 0 1 2 upper6Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [upper6, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 0 1 2 upper6Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_6_upper_1 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ upper6 (1 + 2 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 1 2 2 upper6Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [upper6, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 1 2 2 upper6Terms h z hz

private theorem upper6_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ upper6 t 1 := by
  have hhom (v t : ℝ) : upper6 (v * t) v = v ^ 60 * upper6 t 1 := by
    simp only [upper6, upper6Terms, polynomialValue]
    ring
  rcases lt_or_eq_of_le h1 with h1 | rfl
  ·
    by_cases h0 : t < (1 / 2 : ℝ)
    · apply cell_nonneg upper6 hhom (by norm_num : (0:ℝ) < 2)
      · show (0 : ℝ) ≤ 2 * t
        linarith
      · show (2 : ℝ) * t < 1
        linarith
      · exact cert_6_upper_0
    ·
      apply cell_nonneg upper6 hhom (by norm_num : (0:ℝ) < 2)
      · show (1 : ℝ) ≤ 2 * t
        have := le_of_not_gt h0
        linarith
      · show (2 : ℝ) * t < 2
        linarith
      · exact cert_6_upper_1
  · norm_num [upper6, upper6Terms, polynomialValue]

private def lower6Terms : List Term :=
  [(0, 60, 2), (60, 0, 42), (30, 30, -420), (20, 40, 1680), (15, 45, -3150), (12, 48, 2772), (10, 50, -924)]

private def lower6 (x y : ℝ) : ℝ :=
  polynomialValue lower6Terms x y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_6_lower_0 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ lower6 (0 + 1 * z) (2 * (1 + z)) := by
  have h : (transformedCoefficients 0 1 2 lower6Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [lower6, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 0 1 2 lower6Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_6_lower_1 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ lower6 (2 + 3 * z) (4 * (1 + z)) := by
  have h : (transformedCoefficients 2 3 4 lower6Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [lower6, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 2 3 4 lower6Terms h z hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem cert_6_lower_2 (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ lower6 (3 + 4 * z) (4 * (1 + z)) := by
  have h : (transformedCoefficients 3 4 4 lower6Terms).all
      (fun c => decide (0 ≤ c)) = true := by decide +kernel
  simpa only [lower6, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using
    certificate 3 4 4 lower6Terms h z hz

private theorem lower6_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ lower6 t 1 := by
  have hhom (v t : ℝ) : lower6 (v * t) v = v ^ 60 * lower6 t 1 := by
    simp only [lower6, lower6Terms, polynomialValue]
    ring
  rcases lt_or_eq_of_le h1 with h1 | rfl
  ·
    by_cases h0 : t < (1 / 2 : ℝ)
    · apply cell_nonneg lower6 hhom (by norm_num : (0:ℝ) < 2)
      · show (0 : ℝ) ≤ 2 * t
        linarith
      · show (2 : ℝ) * t < 1
        linarith
      · exact cert_6_lower_0
    ·
      by_cases h1 : t < (3 / 4 : ℝ)
      · apply cell_nonneg lower6 hhom (by norm_num : (0:ℝ) < 4)
        · show (2 : ℝ) ≤ 4 * t
          have := le_of_not_gt h0
          linarith
        · show (4 : ℝ) * t < 3
          linarith
        · exact cert_6_lower_1
      ·
        apply cell_nonneg lower6 hhom (by norm_num : (0:ℝ) < 4)
        · show (3 : ℝ) ≤ 4 * t
          have := le_of_not_gt h1
          linarith
        · show (4 : ℝ) * t < 4
          linarith
        · exact cert_6_lower_2
  · norm_num [lower6, lower6Terms, polynomialValue]

theorem bound_5 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |f 5 x| ≤ 1 := by
  let t : ℝ := x ^ (1 / 60 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht1 : t ≤ 1 := Real.rpow_le_one hx hx1 (by norm_num)
  have h1 : x ^ (1 / (1 : ℝ)) = t ^ (60 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h2 : x ^ (1 / (2 : ℝ)) = t ^ (30 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h3 : x ^ (1 / (3 : ℝ)) = t ^ (20 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h4 : x ^ (1 / (4 : ℝ)) = t ^ (15 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h5 : x ^ (1 / (5 : ℝ)) = t ^ (12 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have hIcc : Finset.Icc 1 (5 : ℕ) = {1, 2, 3, 4, 5} := by decide
  have hf : f 5 x = 1 - 30 * t ^ 60 + 210 * t ^ 30 - 560 * t ^ 20 + 630 * t ^ 15 - 252 * t ^ 12 := by
    rw [f, hIcc]
    norm_num [Finset.sum_insert, k, Nat.choose, h2, h3, h4, h5]
    norm_num at h1
    rw [h1]
    ring
  have hu := upper5_nonneg ht ht1
  have hl := lower5_nonneg ht ht1
  norm_num [upper5, upper5Terms, polynomialValue] at hu
  norm_num [lower5, lower5Terms, polynomialValue] at hl
  rw [abs_le, hf]
  constructor <;> linarith

theorem bound_6 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |f 6 x| ≤ 1 := by
  let t : ℝ := x ^ (1 / 60 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht1 : t ≤ 1 := Real.rpow_le_one hx hx1 (by norm_num)
  have h1 : x ^ (1 / (1 : ℝ)) = t ^ (60 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h2 : x ^ (1 / (2 : ℝ)) = t ^ (30 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h3 : x ^ (1 / (3 : ℝ)) = t ^ (20 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h4 : x ^ (1 / (4 : ℝ)) = t ^ (15 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h5 : x ^ (1 / (5 : ℝ)) = t ^ (12 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have h6 : x ^ (1 / (6 : ℝ)) = t ^ (10 : ℕ) := by
    symm
    exact root_pow hx (by norm_num)
  have hIcc : Finset.Icc 1 (6 : ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  have hf : f 6 x = 1 + 42 * t ^ 60 - 420 * t ^ 30 + 1680 * t ^ 20 - 3150 * t ^ 15 + 2772 * t ^ 12 - 924 * t ^ 10 := by
    rw [f, hIcc]
    norm_num [Finset.sum_insert, k, Nat.choose, h2, h3, h4, h5, h6]
    norm_num at h1
    rw [h1]
    ring
  have hu := upper6_nonneg ht ht1
  have hl := lower6_nonneg ht ht1
  norm_num [upper6, upper6Terms, polynomialValue] at hu
  norm_num [lower6, lower6Terms, polynomialValue] at hl
  rw [abs_le, hf]
  constructor <;> linarith

end

end OMA.Mo507483Finite
