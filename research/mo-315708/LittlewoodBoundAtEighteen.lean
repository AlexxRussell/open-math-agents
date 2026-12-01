import Mathlib

/-!
# Degree-fourteen witnesses for MathOverflow 315708 at degree eighteen

A signed polynomial of degree eighteen has two multiplicatively independent
roots generating the same degree-fourteen field. Irreducibility is certified by
repeated modular powering modulo eleven, and independence by reduction at
thirty-seven and forty-three.

Source: https://mathoverflow.net/questions/315708
-/

namespace LittlewoodBoundAtEighteen
open Polynomial IntermediateField UniqueFactorizationMonoid

noncomputable def f : ℤ[X] :=
  X ^ 14 + X ^ 13 + X ^ 12 + C 3 * X ^ 11 + C 5 * X ^ 10 + C 4 * X ^ 9 + C 4 * X ^ 8 + C 6 * X ^ 7 + C 6 * X ^ 6 + C 4 * X ^ 5 + C 3 * X ^ 4 + C 3 * X ^ 3 + C 3 * X ^ 2 + C 2 * X + 1

private theorem f_degree : f.natDegree = 14 := by unfold f; compute_degree!
private theorem f_monic : f.Monic := by
  rw [Monic, leadingCoeff, f_degree]
  simp [f, coeff_X_pow, coeff_X, coeff_one]

private abbrev red := Int.castRingHom (ZMod 11)
private noncomputable abbrev Fp := f.map red
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem multiply_step {n m k : ℕ} {r s t q e : ℤ[X]}
    (hn : Fp ∣ (X ^ n - r.map red)) (hm : Fp ∣ (X ^ m - s.map red))
    (hk : n + m = k)
    (hc : r * s - t = f * q + C 11 * e) :
    Fp ∣ (X ^ k - t.map red) := by
  have hz : red 11 = 0 := by decide
  have ht : r.map red * s.map red - t.map red = Fp * q.map red := by
    simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, hz, C_0, zero_mul, add_zero] using congrArg (Polynomial.map red) hc
  rw [← hk, pow_add, show (X ^ n : (ZMod 11)[X]) * X ^ m - t.map red =
    (X ^ n - r.map red) * X ^ m + r.map red * (X ^ m - s.map red) +
      (r.map red * s.map red - t.map red) by ring, ht]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hn _) (dvd_mul_of_dvd_right hm _))
    (dvd_mul_right _ _)

private theorem exclude_factor {j : (ZMod 11)[X]} {n : ℕ} {r a b e : ℤ[X]}
    (hj : Irreducible j) (hdiv : j ∣ Fp) (hpow : Fp ∣ X ^ n - r.map red)
    (hc : a * (r-X) + b*f - 1 = C 11 * e) : ¬ j ∣ X ^ n - X := by
  intro h
  have hdiff : j ∣ r.map red - X := by
    rw [show r.map red - X = (X ^ n - X) - (X ^ n - r.map red) by ring]
    exact dvd_sub h (hdiv.trans hpow)
  have hz : red 11 = 0 := by decide
  have hb : a.map red * (r.map red - X) + b.map red * Fp = 1 := by
    apply sub_eq_zero.mp
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_one, Polynomial.map_C, hz, C_0, zero_mul] using congrArg (Polynomial.map red) hc
  apply hj.not_isUnit ∘ isUnit_iff_dvd_one.mpr
  rw [← hb]
  exact dvd_add (dvd_mul_of_dvd_right hdiff _) (dvd_mul_of_dvd_right hdiv _)

section ModularArithmetic

set_option maxRecDepth 4096

private noncomputable def r1 : ℤ[X] :=
  X ^ 11

private theorem step1 : Fp ∣ X ^ 11 - r1.map red := by
  simp [r1]

private noncomputable def r2_2 : ℤ[X] :=
  X ^ 13 - 3 * X ^ 12 - 4 * X ^ 11 - 2 * X ^ 9 - X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 - 3 * X ^ 4 + 3 * X ^ 3 - X - 5

private theorem step2_2 : Fp ∣ X ^ 22 - r2_2.map red := by
  apply multiply_step (q := X ^ 8 - X ^ 7 - 2 * X ^ 5 + 3 * X ^ 3 + 3 * X ^ 2 + 2 * X + 5) (e := -X ^ 14 - 2 * X ^ 13 - 2 * X ^ 12 - 3 * X ^ 11 - 5 * X ^ 10 - 5 * X ^ 9 - 5 * X ^ 8 - 5 * X ^ 7 - 5 * X ^ 6 - 4 * X ^ 5 - 3 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X) step1 step1 (by norm_num)
  simp only [f, r1, r2_2, C_ofNat]
  ring

private noncomputable def r2_4 : ℤ[X] :=
  3 * X ^ 13 + 3 * X ^ 12 + 5 * X ^ 11 - 2 * X ^ 10 + 2 * X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - 4 * X ^ 5 - X ^ 4 + X ^ 3 + 4 * X ^ 2 - X - 2

private theorem step2_4 : Fp ∣ X ^ 44 - r2_4.map red := by
  apply multiply_step (q := X ^ 12 + 4 * X ^ 11 - 4 * X ^ 10 - X ^ 9 + X ^ 7 + 5 * X ^ 6 + 5 * X ^ 5 - 3 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 5) (e := -X ^ 25 + 2 * X ^ 23 + X ^ 20 - 2 * X ^ 18 - 6 * X ^ 17 - 2 * X ^ 16 - 4 * X ^ 15 - 7 * X ^ 14 - 6 * X ^ 13 - 4 * X ^ 12 - X ^ 11 - 7 * X ^ 10 - 4 * X ^ 9 - 4 * X ^ 8 - 7 * X ^ 7 - 7 * X ^ 6 - 4 * X ^ 5 - 5 * X ^ 3 - 2 * X ^ 2 + 2) step2_2 step2_2 (by norm_num)
  simp only [f, r2_2, r2_4, C_ofNat]
  ring

private noncomputable def r2_8 : ℤ[X] :=
  4 * X ^ 13 + X ^ 10 - 3 * X ^ 9 - 2 * X ^ 7 + 3 * X ^ 6 - 2 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 5 * X + 5

private theorem step2_8 : Fp ∣ X ^ 88 - r2_8.map red := by
  apply multiply_step (q := -2 * X ^ 12 - 2 * X ^ 11 - X ^ 10 + 5 * X ^ 9 + 4 * X ^ 8 + 3 * X ^ 7 - 2 * X ^ 6 - 5 * X ^ 4 - 3 * X ^ 3 + 5 * X ^ 2 + X - 1) (e := X ^ 26 + 2 * X ^ 25 + 4 * X ^ 24 + 2 * X ^ 23 + 3 * X ^ 22 - X ^ 21 - X ^ 20 - 6 * X ^ 19 - 6 * X ^ 18 - 3 * X ^ 17 - 7 * X ^ 16 + 2 * X ^ 15 + 2 * X ^ 14 + 2 * X ^ 13 - X ^ 12 - 3 * X ^ 9 - X ^ 7 + X ^ 6 + 3 * X ^ 5 + X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2) step2_4 step2_4 (by norm_num)
  simp only [f, r2_4, r2_8, C_ofNat]
  ring

private noncomputable def r2_10 : ℤ[X] :=
  3 * X ^ 13 - 2 * X ^ 12 + 2 * X ^ 11 - 4 * X ^ 10 + 3 * X ^ 9 + 3 * X ^ 8 - 5 * X ^ 7 - 2 * X ^ 6 + X ^ 5 - 2 * X ^ 4 + X ^ 3 + 4 * X

private theorem step2_10 : Fp ∣ X ^ 110 - r2_10.map red := by
  apply multiply_step (q := 4 * X ^ 12 - 5 * X ^ 11 - 4 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 8 - 3 * X ^ 7 - 3 * X ^ 6 - 2 * X ^ 5 - X ^ 4 - X ^ 3 + X ^ 2 + 5 * X - 3) (e := -X ^ 25 - X ^ 24 - X ^ 22 + 3 * X ^ 21 + 4 * X ^ 20 + 5 * X ^ 19 + 6 * X ^ 18 + 6 * X ^ 17 + 10 * X ^ 16 + 4 * X ^ 15 + 5 * X ^ 14 + 3 * X ^ 13 + 2 * X ^ 12 + 2 * X ^ 11 + 2 * X ^ 10 + 5 * X ^ 9 + 3 * X ^ 7 + 2 * X ^ 6 + X ^ 5 - 2 * X ^ 4 - X ^ 3 - 2 * X ^ 2 - 3 * X - 2) step2_8 step2_2 (by norm_num)
  simp only [f, r2_8, r2_2, r2_10, C_ofNat]
  ring

private noncomputable def r2 : ℤ[X] :=
  -5 * X ^ 13 - X ^ 12 - 2 * X ^ 11 - 3 * X ^ 10 - 3 * X ^ 9 + 2 * X ^ 8 - 3 * X ^ 7 + 5 * X ^ 6 - 4 * X ^ 5 - 2 * X ^ 4 - 5 * X ^ 3 + X ^ 2 - 5 * X - 2

private theorem step2 : Fp ∣ X ^ 121 - r2.map red := by
  apply multiply_step (q := 3 * X ^ 10 - 5 * X ^ 9 + 4 * X ^ 8 - X ^ 7 + 5 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + X + 2) (e := -X ^ 21 - 2 * X ^ 18 - 2 * X ^ 17 - 2 * X ^ 16 - 4 * X ^ 15 - 5 * X ^ 14 - 5 * X ^ 13 - 6 * X ^ 12 - 7 * X ^ 11 - 7 * X ^ 10 - 6 * X ^ 9 - 6 * X ^ 8 - 5 * X ^ 7 - 5 * X ^ 6 - 3 * X ^ 5 - 2 * X ^ 4 - X ^ 3 - X ^ 2) step2_10 step1 (by norm_num)
  simp only [f, r2_10, r1, r2, C_ofNat]
  ring

private noncomputable def r3_2 : ℤ[X] :=
  -X ^ 13 - 4 * X ^ 12 + 4 * X ^ 11 - 3 * X ^ 10 - X ^ 9 + 2 * X ^ 8 - 3 * X ^ 7 + 4 * X ^ 6 - 5 * X ^ 5 + 2 * X ^ 3 - 4 * X + 5

private theorem step3_2 : Fp ∣ X ^ 242 - r3_2.map red := by
  apply multiply_step (q := 3 * X ^ 12 - 4 * X ^ 11 - 4 * X ^ 9 - 3 * X ^ 8 + 2 * X ^ 7 - 2 * X ^ 6 + 4 * X ^ 5 + 2 * X ^ 4 + 5 * X ^ 2 + 4 * X - 1) (e := 2 * X ^ 26 + X ^ 25 + 2 * X ^ 24 + 3 * X ^ 23 + 4 * X ^ 22 + X ^ 21 + 6 * X ^ 20 - X ^ 19 + 6 * X ^ 18 + 4 * X ^ 17 + 8 * X ^ 16 + 12 * X ^ 14 + X ^ 13 + 5 * X ^ 12 - 6 * X ^ 11 + 3 * X ^ 10 - 9 * X ^ 9 + X ^ 8 - 7 * X ^ 7 + 3 * X ^ 4 - X ^ 3 + X ^ 2 + 2 * X) step2 step2 (by norm_num)
  simp only [f, r2, r3_2, C_ofNat]
  ring

private noncomputable def r3_4 : ℤ[X] :=
  -5 * X ^ 13 - 5 * X ^ 12 - 4 * X ^ 11 - 5 * X ^ 10 + 4 * X ^ 9 + 4 * X ^ 7 - X ^ 6 + 5 * X ^ 5 - 3 * X ^ 4 + 5 * X ^ 3 + 3 * X ^ 2 + 5

private theorem step3_4 : Fp ∣ X ^ 484 - r3_4.map red := by
  apply multiply_step (q := X ^ 12 - 4 * X ^ 11 - 3 * X ^ 9 - 3 * X ^ 8 + 2 * X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 3 + 3 * X ^ 2 - 3 * X - 2) (e := X ^ 25 + X ^ 24 - 2 * X ^ 23 + 5 * X ^ 22 + X ^ 20 + 6 * X ^ 19 - 2 * X ^ 18 + 10 * X ^ 17 - 4 * X ^ 16 + X ^ 15 + 6 * X ^ 14 - 4 * X ^ 13 - 4 * X ^ 12 + 3 * X ^ 11 - X ^ 10 - 3 * X ^ 9 + X ^ 8 - 6 * X ^ 7 + 8 * X ^ 6 - 5 * X ^ 5 - X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 3 * X + 2) step3_2 step3_2 (by norm_num)
  simp only [f, r3_2, r3_4, C_ofNat]
  ring

private noncomputable def r3_8 : ℤ[X] :=
  -4 * X ^ 13 - X ^ 11 + 3 * X ^ 10 + 4 * X ^ 8 + 2 * X ^ 7 - 5 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 - 2 * X ^ 2 - 2 * X - 5

private theorem step3_8 : Fp ∣ X ^ 968 - r3_8.map red := by
  apply multiply_step (q := 3 * X ^ 12 + 3 * X ^ 11 + 4 * X ^ 10 - 3 * X ^ 9 + X ^ 8 - 4 * X ^ 7 - 2 * X ^ 6 + X ^ 5 + 4 * X ^ 3 + 3 * X ^ 2 - 3 * X - 3) (e := 2 * X ^ 26 + 4 * X ^ 25 + 5 * X ^ 24 + 7 * X ^ 23 - 3 * X ^ 21 - 7 * X ^ 20 - 9 * X ^ 19 - 8 * X ^ 18 - 7 * X ^ 17 - 3 * X ^ 16 - 11 * X ^ 15 + X ^ 14 - 15 * X ^ 13 - X ^ 12 - 4 * X ^ 11 + 2 * X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 + 5 * X ^ 7 + X ^ 6 + 7 * X ^ 5 - 2 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + X + 3) step3_4 step3_4 (by norm_num)
  simp only [f, r3_4, r3_8, C_ofNat]
  ring

private noncomputable def r3_10 : ℤ[X] :=
  -4 * X ^ 13 + X ^ 12 + 4 * X ^ 11 - 3 * X ^ 10 + 3 * X ^ 9 - 2 * X ^ 8 - 5 * X ^ 7 - X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 3 * X + 2

private theorem step3_10 : Fp ∣ X ^ 1210 - r3_10.map red := by
  apply multiply_step (q := 4 * X ^ 12 + X ^ 11 + 2 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 8 + 2 * X ^ 7 - 5 * X ^ 6 - 3 * X ^ 5 + 3 * X ^ 4 - 2 * X ^ 2 - 5 * X - 5) (e := X ^ 25 - 2 * X ^ 24 - 3 * X ^ 22 - 2 * X ^ 21 - 3 * X ^ 20 - 2 * X ^ 19 + 2 * X ^ 18 - 6 * X ^ 17 + 4 * X ^ 16 + 4 * X ^ 14 + 2 * X ^ 13 + 4 * X ^ 12 + 7 * X ^ 11 + 8 * X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 12 * X ^ 7 + 2 * X ^ 6 + 6 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 2 * X - 2) step3_8 step3_2 (by norm_num)
  simp only [f, r3_8, r3_2, r3_10, C_ofNat]
  ring

private noncomputable def r3 : ℤ[X] :=
  5 * X ^ 13 - 5 * X ^ 12 - 4 * X ^ 11 - 2 * X ^ 10 + 2 * X ^ 9 + 5 * X ^ 8 - 3 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - X ^ 3 + 4 * X ^ 2 + 2 * X + 3

private theorem step3 : Fp ∣ X ^ 1331 - r3.map red := by
  apply multiply_step (q := -2 * X ^ 12 + X ^ 11 - X ^ 10 + 5 * X ^ 9 + 3 * X ^ 8 - X ^ 7 + 2 * X ^ 6 - 2 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 - 5 * X ^ 2 - 4 * X + 4) (e := 2 * X ^ 26 - X ^ 24 + 2 * X ^ 23 - X ^ 22 - X ^ 21 + 2 * X ^ 20 - 2 * X ^ 19 + X ^ 18 + X ^ 17 - 5 * X ^ 16 - 4 * X ^ 15 - 7 * X ^ 14 - 9 * X ^ 13 - 3 * X ^ 12 - 4 * X ^ 11 - 2 * X ^ 9 + 4 * X ^ 8 - 2 * X ^ 7 - X ^ 6 - 4 * X ^ 5 - 4 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X - 1) step3_10 step2 (by norm_num)
  simp only [f, r3_10, r2, r3, C_ofNat]
  ring

private noncomputable def r4_2 : ℤ[X] :=
  2 * X ^ 13 - 2 * X ^ 12 - X ^ 11 + 5 * X ^ 10 + 4 * X ^ 9 - 4 * X ^ 8 - 3 * X ^ 7 + 2 * X ^ 6 - X ^ 5 + 2 * X ^ 4 - 4 * X ^ 3 - X ^ 2 - 1

private theorem step4_2 : Fp ∣ X ^ 2662 - r4_2.map red := by
  apply multiply_step (q := 3 * X ^ 12 + 2 * X ^ 11 + 2 * X ^ 10 - 4 * X ^ 9 + 4 * X ^ 8 - 4 * X ^ 7 - X ^ 5 + 4 * X ^ 2 + 3 * X - 1) (e := 2 * X ^ 26 - 5 * X ^ 25 - 2 * X ^ 24 + X ^ 23 + 3 * X ^ 22 + 2 * X ^ 21 - 10 * X ^ 20 + X ^ 19 - 11 * X ^ 18 + 7 * X ^ 17 - 3 * X ^ 16 + X ^ 15 - 8 * X ^ 13 + 2 * X ^ 12 - 11 * X ^ 11 + 9 * X ^ 10 - 7 * X ^ 9 + 6 * X ^ 8 - 6 * X ^ 7 + 3 * X ^ 6 - 3 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 2 + X + 1) step3 step3 (by norm_num)
  simp only [f, r3, r4_2, C_ofNat]
  ring

private noncomputable def r4_4 : ℤ[X] :=
  -4 * X ^ 13 + 4 * X ^ 12 + 5 * X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 - 3 * X ^ 7 - X ^ 6 + X ^ 4 - 3 * X ^ 3 + 2 * X ^ 2 + 4 * X + 3

private theorem step4_4 : Fp ∣ X ^ 5324 - r4_4.map red := by
  apply multiply_step (q := 4 * X ^ 12 - X ^ 11 - 3 * X ^ 10 + 5 * X ^ 9 - 5 * X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 - 4 * X ^ 4 + 5 * X ^ 3 - 5 * X ^ 2 - 2) (e := -X ^ 25 + X ^ 23 - 2 * X ^ 22 - 4 * X ^ 21 + X ^ 20 + 3 * X ^ 19 - 4 * X ^ 18 - 5 * X ^ 17 - 3 * X ^ 16 + X ^ 15 + X ^ 14 - 3 * X ^ 13 - 5 * X ^ 12 + X ^ 11 + 3 * X ^ 10 - X ^ 9 + 3 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2) step4_2 step4_2 (by norm_num)
  simp only [f, r4_2, r4_4, C_ofNat]
  ring

private noncomputable def r4_8 : ℤ[X] :=
  2 * X ^ 12 + 4 * X ^ 11 + 4 * X ^ 10 - X ^ 8 - 4 * X ^ 7 - 5 * X ^ 6 + 4 * X ^ 5 + X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 2 * X + 3

private theorem step4_8 : Fp ∣ X ^ 10648 - r4_8.map red := by
  apply multiply_step (q := 5 * X ^ 12 - 4 * X ^ 11 + 4 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 - 2 * X ^ 6 - 4 * X ^ 5 + 5 * X ^ 3 + X ^ 2 + 3 * X - 5) (e := X ^ 26 - 3 * X ^ 25 + X ^ 24 - 5 * X ^ 23 + X ^ 22 - X ^ 21 + 4 * X ^ 20 - X ^ 19 + X ^ 18 - 4 * X ^ 17 + X ^ 16 - 4 * X ^ 15 - 2 * X ^ 13 + 3 * X ^ 12 + 3 * X ^ 11 + 6 * X ^ 10 + X ^ 9 - 2 * X ^ 8 - 2 * X ^ 7 + 2 * X ^ 6 - X ^ 5 - 2 * X ^ 4 + 3 * X ^ 2 + 3 * X + 1) step4_4 step4_4 (by norm_num)
  simp only [f, r4_4, r4_8, C_ofNat]
  ring

private noncomputable def r4_10 : ℤ[X] :=
  -5 * X ^ 13 + 4 * X ^ 12 + X ^ 11 - 2 * X ^ 10 + X ^ 9 + 4 * X ^ 8 + X ^ 7 - 4 * X ^ 6 - 2 * X ^ 5 - 5 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 2

private theorem step4_10 : Fp ∣ X ^ 13310 - r4_10.map red := by
  apply multiply_step (q := 4 * X ^ 11 + 5 * X ^ 9 + 3 * X ^ 8 + 5 * X ^ 7 + 5 * X ^ 6 - X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 - 4 * X ^ 2 - 5) (e := -X ^ 23 - 2 * X ^ 22 - X ^ 21 - 2 * X ^ 20 - 6 * X ^ 19 - 8 * X ^ 18 - 12 * X ^ 17 - 13 * X ^ 16 - 7 * X ^ 15 - 7 * X ^ 14 - 12 * X ^ 13 - 10 * X ^ 12 - 4 * X ^ 11 - 3 * X ^ 10 + X ^ 9 - X ^ 8 - X ^ 7 + 5 * X ^ 6 + 3 * X ^ 4 + X ^ 3 + X ^ 2 + X) step4_8 step4_2 (by norm_num)
  simp only [f, r4_8, r4_2, r4_10, C_ofNat]
  ring

private noncomputable def r4 : ℤ[X] :=
  -5 * X ^ 13 - X ^ 12 - 5 * X ^ 11 - X ^ 10 + X ^ 9 - 4 * X ^ 8 + 5 * X ^ 7 + 4 * X ^ 5 + 2 * X ^ 4 - 5 * X ^ 3 - X ^ 2 - X + 2

private theorem step4 : Fp ∣ X ^ 14641 - r4.map red := by
  apply multiply_step (q := -3 * X ^ 12 + 4 * X ^ 11 + 4 * X ^ 10 + 2 * X ^ 9 + X ^ 8 + 3 * X ^ 7 - X ^ 6 + 2 * X ^ 5 - 2 * X ^ 4 - 5 * X ^ 3 + 5 * X ^ 2 + 4) (e := -2 * X ^ 26 + 4 * X ^ 25 - 2 * X ^ 23 - X ^ 22 - 2 * X ^ 21 - X ^ 20 - 10 * X ^ 19 - X ^ 18 - 7 * X ^ 17 + 2 * X ^ 16 - 4 * X ^ 15 - 5 * X ^ 14 - 5 * X ^ 13 - 7 * X ^ 12 - 4 * X ^ 10 + 2 * X ^ 9 - 4 * X ^ 8 - 4 * X ^ 7 - 4 * X ^ 6 - 3 * X ^ 5 - X ^ 4) step4_10 step3 (by norm_num)
  simp only [f, r4_10, r3, r4, C_ofNat]
  ring

private theorem exclude4 {j : (ZMod 11)[X]} (hj : Irreducible j) (hdiv : j ∣ Fp) :
    ¬ j ∣ X ^ 14641 - X := by
  apply exclude_factor hj hdiv step4 (a := -X ^ 12 - 3 * X ^ 11 - 5 * X ^ 10 - 4 * X ^ 9 + 4 * X ^ 8 - 4 * X ^ 7 - 3 * X ^ 6 + 2 * X ^ 5 - 5 * X ^ 4 + 5 * X ^ 3 - 3 * X ^ 2 + X + 4) (b := -5 * X ^ 11 + 5 * X ^ 9 + 2 * X ^ 8 - 4 * X ^ 7 - 2 * X ^ 6 + X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 4 * X ^ 2 - 2 * X + 4) (e := X ^ 24 + 3 * X ^ 23 + 3 * X ^ 22 - X ^ 21 + 3 * X ^ 20 + X ^ 19 + X ^ 17 - 7 * X ^ 16 + 6 * X ^ 15 - 2 * X ^ 14 + X ^ 13 + 7 * X ^ 12 - 5 * X ^ 11 + 10 * X ^ 10 + 2 * X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + X ^ 6 + 7 * X ^ 5 + X ^ 4 + X ^ 3 + 1)
  simp only [r4, f, C_ofNat]
  ring

private noncomputable def r5_2 : ℤ[X] :=
  2 * X ^ 13 + 4 * X ^ 12 + X ^ 11 + X ^ 10 + 4 * X ^ 9 + X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 - X ^ 5 - 5 * X ^ 4 + X ^ 3 - X + 3

private theorem step5_2 : Fp ∣ X ^ 29282 - r5_2.map red := by
  apply multiply_step (q := 3 * X ^ 12 - 4 * X ^ 11 - 3 * X ^ 10 - 4 * X ^ 9 - X ^ 8 + 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 - X ^ 4 - 4 * X ^ 3 + 4 * X ^ 2 - 5 * X + 1) (e := 2 * X ^ 26 + X ^ 25 + 5 * X ^ 24 + 2 * X ^ 23 + 2 * X ^ 22 + 6 * X ^ 21 - 2 * X ^ 20 + 5 * X ^ 19 - 5 * X ^ 18 - X ^ 17 + 6 * X ^ 16 - 2 * X ^ 15 + 10 * X ^ 14 - X ^ 13 + 3 * X ^ 12 + 6 * X ^ 11 - X ^ 10 + 2 * X ^ 9 - 5 * X ^ 8 + 2 * X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 - X ^ 3) step4 step4 (by norm_num)
  simp only [f, r4, r5_2, C_ofNat]
  ring

private noncomputable def r5_4 : ℤ[X] :=
  -5 * X ^ 13 - 4 * X ^ 12 + 4 * X ^ 10 - X ^ 9 - 3 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 - 4 * X ^ 3 + 2 * X ^ 2 - 3 * X

private theorem step5_4 : Fp ∣ X ^ 58564 - r5_4.map red := by
  apply multiply_step (q := 4 * X ^ 12 + X ^ 11 + 4 * X ^ 10 - 5 * X ^ 9 + 3 * X ^ 8 - 4 * X ^ 7 - 2 * X ^ 6 - X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + X - 2) (e := X ^ 25 + X ^ 24 + X ^ 21 + X ^ 20 + 3 * X ^ 19 + 2 * X ^ 18 - X ^ 17 + X ^ 16 + 4 * X ^ 15 + 3 * X ^ 14 + 3 * X ^ 13 + 5 * X ^ 12 + 2 * X ^ 10 + 7 * X ^ 9 + 4 * X ^ 8 + 3 * X ^ 7 + 4 * X ^ 6 + 2 * X ^ 5 - 3 * X ^ 4 + X ^ 3 + 1) step5_2 step5_2 (by norm_num)
  simp only [f, r5_2, r5_4, C_ofNat]
  ring

private noncomputable def r5_8 : ℤ[X] :=
  X ^ 13 - 2 * X ^ 12 + X ^ 11 + 4 * X ^ 10 - 4 * X ^ 8 - 5 * X ^ 7 - 4 * X ^ 6 + 2 * X ^ 5 - 5 * X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 - 3 * X - 4

private theorem step5_8 : Fp ∣ X ^ 117128 - r5_8.map red := by
  apply multiply_step (q := 3 * X ^ 12 + 4 * X ^ 11 - 2 * X ^ 10 + 4 * X ^ 9 + 4 * X ^ 8 + 4 * X ^ 7 - X ^ 5 - 5 * X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 - 5 * X + 4) (e := 2 * X ^ 26 + 3 * X ^ 25 + X ^ 24 - 5 * X ^ 23 - 5 * X ^ 22 + 2 * X ^ 20 - 3 * X ^ 19 - 3 * X ^ 18 - 8 * X ^ 17 - 6 * X ^ 16 - 6 * X ^ 15 + 3 * X ^ 14 - 2 * X ^ 13 + X ^ 10 - 3 * X ^ 9 + 7 * X ^ 8 - 3 * X ^ 7 + 7 * X ^ 6 - 4 * X ^ 5 + 3 * X ^ 4 - X ^ 3) step5_4 step5_4 (by norm_num)
  simp only [f, r5_4, r5_8, C_ofNat]
  ring

private noncomputable def r5_10 : ℤ[X] :=
  -2 * X ^ 13 + 3 * X ^ 12 - 5 * X ^ 11 - 2 * X ^ 10 + 4 * X ^ 9 + 2 * X ^ 7 + 2 * X ^ 6 + 5 * X ^ 5 - 2 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 - 4 * X - 2

private theorem step5_10 : Fp ∣ X ^ 146410 - r5_10.map red := by
  apply multiply_step (q := 2 * X ^ 12 - 2 * X ^ 11 - 5 * X ^ 10 + X ^ 9 - 3 * X ^ 8 - 2 * X ^ 7 + 2 * X ^ 5 + 4 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 3 * X + 1) (e := X ^ 23 + 2 * X ^ 22 + X ^ 21 + X ^ 20 + X ^ 18 + 3 * X ^ 17 - 4 * X ^ 15 - 4 * X ^ 14 - 5 * X ^ 13 - 3 * X ^ 12 - 4 * X ^ 10 - 5 * X ^ 9 - 4 * X ^ 7 - 6 * X ^ 6 + X ^ 5 - 2 * X ^ 3 + X ^ 2 - 1) step5_8 step5_2 (by norm_num)
  simp only [f, r5_8, r5_2, r5_10, C_ofNat]
  ring

private noncomputable def r5 : ℤ[X] :=
  -3 * X ^ 13 + X ^ 12 + X ^ 11 - 3 * X ^ 10 - 5 * X ^ 9 - 4 * X ^ 8 - X ^ 7 + X ^ 5 + X ^ 4 + 5 * X ^ 3 - X ^ 2 - 2 * X - 5

private theorem step5 : Fp ∣ X ^ 161051 - r5.map red := by
  apply multiply_step (q := -X ^ 12 - X ^ 11 + X ^ 10 + 5 * X ^ 9 + 4 * X ^ 8 - 3 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 - 4 * X ^ 4 - X ^ 3 - 2 * X ^ 2 + 5 * X + 1) (e := X ^ 26 - X ^ 25 + 3 * X ^ 24 + 2 * X ^ 21 - 6 * X ^ 20 - X ^ 19 - 7 * X ^ 18 - 3 * X ^ 17 - 4 * X ^ 16 - 7 * X ^ 15 + 4 * X ^ 14 + 2 * X ^ 13 + 5 * X ^ 12 - 2 * X ^ 11 + X ^ 10 + 3 * X ^ 9 - 3 * X ^ 8 - 3 * X ^ 6 - 2 * X ^ 5 - X) step5_10 step4 (by norm_num)
  simp only [f, r5_10, r4, r5, C_ofNat]
  ring

private theorem exclude5 {j : (ZMod 11)[X]} (hj : Irreducible j) (hdiv : j ∣ Fp) :
    ¬ j ∣ X ^ 161051 - X := by
  apply exclude_factor hj hdiv step5 (a := X ^ 13 + 3 * X ^ 12 + 3 * X ^ 11 - 2 * X ^ 10 + 2 * X ^ 9 - 5 * X ^ 8 - 5 * X ^ 7 + 4 * X ^ 6 + X ^ 5 + 5 * X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 3 * X) (b := 3 * X ^ 12 + 5 * X ^ 11 - 3 * X ^ 10 + 2 * X ^ 9 + X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 - 3 * X ^ 5 - 3 * X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 + 5 * X + 1) (e := 2 * X ^ 23 + X ^ 22 + 2 * X ^ 21 + 2 * X ^ 20 + X ^ 19 + 6 * X ^ 18 + 8 * X ^ 17 + 10 * X ^ 16 + 5 * X ^ 15 + 3 * X ^ 14 + X ^ 12 + 2 * X ^ 10 + 8 * X ^ 9 + 9 * X ^ 8 + 7 * X ^ 7 - 2 * X ^ 6 + X ^ 5 - X ^ 4 + 3 * X ^ 3 + X ^ 2 + 2 * X)
  simp only [r5, f, C_ofNat]
  ring

private noncomputable def r6_2 : ℤ[X] :=
  -3 * X ^ 13 + 4 * X ^ 12 + 5 * X ^ 11 + X ^ 10 - 4 * X ^ 9 + 5 * X ^ 8 + 4 * X ^ 7 + 3 * X ^ 6 + X ^ 5 - 3 * X ^ 4 - X ^ 3 - 2 * X ^ 2

private theorem step6_2 : Fp ∣ X ^ 322102 - r6_2.map red := by
  apply multiply_step (q := -2 * X ^ 12 - 4 * X ^ 11 + X ^ 10 - 4 * X ^ 9 - 5 * X ^ 8 - 2 * X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 - 5 * X ^ 4 + X ^ 3 + X ^ 2 + 3 * X + 3) (e := X ^ 26 + 3 * X ^ 23 + 5 * X ^ 22 + 4 * X ^ 21 + 3 * X ^ 20 + 7 * X ^ 19 + 11 * X ^ 18 + 10 * X ^ 17 + 5 * X ^ 16 + 8 * X ^ 15 + 7 * X ^ 14 + 2 * X ^ 13 - 5 * X ^ 12 - 2 * X ^ 11 + 5 * X ^ 10 + 6 * X ^ 9 + 2 * X ^ 8 - 2 * X ^ 7 - X ^ 6 - 4 * X ^ 5 - 4 * X ^ 4 - 6 * X ^ 3 + X + 2) step5 step5 (by norm_num)
  simp only [f, r5, r6_2, C_ofNat]
  ring

private noncomputable def r6_4 : ℤ[X] :=
  -3 * X ^ 13 + X ^ 12 + 2 * X ^ 11 - 4 * X ^ 10 - 3 * X ^ 8 - 5 * X ^ 7 + 3 * X ^ 6 - 4 * X ^ 5 + 2 * X ^ 4 + 5 * X ^ 3 - 3 * X ^ 2 + 5 * X - 4

private theorem step6_4 : Fp ∣ X ^ 644204 - r6_4.map red := by
  apply multiply_step (q := -2 * X ^ 12 - X ^ 10 - 3 * X ^ 9 + 5 * X ^ 8 + X ^ 7 + 4 * X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 - 5 * X ^ 2 - 2 * X + 4) (e := X ^ 26 - 2 * X ^ 25 - X ^ 24 + 4 * X ^ 23 + 6 * X ^ 22 - 4 * X ^ 21 - X ^ 20 + 6 * X ^ 19 + 7 * X ^ 18 + X ^ 17 - 2 * X ^ 16 - 3 * X ^ 15 - 3 * X ^ 14 + X ^ 13 - 2 * X ^ 12 - 3 * X ^ 11 - 6 * X ^ 10 - 3 * X ^ 9 + X ^ 5 + X ^ 4 - X) step6_2 step6_2 (by norm_num)
  simp only [f, r6_2, r6_4, C_ofNat]
  ring

private noncomputable def r6_8 : ℤ[X] :=
  -4 * X ^ 13 + X ^ 12 - X ^ 11 + 3 * X ^ 10 - 5 * X ^ 9 + 5 * X ^ 7 + 5 * X ^ 6 - 2 * X ^ 4 - 4 * X ^ 3 + 3 * X ^ 2 + X + 2

private theorem step6_8 : Fp ∣ X ^ 1288408 - r6_8.map red := by
  apply multiply_step (q := -2 * X ^ 12 - 4 * X ^ 11 - 5 * X ^ 10 - X ^ 9 + 2 * X ^ 8 + 2 * X ^ 6 + 5 * X ^ 5 + 2 * X ^ 3 - X ^ 2 - 3 * X + 3) (e := X ^ 26 + 4 * X ^ 23 + 2 * X ^ 22 + 4 * X ^ 21 + 8 * X ^ 20 + 7 * X ^ 18 + 7 * X ^ 17 - 3 * X ^ 16 + 9 * X ^ 15 - 3 * X ^ 14 - 3 * X ^ 13 + 5 * X ^ 12 - 14 * X ^ 11 - X ^ 10 - X ^ 9 - 9 * X ^ 8 + 8 * X ^ 7 - 7 * X ^ 6 + X ^ 5 + 4 * X ^ 4 - 6 * X ^ 3 + 4 * X ^ 2 - 4 * X + 1) step6_4 step6_4 (by norm_num)
  simp only [f, r6_4, r6_8, C_ofNat]
  ring

private noncomputable def r6_10 : ℤ[X] :=
  5 * X ^ 13 + 2 * X ^ 11 + 4 * X ^ 10 + X ^ 9 - 5 * X ^ 8 - 5 * X ^ 7 - X ^ 6 + 4 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 - 5 * X - 5

private theorem step6_10 : Fp ∣ X ^ 1610510 - r6_10.map red := by
  apply multiply_step (q := X ^ 12 + 2 * X ^ 11 - 5 * X ^ 10 - X ^ 9 + X ^ 8 + 4 * X ^ 7 + X ^ 5 - 3 * X ^ 4 - 4 * X ^ 3 - 2 * X ^ 2 - 5 * X + 5) (e := X ^ 26 - 2 * X ^ 25 - X ^ 24 - X ^ 23 + 3 * X ^ 22 - 3 * X ^ 21 - 3 * X ^ 20 - 2 * X ^ 19 + 6 * X ^ 18 + 3 * X ^ 17 - X ^ 16 - 2 * X ^ 15 + 2 * X ^ 14 + 7 * X ^ 13 + 7 * X ^ 12 + X ^ 11 + X ^ 9 + 5 * X ^ 8 + 5 * X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 - X ^ 2) step6_8 step6_2 (by norm_num)
  simp only [f, r6_8, r6_2, r6_10, C_ofNat]
  ring

private noncomputable def r6 : ℤ[X] :=
  4 * X ^ 13 + X ^ 12 - 4 * X ^ 11 - 3 * X ^ 10 + X ^ 9 + 3 * X ^ 8 - 5 * X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 - 5 * X ^ 2 - X - 3

private theorem step6 : Fp ∣ X ^ 1771561 - r6.map red := by
  apply multiply_step (q := -4 * X ^ 12 - 2 * X ^ 11 + 5 * X ^ 10 - 5 * X ^ 9 + 4 * X ^ 8 - 5 * X ^ 7 - X ^ 6 + 4 * X ^ 5 - 3 * X ^ 4 - 2 * X ^ 3 + 2 * X - 5) (e := -X ^ 26 + X ^ 25 - X ^ 23 + X ^ 21 - X ^ 19 + 2 * X ^ 18 + 5 * X ^ 17 + 8 * X ^ 16 + 4 * X ^ 15 + 6 * X ^ 14 + X ^ 13 - 5 * X ^ 12 - 5 * X ^ 11 + 2 * X ^ 10 + 8 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 + 5 * X ^ 6 + 2 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 + X ^ 2 + 4 * X + 3) step6_10 step5 (by norm_num)
  simp only [f, r6_10, r5, r6, C_ofNat]
  ring

private theorem exclude6 {j : (ZMod 11)[X]} (hj : Irreducible j) (hdiv : j ∣ Fp) :
    ¬ j ∣ X ^ 1771561 - X := by
  apply exclude_factor hj hdiv step6 (a := -3 * X ^ 13 - 2 * X ^ 12 + 3 * X ^ 11 + 5 * X ^ 10 + 2 * X ^ 9 + X ^ 8 - 2 * X ^ 7 + 5 * X ^ 6 + X ^ 5 + 4 * X ^ 3 + 2 * X ^ 2 - 2 * X + 4) (b := X ^ 12 - X ^ 11 + 2 * X ^ 9 + 3 * X ^ 8 - 3 * X ^ 7 + 5 * X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 - 2 * X + 2) (e := -X ^ 26 - X ^ 25 + 2 * X ^ 24 + 4 * X ^ 23 + X ^ 22 - 3 * X ^ 21 - 2 * X ^ 20 + 5 * X ^ 19 + 6 * X ^ 18 + X ^ 17 + X ^ 16 + 3 * X ^ 15 + 2 * X ^ 14 + 2 * X ^ 13 - 2 * X ^ 12 - X ^ 11 + X ^ 10 - X ^ 9 - 2 * X ^ 8 - 3 * X ^ 6 - 2 * X ^ 5 - X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 1)
  simp only [r6, f, C_ofNat]
  ring

private noncomputable def r7_2 : ℤ[X] :=
  -2 * X ^ 13 - 5 * X ^ 12 - 3 * X ^ 11 + 5 * X ^ 10 + 2 * X ^ 9 - X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 - X ^ 4 + X ^ 3 - 5 * X ^ 2 + 3 * X - 1

private theorem step7_2 : Fp ∣ X ^ 3543122 - r7_2.map red := by
  apply multiply_step (q := 5 * X ^ 12 + 3 * X ^ 11 + 5 * X ^ 10 + X ^ 8 - X ^ 7 + 5 * X ^ 6 + 4 * X ^ 5 - X ^ 4 - 4 * X ^ 3 - 4 * X ^ 2 + 5 * X - 1) (e := X ^ 26 - 4 * X ^ 24 - 5 * X ^ 23 - 2 * X ^ 22 - 5 * X ^ 20 - 13 * X ^ 19 - 11 * X ^ 18 - 5 * X ^ 17 - 6 * X ^ 16 - 10 * X ^ 15 - 6 * X ^ 14 - 2 * X ^ 13 - X ^ 12 - 2 * X ^ 11 + 4 * X ^ 9 + 4 * X ^ 8 + 3 * X ^ 7 + 6 * X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 1) step6 step6 (by norm_num)
  simp only [f, r6, r7_2, C_ofNat]
  ring

private noncomputable def r7_4 : ℤ[X] :=
  -4 * X ^ 13 - 5 * X ^ 12 - X ^ 11 + 3 * X ^ 10 - 3 * X ^ 9 + 4 * X ^ 8 + X ^ 7 - 4 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 - 5 * X ^ 3 + 5 * X ^ 2 + X - 2

private theorem step7_4 : Fp ∣ X ^ 7086244 - r7_4.map red := by
  apply multiply_step (q := 4 * X ^ 12 + 5 * X ^ 11 - 5 * X ^ 10 - 2 * X ^ 9 - 4 * X ^ 7 + 4 * X ^ 6 - 5 * X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 - 2 * X ^ 2 - 2 * X + 3) (e := X ^ 25 + 3 * X ^ 24 - 7 * X ^ 22 - 6 * X ^ 21 + 2 * X ^ 20 + X ^ 19 - 5 * X ^ 18 - 3 * X ^ 17 + 6 * X ^ 16 + 8 * X ^ 15 + 6 * X ^ 14 + 5 * X ^ 13 + 3 * X ^ 12 + 9 * X ^ 11 + 6 * X ^ 10 + 6 * X ^ 9 + 4 * X ^ 7 + 3 * X ^ 6 + 4 * X ^ 4 - 2 * X ^ 3 + X ^ 2 - X) step7_2 step7_2 (by norm_num)
  simp only [f, r7_2, r7_4, C_ofNat]
  ring

private noncomputable def r7_8 : ℤ[X] :=
  -2 * X ^ 13 - 5 * X ^ 12 - 5 * X ^ 11 - 3 * X ^ 10 - X ^ 9 + 5 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 4 * X ^ 5 + X ^ 4 - 4 * X ^ 3 - X ^ 2 + 5 * X - 2

private theorem step7_8 : Fp ∣ X ^ 14172488 - r7_8.map red := by
  apply multiply_step (q := 5 * X ^ 12 + 2 * X ^ 11 + 4 * X ^ 10 - 2 * X ^ 9 - 5 * X ^ 8 + X ^ 7 - 5 * X ^ 6 + 4 * X ^ 5 - 2 * X ^ 4 + X ^ 3 - 5 * X ^ 2 + X - 5) (e := X ^ 26 + 3 * X ^ 25 + 2 * X ^ 24 - 3 * X ^ 23 - 3 * X ^ 22 - 4 * X ^ 21 - 6 * X ^ 20 - 3 * X ^ 19 + 2 * X ^ 18 - 7 * X ^ 17 + 6 * X ^ 15 - 6 * X ^ 14 + 14 * X ^ 12 - 3 * X ^ 11 + 6 * X ^ 10 + 13 * X ^ 9 - 3 * X ^ 8 + 4 * X ^ 7 + 10 * X ^ 6 - 3 * X ^ 5 + 3 * X ^ 4 + 5 * X ^ 3 + 1) step7_4 step7_4 (by norm_num)
  simp only [f, r7_4, r7_8, C_ofNat]
  ring

private noncomputable def r7_10 : ℤ[X] :=
  -X ^ 13 - 4 * X ^ 12 + X ^ 11 + 5 * X ^ 10 - X ^ 9 + 4 * X ^ 7 - 4 * X ^ 6 + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 - 3

private theorem step7_10 : Fp ∣ X ^ 17715610 - r7_10.map red := by
  apply multiply_step (q := 4 * X ^ 12 + 5 * X ^ 11 - X ^ 10 - 2 * X ^ 9 + 4 * X ^ 8 - 3 * X ^ 7 + 4 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 - 3 * X ^ 2 + X + 5) (e := X ^ 25 + 3 * X ^ 24 + 2 * X ^ 23 - 3 * X ^ 22 - 6 * X ^ 21 - 6 * X ^ 20 - 5 * X ^ 19 - 4 * X ^ 18 - 8 * X ^ 17 - 8 * X ^ 16 - 2 * X ^ 15 - X ^ 14 - 9 * X ^ 13 - 8 * X ^ 12 - X ^ 11 - 8 * X ^ 10 - 5 * X ^ 9 - 5 * X ^ 8 - 5 * X ^ 7 - 4 * X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 + X ^ 2 - 2 * X) step7_8 step7_2 (by norm_num)
  simp only [f, r7_8, r7_2, r7_10, C_ofNat]
  ring

private noncomputable def r7 : ℤ[X] :=
  -X ^ 13 - 3 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 7 - 4 * X ^ 6 - X ^ 5 - X ^ 3 - X ^ 2 - X

private theorem step7 : Fp ∣ X ^ 19487171 - r7.map red := by
  apply multiply_step (q := -4 * X ^ 12 - 2 * X ^ 11 - X ^ 10 + 2 * X ^ 8 - 4 * X ^ 7 + 3 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 - 3 * X - 2) (e := -X ^ 25 + X ^ 24 + 5 * X ^ 23 + 3 * X ^ 22 + 2 * X ^ 20 + 3 * X ^ 19 + 5 * X ^ 18 + 4 * X ^ 17 + X ^ 16 + X ^ 15 - 2 * X ^ 14 - 7 * X ^ 13 - 3 * X ^ 12 - 2 * X ^ 11 - 5 * X ^ 10 - 5 * X ^ 9 - 3 * X ^ 8 - 3 * X ^ 7 - 2 * X ^ 5 - X ^ 4 + X ^ 3 + 2 * X ^ 2 + X + 1) step7_10 step6 (by norm_num)
  simp only [f, r7_10, r6, r7, C_ofNat]
  ring

private theorem exclude7 {j : (ZMod 11)[X]} (hj : Irreducible j) (hdiv : j ∣ Fp) :
    ¬ j ∣ X ^ 19487171 - X := by
  apply exclude_factor hj hdiv step7 (a := -3 * X ^ 13 + 2 * X ^ 12 - 2 * X ^ 11 - 2 * X ^ 10 - 2 * X ^ 9 - 4 * X ^ 8 - 4 * X ^ 7 + 2 * X ^ 6 - X ^ 5 - X ^ 3 - 3 * X ^ 2 - 4 * X + 5) (b := -3 * X ^ 12 + 5 * X ^ 11 - 4 * X ^ 10 - 3 * X ^ 9 + 5 * X ^ 8 + 2 * X ^ 7 + 5 * X ^ 6 + 2 * X ^ 5 - 5 * X ^ 4 + X ^ 3 - 3 * X + 1) (e := X ^ 21 + X ^ 20 + X ^ 19 + 3 * X ^ 18 + 5 * X ^ 17 + 4 * X ^ 16 + 4 * X ^ 15 + 6 * X ^ 14 + 5 * X ^ 13 + 4 * X ^ 12 + 3 * X ^ 11 + X ^ 10 + 2 * X ^ 9 + 3 * X ^ 8 - 2 * X ^ 6 - X ^ 5 - X)
  simp only [r7, f, C_ofNat]
  ring

end ModularArithmetic

private theorem f_irreducible : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f_monic.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map red _ f_monic
  have hm := f_monic.map red
  have hd : Fp.natDegree = 14 := (f_monic.natDegree_map red).trans f_degree
  apply (irreducible_iff_lt_natDegree_lt hm.ne_zero (not_isUnit_of_natDegree_pos _ (by omega : 0 < Fp.natDegree))).mpr
  intro h hh hdeg hdiv
  have hpos := (Finset.mem_Ioc.mp hdeg).1
  have hbound := (Finset.mem_Ioc.mp hdeg).2
  obtain ⟨j, hj, hjh⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos h hpos) hh.ne_zero
  have hp := hj.natDegree_pos
  have hb := natDegree_le_of_dvd hjh hh.ne_zero
  have hjs := hjh.trans hdiv
  by_cases h7 : j.natDegree ∣ 7
  · apply exclude7 hj hjs
    simpa only [Nat.card_zmod, show (11 : ℕ) ^ 7 = 19487171 by decide] using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h7
  by_cases h6 : j.natDegree ∣ 6
  · apply exclude6 hj hjs
    simpa only [Nat.card_zmod, show (11 : ℕ) ^ 6 = 1771561 by decide] using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h6
  by_cases h5 : j.natDegree ∣ 5
  · apply exclude5 hj hjs
    simpa only [Nat.card_zmod, show (11 : ℕ) ^ 5 = 161051 by decide] using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h5
  by_cases h4 : j.natDegree ∣ 4
  · apply exclude4 hj hjs
    simpa only [Nat.card_zmod, show (11 : ℕ) ^ 4 = 14641 by decide] using hj.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h4
  rw [hd] at hbound
  have : j.natDegree ≤ 7 := by omega
  interval_cases j.natDegree <;> simp_all

noncomputable def g : ℤ[X] :=
  -X ^ 13 - C 3 * X ^ 10 - C 2 * X ^ 9 - C 2 * X ^ 7 - C 4 * X ^ 6 - X ^ 5 - X ^ 3 - X ^ 2 - X

noncomputable def signedF : ℤ[X] :=
  X ^ 18 - X ^ 17 + X ^ 16 + X ^ 15 - X ^ 13 + X ^ 12 - X ^ 11 - X ^ 10 - X ^ 8 - X ^ 7 + X ^ 6 - X ^ 3 + X ^ 2 + 1

private theorem horner_step {p r t q c : ℤ[X]} (hp : f ∣ p-r)
    (hc : r*g+c-t = f*q) : f ∣ (p*g+c)-t := by
  rw [show (p*g+c)-t = (p-r)*g+(r*g+c-t) by ring, hc]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_right _ _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem divides_composition : f ∣ f.comp g := by
  let p0 : ℤ[X] := 1
  let t0 : ℤ[X] := 1
  have h0 : f ∣ p0-t0 := by simp [p0,t0]
  let p1 : ℤ[X] := p0*g+(1)
  let t1 : ℤ[X] := -X ^ 13 - 3 * X ^ 10 - 2 * X ^ 9 - 2 * X ^ 7 - 4 * X ^ 6 - X ^ 5 - X ^ 3 - X ^ 2 - X + 1
  have h1 : f ∣ p1-t1 := by
    apply horner_step (q := 0) h0
    simp only [t0, t1, f, g, C_ofNat]
    ring
  let p2 : ℤ[X] := p1*g+(1)
  let t2 : ℤ[X] := -2 * X ^ 13 - X ^ 12 - 6 * X ^ 10 - 6 * X ^ 9 - X ^ 8 - 4 * X ^ 7 - 9 * X ^ 6 - 3 * X ^ 5 - X ^ 4 - 3 * X ^ 3 - 3 * X ^ 2 - 2 * X
  have h2 : f ∣ p2-t2 := by
    apply horner_step (q := X ^ 12 - X ^ 11 + 4 * X ^ 9 - 2 * X ^ 8 - X ^ 7 + 4 * X ^ 6 + X ^ 5 - 2 * X ^ 4 + 2 * X ^ 2 - X + 1) h1
    simp only [t1, t2, f, g, C_ofNat]
    ring
  let p3 : ℤ[X] := p2*g+(3)
  let t3 : ℤ[X] := -2 * X ^ 13 - X ^ 12 - 6 * X ^ 10 - 7 * X ^ 9 - X ^ 8 - 4 * X ^ 7 - 11 * X ^ 6 - 4 * X ^ 5 - X ^ 4 - 4 * X ^ 3 - 4 * X ^ 2 - 2 * X + 1
  have h3 : f ∣ p3-t3 := by
    apply horner_step (q := 2 * X ^ 12 - X ^ 11 - X ^ 10 + 8 * X ^ 9 - X ^ 8 - 4 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - 5 * X ^ 4 + X ^ 3 + 4 * X ^ 2 - 2 * X + 2) h2
    simp only [t2, t3, f, g, C_ofNat]
    ring
  let p4 : ℤ[X] := p3*g+(5)
  let t4 : ℤ[X] := -3 * X ^ 13 - X ^ 12 - 9 * X ^ 10 - 9 * X ^ 9 - X ^ 8 - 6 * X ^ 7 - 15 * X ^ 6 - 5 * X ^ 5 - 5 * X ^ 3 - 5 * X ^ 2 - 2 * X + 3
  have h4 : f ∣ p4-t4 := by
    apply horner_step (q := 2 * X ^ 12 - X ^ 11 - X ^ 10 + 8 * X ^ 9 - 5 * X ^ 7 + 8 * X ^ 6 + 7 * X ^ 5 - 7 * X ^ 4 + X ^ 3 + 6 * X ^ 2 - 3 * X + 2) h3
    simp only [t3, t4, f, g, C_ofNat]
    ring
  let p5 : ℤ[X] := p4*g+(4)
  let t5 : ℤ[X] := -4 * X ^ 13 - X ^ 12 + X ^ 11 - 12 * X ^ 10 - 10 * X ^ 9 + 2 * X ^ 8 - 6 * X ^ 7 - 18 * X ^ 6 - 2 * X ^ 5 + 3 * X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 - X + 3
  have h5 : f ∣ p5-t5 := by
    apply horner_step (q := 3 * X ^ 12 - 2 * X ^ 11 - X ^ 10 + 12 * X ^ 9 - 2 * X ^ 8 - 6 * X ^ 7 + 12 * X ^ 6 + 8 * X ^ 5 - 9 * X ^ 4 + 9 * X ^ 2 - 4 * X + 1) h4
    simp only [t4, t5, f, g, C_ofNat]
    ring
  let p6 : ℤ[X] := p5*g+(4)
  let t6 : ℤ[X] := -4 * X ^ 13 - X ^ 12 + X ^ 11 - 12 * X ^ 10 - 10 * X ^ 9 + 3 * X ^ 8 - 6 * X ^ 7 - 19 * X ^ 6 + 3 * X ^ 4 - 7 * X ^ 3 - 6 * X ^ 2 + 2
  have h6 : f ∣ p6-t6 := by
    apply horner_step (q := 4 * X ^ 12 - 3 * X ^ 11 - 2 * X ^ 10 + 17 * X ^ 9 - 5 * X ^ 8 - 10 * X ^ 7 + 18 * X ^ 6 + 8 * X ^ 5 - 15 * X ^ 4 + X ^ 3 + 12 * X ^ 2 - 7 * X + 2) h5
    simp only [t5, t6, f, g, C_ofNat]
    ring
  let p7 : ℤ[X] := p6*g+(6)
  let t7 : ℤ[X] := -3 * X ^ 13 + X ^ 11 - 9 * X ^ 10 - 7 * X ^ 9 + 4 * X ^ 8 - 5 * X ^ 7 - 16 * X ^ 6 + X ^ 5 + 3 * X ^ 4 - 7 * X ^ 3 - 5 * X ^ 2 + 2 * X + 3
  have h7 : f ∣ p7-t7 := by
    apply horner_step (q := 4 * X ^ 12 - 3 * X ^ 11 - 2 * X ^ 10 + 17 * X ^ 9 - 5 * X ^ 8 - 11 * X ^ 7 + 19 * X ^ 6 + 9 * X ^ 5 - 19 * X ^ 4 + 4 * X ^ 3 + 14 * X ^ 2 - 10 * X + 3) h6
    simp only [t6, t7, f, g, C_ofNat]
    ring
  let p8 : ℤ[X] := p7*g+(6)
  let t8 : ℤ[X] := -2 * X ^ 13 + X ^ 12 + X ^ 11 - 6 * X ^ 10 - 2 * X ^ 9 + 6 * X ^ 8 - 3 * X ^ 7 - 9 * X ^ 6 + 6 * X ^ 5 + 6 * X ^ 4 - 4 * X ^ 3 - X ^ 2 + 5 * X + 5
  have h8 : f ∣ p8-t8 := by
    apply horner_step (q := 3 * X ^ 12 - 3 * X ^ 11 - X ^ 10 + 13 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 + 16 * X ^ 6 + 8 * X ^ 5 - 18 * X ^ 4 + 5 * X ^ 3 + 13 * X ^ 2 - 10 * X + 1) h7
    simp only [t7, t8, f, g, C_ofNat]
    ring
  let p9 : ℤ[X] := p8*g+(4)
  let t9 : ℤ[X] := -X ^ 13 + 2 * X ^ 12 + 2 * X ^ 11 - 3 * X ^ 10 + 4 * X ^ 9 + 10 * X ^ 8 + X ^ 7 - X ^ 6 + 13 * X ^ 5 + 9 * X ^ 4 - X ^ 3 + 3 * X ^ 2 + 7 * X + 5
  have h9 : f ∣ p9-t9 := by
    apply horner_step (q := 2 * X ^ 12 - 3 * X ^ 11 + 9 * X ^ 9 - 7 * X ^ 8 - 6 * X ^ 7 + 13 * X ^ 6 + 2 * X ^ 5 - 16 * X ^ 4 + 5 * X ^ 3 + 10 * X ^ 2 - 10 * X - 1) h8
    simp only [t8, t9, f, g, C_ofNat]
    ring
  let p10 : ℤ[X] := p9*g+(3)
  let t10 : ℤ[X] := 2 * X ^ 12 + 2 * X ^ 11 - X ^ 10 + 6 * X ^ 9 + 9 * X ^ 8 + X ^ 7 + X ^ 6 + 13 * X ^ 5 + 6 * X ^ 4 - 2 * X ^ 3 + 3 * X ^ 2 + 6 * X + 3
  have h10 : f ∣ p10-t10 := by
    apply horner_step (q := X ^ 12 - 3 * X ^ 11 + 6 * X ^ 9 - 10 * X ^ 8 - 5 * X ^ 7 + 11 * X ^ 6 - 5 * X ^ 5 - 15 * X ^ 4 + 6 * X ^ 3 + 7 * X ^ 2 - 11 * X) h9
    simp only [t9, t10, f, g, C_ofNat]
    ring
  let p11 : ℤ[X] := p10*g+(3)
  let t11 : ℤ[X] := X ^ 12 + X ^ 11 - X ^ 10 + 3 * X ^ 9 + 4 * X ^ 8 - X ^ 7 - X ^ 6 + 7 * X ^ 5 + X ^ 4 - 3 * X ^ 3 + 2 * X ^ 2 + 4 * X + 1
  have h11 : f ∣ p11-t11 := by
    apply horner_step (q := -2 * X ^ 11 + 3 * X ^ 9 - 9 * X ^ 8 - 3 * X ^ 7 + 9 * X ^ 6 - 7 * X ^ 5 - 12 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 - 11 * X + 2) h10
    simp only [t10, t11, f, g, C_ofNat]
    ring
  let p12 : ℤ[X] := p11*g+(3)
  let t12 : ℤ[X] := -X ^ 10 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 - X ^ 4 - 2 * X ^ 3 + X ^ 2 + 2 * X
  have h12 : f ∣ p12-t12 := by
    apply horner_step (q := -X ^ 11 + 2 * X ^ 9 - 5 * X ^ 8 - X ^ 7 + 6 * X ^ 6 - 4 * X ^ 5 - 7 * X ^ 4 + 7 * X ^ 3 + 3 * X ^ 2 - 9 * X + 3) h11
    simp only [t11, t12, f, g, C_ofNat]
    ring
  let p13 : ℤ[X] := p12*g+(2)
  let t13 : ℤ[X] := X ^ 5 + X ^ 2 + X
  have h13 : f ∣ p13-t13 := by
    apply horner_step (q := X ^ 9 - X ^ 8 + 3 * X ^ 6 - X ^ 5 - 3 * X ^ 4 + 4 * X ^ 3 + X ^ 2 - 5 * X + 2) h12
    simp only [t12, t13, f, g, C_ofNat]
    ring
  let p14 : ℤ[X] := p13*g+(1)
  let t14 : ℤ[X] := 0
  have h14 : f ∣ p14-t14 := by
    apply horner_step (q := -X ^ 4 + X ^ 3 - 2 * X + 1) h13
    simp only [t13, t14, f, g, C_ofNat]
    ring
  have he : f.comp g = p14 := by
    simp only [f, add_comp, mul_comp, pow_comp, X_comp, one_comp, C_comp, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]
    simp only [C_ofNat]
    ring
  simpa only [he, t14, sub_zero] using h14

private noncomputable def quotient : ℤ[X] := Classical.choose divides_composition
private theorem f_comp_g : f.comp g = f * quotient := Classical.choose_spec divides_composition

private theorem signedF_factor : signedF = (X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1) * f := by
  simp only [signedF, f, C_ofNat]
  ring

private noncomputable def evalAt {R : Type*} [CommRing R] (a : R) (ha : f.eval₂ (Int.castRingHom R) a = 0) :
    AdjoinRoot f →+* R := AdjoinRoot.lift _ _ ha

private theorem evalAt_mk {R : Type*} [CommRing R] (a : R)
    (ha : f.eval₂ (Int.castRingHom R) a = 0) (p : ℤ[X]) :
    evalAt a ha (AdjoinRoot.mk f p) = p.eval₂ (Int.castRingHom R) a := rfl


private theorem f32 : f.eval₂ (Int.castRingHom (ZMod 37)) 32 = 0 := by
  simp [f]
  decide

private theorem f12 : f.eval₂ (Int.castRingHom (ZMod 37)) 12 = 0 := by
  simp [f]
  decide

private theorem f33 : f.eval₂ (Int.castRingHom (ZMod 43)) 33 = 0 := by
  simp [f]
  decide

private theorem g32 : g.eval₂ (Int.castRingHom (ZMod 37)) 32 = 12 := by
  simp [g]
  decide

private theorem g12 : g.eval₂ (Int.castRingHom (ZMod 37)) 12 = 32 := by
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
  X ^ 13 + X ^ 12 + X ^ 11 + C 3 * X ^ 10 + C 5 * X ^ 9 + C 4 * X ^ 8 + C 4 * X ^ 7 + C 6 * X ^ 6 + C 6 * X ^ 5 + C 4 * X ^ 4 + C 3 * X ^ 3 + C 3 * X ^ 2 + C 3 * X + C 2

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

private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem character_power (a b : ZMod 37) (k l : ℤ) :
    (a ^ k * b ^ l) ^ 18 = (a ^ 18) ^ k * (b ^ 18) ^ l := by
  rw [mul_pow]
  simp only [← zpow_natCast]
  rw [zpow_comm a k, zpow_comm b l]

private theorem even_of_neg_one_zpow {k : ℤ} (hk : (-1 : ZMod 37) ^ k = 1) : Even k := by
  by_contra hn
  rw [neg_one_zpow_eq_ite, if_neg hn] at hk
  exact (by decide : (-1 : ZMod 37) ≠ 1) hk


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
  have power_eq_one {r : ZMod 37} (hr : f.eval₂ (Int.castRingHom (ZMod 37)) r = 0) :
      (r ^ k * (g.eval₂ (Int.castRingHom (ZMod 37)) r) ^ l) ^ 18 = 1 := by
    rw [← evalAt_exponents hr]
    rcases hy with e | e
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = 1 from e, map_one, one_pow]
    · rw [show (↑(alphaUnit ^ k * betaUnit ^ l) : AdjoinRoot f) = -1 from e, map_neg, map_one]
      decide
  have pk := power_eq_one f32
  have pl := power_eq_one f12
  rw [g32, character_power, show (32 : ZMod 37) ^ 18 = -1 by decide,
    show (12 : ZMod 37) ^ 18 = 1 by decide, one_zpow, mul_one] at pk
  rw [g12, character_power, show (12 : ZMod 37) ^ 18 = 1 by decide,
    show (32 : ZMod 37) ^ 18 = -1 by decide, one_zpow, one_mul] at pl
  exact ⟨even_of_neg_one_zpow pk, even_of_neg_one_zpow pl⟩

private theorem no_neg_square (z : AdjoinRoot f) : z ^ 2 ≠ -1 := by
  intro hz
  have e := congrArg (evalAt 33 f33) hz
  rw [map_pow, map_neg, map_one] at e
  exact (by decide : ∀ r : ZMod 43, r ^ 2 ≠ -1) _ e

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


private theorem signedF_degree : signedF.natDegree = 18 := by unfold signedF; compute_degree!

private theorem signedF_coeff (i : ℕ) : signedF.coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  by_cases hi : i ≤ 18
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


/-- There are degree-fourteen witnesses for the ratio `1/14` in every polynomial degree at least eighteen. -/
theorem witness (d : ℕ) (hd : 18 ≤ d) :
    ∃ (a b : ℂ) (p q : ℤ[X]), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) ∧
      p.natDegree = d ∧ (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      p.eval₂ (Int.castRingHom ℂ) a = 0 ∧
      q.natDegree = d ∧ (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      q.eval₂ (Int.castRingHom ℂ) b = 0 ∧
      Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) = 14 ∧
      Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) = 14 ∧
      Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) = 14 := by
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
  · change Module.finrank ℚ (adjoin ℚ ({a, g.eval₂ (Int.castRingHom ℂ) a} : Set ℂ)) = 14
    rw [pair_adjoin]
    simpa [f_degree] using degree_of_root f_monic f_irreducible ha

/-- Any lower-bound constant in degree `d ≥ 18` is at most `1/14`. -/
theorem upper_bound (d : ℕ) (hd : 18 ≤ d) (c : ℝ)
    (h : ∀ (a b : ℂ) (p q : ℤ[X]),
      a ≠ 0 → b ≠ 0 → (∀ k l : ℤ, a ^ k = b ^ l → k = 0 ∧ l = 0) →
      p.natDegree = d → (∀ i : ℕ, p.coeff i ∈ ({-1, 0, 1} : Set ℤ)) →
      p.eval₂ (Int.castRingHom ℂ) a = 0 →
      q.natDegree = d → (∀ i : ℕ, q.coeff i ∈ ({-1, 0, 1} : Set ℤ)) →
      q.eval₂ (Int.castRingHom ℂ) b = 0 →
      c * (Module.finrank ℚ (adjoin ℚ ({a} : Set ℂ)) : ℝ) *
        (Module.finrank ℚ (adjoin ℚ ({b} : Set ℂ)) : ℝ) ≤
        (Module.finrank ℚ (adjoin ℚ ({a, b} : Set ℂ)) : ℝ)) : c ≤ 1 / 14 := by
  obtain ⟨a, b, p, q, ha, hb, hind, hp, hpc, hpa, hq, hqc, hqb, hda, hdb, hdab⟩ := witness d hd
  have hc := h a b p q ha hb hind hp hpc hpa hq hqc hqb
  rw [hda, hdb, hdab] at hc
  norm_num at hc ⊢
  linarith

end LittlewoodBoundAtEighteen
