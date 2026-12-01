import Mathlib

/-!
Finite Cauchy-matrix identities for the real-pole step-response proof.
The two moment identities used below come from evaluating a partial-fraction
expansion and its derivative at each positive rate.
-/

namespace OMA.AllPassGram

open Matrix MeasureTheory
open scoped BigOperators

variable {ι : Type*}

/-- The Gram matrix of the exponential vectors. -/
noncomputable def gram (a : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (a i + a j)⁻¹

theorem gram_apply (a : ι → ℝ) (i j : ι) : gram a i j = (a i + a j)⁻¹ := rfl

variable [Fintype ι] [DecidableEq ι]

theorem cauchy_diagonal_identity
    (a b : ι → ℝ) (apos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hrow : ∀ i k, (∑ j, b j / (a i + a j)) = ∑ j, b j / (a k + a j))
    (hdiag : ∀ i, (∑ j, b j / (a i + a j) ^ 2) = (b i)⁻¹) :
    gram a * diagonal b * gram a = diagonal (fun i => (b i)⁻¹) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, gram_apply]
  by_cases hik : i = k
  · subst k
    rw [diagonal_apply_eq, ← hdiag i]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm (a j) (a i), div_eq_mul_inv, pow_two, mul_inv]
    ring
  · rw [diagonal_apply_ne _ hik]
    have hnonzero : a k - a i ≠ 0 := sub_ne_zero.mpr (fun heq => hik (ha heq).symm)
    refine (mul_eq_zero.mp ?_).resolve_left hnonzero
    rw [Finset.mul_sum]
    calc
      _ = ∑ j, (b j / (a i + a j) - b j / (a k + a j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [add_comm (a j) (a k)]
        field_simp [ne_of_gt (add_pos (apos i) (apos j)),
          ne_of_gt (add_pos (apos k) (apos j))]; ring
      _ = 0 := by rw [Finset.sum_sub_distrib, hrow i k, sub_self]

/-- The coordinate matrix of the Hankel operator for a time shift. -/
noncomputable def hankel (a b : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => b i * Real.exp (-a i * t)) * gram a

noncomputable def stepResponse (a b : ι → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ i, b i / a i * Real.exp (-a i * t)

theorem twice_trace_hankel (a b : ι → ℝ) (apos : ∀ i, 0 < a i) (t : ℝ) :
    2 * (hankel a b t).trace = 1 - stepResponse a b t := by
  simp only [Matrix.trace, Matrix.diag, hankel, diagonal_mul, gram_apply,
    stepResponse, sub_sub_cancel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [ne_of_gt (apos i), ne_of_gt (add_pos (apos i) (apos i))]; ring

theorem hankel_zero_involution (a b : ι → ℝ) (hb : ∀ i, b i ≠ 0)
    (h : gram a * diagonal b * gram a = diagonal (fun i => (b i)⁻¹)) :
    (hankel a b 0) ^ 2 = 1 := by
  simp only [hankel, mul_zero, Real.exp_zero, mul_one, pow_two]
  calc
    _ = diagonal b * (gram a * diagonal b * gram a) := by noncomm_ring
    _ = 1 := by rw [h, diagonal_mul_diagonal]; simp [hb, diagonal_one]

/-- Coordinate form of compression to the time tail, using the Cauchy inverse. -/
noncomputable def concentration (a b : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  let D := diagonal b
  let E := diagonal (fun i => Real.exp (-a i * t))
  D * gram a * D * (E * gram a * E)

omit [Fintype ι] [DecidableEq ι] in
theorem gram_transpose (a : ι → ℝ) : (gram a)ᵀ = gram a := by
  ext i j
  simp [gram_apply, add_comm]

theorem hankel_self_adjoint_for_gram (a b : ι → ℝ) (t : ℝ) :
    (hankel a b t)ᵀ * gram a = gram a * hankel a b t := by
  simp [hankel, transpose_mul, diagonal_transpose, gram_transpose, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem exp_product_integral (a b : ℝ) (hab : 0 < a + b) (t : ℝ) :
    (∫ x : ℝ in Set.Ioi t, Real.exp (-a * x) * Real.exp (-b * x)) =
      Real.exp (-a * t) * Real.exp (-b * t) / (a + b) := by
  have harg (x : ℝ) : -a * x + -b * x = -(a + b) * x := by ring
  simp_rw [← Real.exp_add, harg]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hab)]
  rw [div_neg, neg_div, neg_neg]

/-- The entries of the time-tail Gram matrix, obtained by integrating exponentials. -/
theorem tail_gram_entries (a : ι → ℝ) (apos : ∀ i, 0 < a i) (t : ℝ) (i j : ι) :
    let E := diagonal (fun k => Real.exp (-a k * t))
    (E * gram a * E) i j =
      ∫ x : ℝ in Set.Ioi t, Real.exp (-a i * x) * Real.exp (-a j * x) := by
  dsimp only
  rw [mul_diagonal, diagonal_mul, gram_apply, exp_product_integral _ _ (add_pos (apos i) (apos j))]
  rw [div_eq_mul_inv]
  ring

theorem gram_mul_concentration (a b : ι → ℝ) (t : ℝ) (hb : ∀ i, b i ≠ 0)
    (h : gram a * diagonal b * gram a = diagonal (fun i => (b i)⁻¹)) :
    gram a * concentration a b t =
      diagonal (fun i => Real.exp (-a i * t)) * gram a *
        diagonal (fun i => Real.exp (-a i * t)) := by
  let D := diagonal b
  let E := diagonal (fun i => Real.exp (-a i * t))
  let G := gram a
  have hd : diagonal (fun i => (b i)⁻¹) * D = (1 : Matrix ι ι ℝ) := by
    rw [show D = diagonal b by rfl, diagonal_mul_diagonal]
    simp [hb, diagonal_one]
  change G * (D * G * D * (E * G * E)) = E * G * E
  calc
    _ = (G * D * G) * D * (E * G * E) := by noncomm_ring
    _ = _ := by
      change (gram a * diagonal b * gram a) * D * (E * G * E) = E * G * E
      rw [h, hd, one_mul]

theorem hankel_square_conjugacy (a b : ι → ℝ) (t : ℝ) (hb : ∀ i, b i ≠ 0)
    (h : gram a * diagonal b * gram a = diagonal (fun i => (b i)⁻¹)) :
    (hankel a b t) ^ 2 =
      hankel a b 0 * concentration a b t * hankel a b 0 := by
  let D := diagonal b
  let E := diagonal (fun i => Real.exp (-a i * t))
  let G := gram a
  have hDE : D * E = E * D := by simp [D, E, diagonal_mul_diagonal, mul_comm]
  have hDinv : D * diagonal (fun i => (b i)⁻¹) = (1 : Matrix ι ι ℝ) := by
    rw [show D = diagonal b by rfl, diagonal_mul_diagonal]
    simp [hb, diagonal_one]
  have hh : hankel a b t = D * E * G := by
    rw [show D = diagonal b by rfl, show E = diagonal _ by rfl,
      diagonal_mul_diagonal]
    rfl
  have hh0 : hankel a b 0 = D * G := by simp [hankel, D, G]
  rw [hh, hh0]
  change (D * E * G) ^ 2 = (D * G) * (D * G * D * (E * G * E)) * (D * G)
  calc
    (D * E * G) ^ 2 = D * E * G * (D * E) * G := by noncomm_ring
    _ = D * E * G * (E * D) * G := by rw [hDE]
    _ = (D * (G * D * G)) * D * (E * G * E) * (D * G) := by
      change _ = (D * (gram a * diagonal b * gram a)) * D * (E * G * E) * (D * G)
      rw [h, hDinv, one_mul]
      noncomm_ring
    _ = _ := by noncomm_ring

end OMA.AllPassGram
