import Mathlib

-- The cases retain a uniform set of hypotheses for the finite cover argument.
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace SunFive

variable {K : Type*} [Field K] [CharZero K]

structure Admissible (x : Fin 5 → K) : Prop where
  nonzero : ∀ i, x i ≠ 0
  injective : Function.Injective x
  noPairs : ∀ i j k l : Fin 5, [i,j,k,l].Nodup → x i + x j = 0 → x k + x l ≠ 0

theorem obstruction0 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h0 + (-(1 / 2 : K)) * h4 + (-(1 / 2 : K)) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction1 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction2 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction3 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction4 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (2) * h0 + (-1) * h1 + (-1) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction5 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction6 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction7 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction8 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction9 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((2 / 3 : K)) * h0 + ((1 / 3 : K)) * h3 + (-(1 / 3 : K)) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction10 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 3) - (x 4)) = 0 := by
    linear_combination (-(x 2)) * h0 + (2) * h2 + (-(x 2)) * h3 + (2) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  have h6 : ((x 3) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h3 + (-(1 / 2 : K)) * h6
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction11 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 1) - (x 2)) * ((x 1) + (x 2)) = 0 := by
    linear_combination ((x 1) + (x 2)) * h0 + (-1) * h1 + (-1) * h3 + (1) * h4 + (-1) * h5
  by_cases hn0 : ((x 1) - (x 2)) = 0
  ·
    have hzero : x 0 - x 3 = 0 := by
      linear_combination (1) * h0 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))
  have h6 : ((x 1) + (x 2)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 2)) ^ 2 = 0 := by
    linear_combination (-(1 / 2 : K) * (x 2)) * h0 + ((1 / 2 : K)) * h3 + ((1 / 2 : K)) * h5 + ((1 / 2 : K) * (x 2)) * h6
  have h7 : ((x 2)) = 0 := by
    by_contra hn0
    exact (pow_ne_zero 2 hn0) hproduct
  have hzero : x 1 = 0 := by
    linear_combination (1) * h6 + (-1) * h7
  exact ok.nonzero 1 hzero

theorem obstruction12 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 0) - (x 4)) = 0 := by
    linear_combination (1) * h2 + (1) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  have h6 : ((x 0) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 0 - x 4 = 0 := by
    linear_combination (1) * h6
  exact (by decide : (0 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction13 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (4) * h0 + (-2) * h1 + (-1) * h3 + (-3) * h5
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction14 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (-(1 / 2 : K)) * h0 + (1) * h1 + ((3 / 2 : K)) * h2 + (-1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction15 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (-(1 / 2 : K)) * h0 + (1) * h1 + ((3 / 2 : K)) * h2 + (-1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction16 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (2) * h0 + (-1) * h1 + (-1) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction17 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction18 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (4) * h0 + (-2) * h1 + (-1) * h3 + (-3) * h5
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction19 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (-1) * h0 + (1) * h1 + (1) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction20 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (4) * h0 + (-2) * h1 + (-1) * h3 + (-3) * h5
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction21 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction22 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (-1) * h0 + (1) * h1 + (1) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction23 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (2) * h0 + (-1) * h1 + (-1) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction24 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction25 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction26 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 3 : K)) * h0 + ((1 / 3 : K)) * h3 + ((1 / 3 : K)) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction27 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 2) - (x 4)) * ((x 2) + (x 4)) = 0 := by
    linear_combination (3 * (x 2) - 5 * (x 3) - 6 * (x 4)) * h0 + (3) * h1 + (-7) * h2 + (-3 * (x 1) + 4 * (x 2) + 5 * (x 3) + (x 4)) * h3 + (5) * h4 + (3) * h5
  by_cases hn0 : ((x 2) - (x 4)) = 0
  ·
    have hzero : x 0 - x 3 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))
  have h6 : ((x 2) + (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) = 0 := by
    linear_combination ((3 / 14 : K) * (x 3) - (1 / 7 : K) * (x 4)) * h0 + (-(3 / 14 : K) * (x 3) - (1 / 14 : K) * (x 4)) * h3 + ((3 / 14 : K)) * h4 + ((1 / 7 : K)) * h5 + ((4 / 7 : K) * (x 3) - (1 / 14 : K) * (x 4)) * h6
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  have h7 : ((x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h3 + (2) * h6 + (-3) * h7
  exact ok.nonzero 1 hzero

theorem obstruction28 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    linear_combination (-(x 1) * (x 4) - (x 2) * (x 4) + (x 3) * (x 4)) * h0 + (-(x 1) + (x 3) + (x 4)) * h2 + ((x 1) - (x 3) + (x 4)) * h3 + ((x 1) - (x 2) - (x 3)) * h4 + ((x 1)) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h6 : ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) * ((x 3) - (x 4)) = 0 := by
    linear_combination ((x 2) * (x 4) - (x 3) * (x 4)) * h0 + (-(x 3) - (x 4)) * h2 + ((x 3)) * h3 + ((x 3)) * h4 + (-(x 2)) * h5 + (-(x 3) + (x 4)) * h6
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h7 : ((x 3) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (1) * h7
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction29 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((2 / 5 : K)) * h1 + (-(1 / 5 : K)) * h3 + ((4 / 5 : K)) * h4 + (-(3 / 5 : K)) * h5
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction30 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 3) + (x 4)) = 0 := by
    linear_combination (-(9 / 22 : K) * (x 2) + (x 3) + (5 / 11 : K) * (x 4)) * h1 + ((27 / 22 : K)) * h2 + (-(9 / 22 : K) * (x 2) - (17 / 22 : K) * (x 3) + (1 / 22 : K) * (x 4)) * h3 + (-(9 / 22 : K) * (x 2) - (5 / 22 : K) * (x 3) - (1 / 2 : K) * (x 4)) * h4 + (-(21 / 22 : K)) * h5
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h4 + (1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h6 : ((x 3) + (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzeroA : x 3 + x 4 = 0 := by
    linear_combination (1) * h6
  have hzeroB : x 0 + x 2 = 0 := by
    linear_combination (1) * h3 + (1) * h6
  exact ok.noPairs 3 4 0 2 (by decide) hzeroA hzeroB

theorem obstruction31 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 2 - (x 3 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 2 * ((x 3) - (x 4)) = 0 := by
    linear_combination ((7 / 10 : K) * (x 3) + (3 / 5 : K) * (x 4)) * h0 + ((7 / 10 : K) * (x 2) * (x 3) + (3 / 5 : K) * (x 2) * (x 4) - (21 / 10 : K) * (x 3) * (x 4) - (1 / 10 : K) * (x 4) ^ 2) * h1 + (-(7 / 5 : K) * (x 3) - (6 / 5 : K) * (x 4)) * h2 + (-(7 / 10 : K) * (x 1) * (x 3) - (3 / 5 : K) * (x 1) * (x 4) + (7 / 10 : K) * (x 2) * (x 3) + (3 / 5 : K) * (x 2) * (x 4) + (11 / 10 : K) * (x 4) ^ 2) * h3 + ((21 / 10 : K) * (x 3) - (x 4)) * h4 + (-(7 / 5 : K) * (x 3) - (1 / 2 : K) * (x 4)) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h6 : ((x 3) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 2 hn0) hn1) hproduct
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (1) * h6
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction32 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 + x 4 - (x 2 + x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 2) - (x 4)) * ((x 2) + (x 4)) = 0 := by
    linear_combination (-(1 / 2 : K) * (x 2) ^ 2 - (1 / 2 : K) * (x 2) * (x 3) + (1 / 2 : K) * (x 3) * (x 4) + (1 / 2 : K) * (x 4) ^ 2) * h1 + ((1 / 2 : K) * (x 2) + (1 / 2 : K) * (x 3) + (x 4)) * h2 + (-(x 2) - (1 / 2 : K) * (x 3) - (1 / 2 : K) * (x 4)) * h4 + ((1 / 2 : K) * (x 2) ^ 2 - (1 / 2 : K) * (x 4) ^ 2) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  by_cases hn1 : ((x 2) - (x 4)) = 0
  ·
    have hzero : x 1 - x 3 = 0 := by
      linear_combination (1) * h5 + (1) * hn1
    exact (by decide : (1 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))
  have h6 : ((x 2) + (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzeroA : x 2 + x 4 = 0 := by
    linear_combination (1) * h6
  have hzeroB : x 0 + x 1 = 0 := by
    linear_combination (1) * h1 + (1) * h6
  exact ok.noPairs 2 4 0 1 (by decide) hzeroA hzeroB

theorem obstruction33 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 2) - (x 4)) * ((x 2) + (x 4)) = 0 := by
    linear_combination (-(x 1) * (x 4) - (x 2) * (x 4) + (x 4) ^ 2) * h1 + (-(x 1) - 2 * (x 2)) * h2 + ((x 1) + 2 * (x 2)) * h3 + ((x 1) + (x 2) - (x 4)) * h4 + ((x 1) - 2 * (x 4)) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  by_cases hn1 : ((x 2) - (x 4)) = 0
  ·
    have hzero : x 2 - x 4 = 0 := by
      linear_combination (1) * hn1
    exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))
  have h6 : ((x 2) + (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzeroA : x 2 + x 4 = 0 := by
    linear_combination (1) * h6
  have hzeroB : x 0 + x 1 = 0 := by
    linear_combination (1) * h1 + (1) * h6
  exact ok.noPairs 2 4 0 1 (by decide) hzeroA hzeroB

theorem obstruction34 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 2 - (x 3 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 3) = 0)
    (h5 : x 1 * x 4 - (x 2 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    linear_combination ((x 1) + (x 2)) * h0 + (-(x 1) - (x 2)) * h1 + ((x 4)) * h3 + (-(x 2)) * h4 + (-(x 2)) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h6 : ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) * ((x 3) - (x 4)) = 0 := by
    linear_combination (-(x 2)) * h0 + ((x 2)) * h1 + (-(x 3) + (x 4)) * h6
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h7 : ((x 3) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (1) * h7
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction35 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction36 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction37 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (-(1 / 2 : K)) * h0 + ((1 / 2 : K)) * h1 + ((1 / 2 : K)) * h2 + ((1 / 2 : K)) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction38 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction39 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction40 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction41 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 3 : K)) * h2 + ((1 / 3 : K)) * h3 + ((1 / 3 : K)) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction42 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction43 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction44 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction45 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 3) + (x 4)) = 0 := by
    linear_combination (2 * (x 1) + 2 * (x 2) - (x 3) + (x 4)) * h0 + (-4) * h1 + (-2) * h2 + (2 * (x 1) + 2 * (x 2)) * h3 + (-2 * (x 2) + (x 3) - (x 4)) * h4
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 3) + (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 1 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + (-(1 / 2 : K)) * h4 + ((1 / 2 : K)) * h5
  exact ok.nonzero 1 hzero

theorem obstruction46 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 3) ^ 2 + (x 3) * (x 4) + (x 4) ^ 2) = 0 := by
    linear_combination (-(3 / 4 : K) * (x 1) * (x 2) - (9 / 4 : K) * (x 1) * (x 3) + (3 / 2 : K) * (x 1) * (x 4) + (3 / 4 : K) * (x 2) * (x 3) - (9 / 4 : K) * (x 2) * (x 4) - (1 / 2 : K) * (x 3) ^ 2 - 2 * (x 3) * (x 4) + (5 / 2 : K) * (x 4) ^ 2) * h0 + ((3 / 2 : K) * (x 2) + (9 / 2 : K) * (x 3) - 3 * (x 4)) * h1 + (-(3 / 4 : K) * (x 2) - (x 3) + (7 / 4 : K) * (x 4)) * h2 + (-(3 / 4 : K) * (x 1) * (x 2) - (9 / 4 : K) * (x 1) * (x 3) + (3 / 2 : K) * (x 1) * (x 4) + (3 / 4 : K) * (x 2) ^ 2 + (1 / 4 : K) * (x 2) * (x 3) + (1 / 2 : K) * (x 2) * (x 4) + (1 / 2 : K) * (x 3) ^ 2 - (3 / 2 : K) * (x 3) * (x 4) + (x 4) ^ 2) * h3 + ((7 / 2 : K) * (x 3) - (7 / 2 : K) * (x 4)) * h4
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 3) ^ 2 + (x 3) * (x 4) + (x 4) ^ 2) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) ^ 2 = 0 := by
    linear_combination (-(x 1) * (x 2) - (x 1) * (x 3) - 2 * (x 2) * (x 4) - (1 / 3 : K) * (x 3) * (x 4) + (1 / 3 : K) * (x 4) ^ 2) * h0 + (2 * (x 2) + 2 * (x 3)) * h1 + ((4 / 3 : K) * (x 4)) * h2 + (-(x 1) * (x 2) - (x 1) * (x 3) - (1 / 3 : K) * (x 2) * (x 4) - (2 / 3 : K) * (x 3) * (x 4) + (1 / 3 : K) * (x 4) ^ 2) * h3 + ((x 2) + (x 3) - (2 / 3 : K) * (x 4)) * h4 + ((1 / 3 : K) * (x 4)) * h5
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  have h6 : ((x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 (pow_ne_zero 2 hn1)) hproduct
  have hzero : x 4 = 0 := by
    linear_combination (1) * h6
  exact ok.nonzero 4 hzero

theorem obstruction47 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 3) ^ 2 + (x 3) * (x 4) + (x 4) ^ 2) = 0 := by
    linear_combination (3 * (x 1) * (x 2) + (7 / 2 : K) * (x 1) * (x 3) - (1 / 2 : K) * (x 1) * (x 4) + 3 * (x 2) ^ 2 + (7 / 2 : K) * (x 2) * (x 3) + 2 * (x 2) * (x 4) - (x 3) ^ 2 - (5 / 2 : K) * (x 3) * (x 4) + (x 4) ^ 2) * h0 + (-6 * (x 2) - 7 * (x 3) + (x 4)) * h1 + (-2 * (x 3) - 3 * (x 4)) * h2 + (5 * (x 2) + (7 / 2 : K) * (x 3) + (3 / 2 : K) * (x 4)) * h3 + (3 * (x 1) * (x 2) + (7 / 2 : K) * (x 1) * (x 3) - (1 / 2 : K) * (x 1) * (x 4) - 3 * (x 2) ^ 2 - (13 / 2 : K) * (x 2) * (x 3) + (x 2) * (x 4) - (5 / 2 : K) * (x 3) ^ 2 + (x 3) * (x 4) - (x 4) ^ 2) * h4
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 2 = 0 := by
      linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h4 + ((1 / 2 : K)) * hn0
    exact (by decide : (0 : Fin 5) ≠ 2) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 3) ^ 2 + (x 3) * (x 4) + (x 4) ^ 2) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) ^ 2 = 0 := by
    linear_combination ((4 / 3 : K) * (x 1) * (x 2) + (4 / 3 : K) * (x 1) * (x 3) - (2 / 3 : K) * (x 1) * (x 4) + (4 / 3 : K) * (x 2) ^ 2 + (4 / 3 : K) * (x 2) * (x 3) - (x 3) * (x 4) + (1 / 3 : K) * (x 4) ^ 2) * h0 + (-(8 / 3 : K) * (x 2) - (8 / 3 : K) * (x 3) + (4 / 3 : K) * (x 4)) * h1 + (-(4 / 3 : K) * (x 4)) * h2 + ((4 / 3 : K) * (x 2) + (4 / 3 : K) * (x 3)) * h3 + ((4 / 3 : K) * (x 1) * (x 2) + (4 / 3 : K) * (x 1) * (x 3) - (2 / 3 : K) * (x 1) * (x 4) - (4 / 3 : K) * (x 2) ^ 2 - (8 / 3 : K) * (x 2) * (x 3) + (4 / 3 : K) * (x 2) * (x 4) - (4 / 3 : K) * (x 3) ^ 2 + (x 3) * (x 4) - (1 / 3 : K) * (x 4) ^ 2) * h4 + ((1 / 3 : K) * (x 4)) * h5
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  have h6 : ((x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 (pow_ne_zero 2 hn1)) hproduct
  have hzero : x 4 = 0 := by
    linear_combination (1) * h6
  exact ok.nonzero 4 hzero

theorem obstruction48 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 3 * ((x 2) - (x 3)) = 0 := by
    linear_combination (-(1 / 2 : K) * (x 1) * (x 2) * (x 3) + (1 / 2 : K) * (x 1) * (x 2) * (x 4) - (1 / 2 : K) * (x 1) * (x 3) ^ 2 + (3 / 2 : K) * (x 1) * (x 4) ^ 2 - (x 2) * (x 3) * (x 4) + (x 2) * (x 4) ^ 2 + (x 4) ^ 3) * h0 + ((x 2) * (x 3) - (x 2) * (x 4) + (x 3) ^ 2 - (x 3) * (x 4) - 2 * (x 4) ^ 2) * h1 + (-(1 / 2 : K) * (x 1) * (x 3) + (1 / 2 : K) * (x 1) * (x 4) + (1 / 2 : K) * (x 3) ^ 2 - (1 / 2 : K) * (x 4) ^ 2) * h2 + (-(1 / 2 : K) * (x 1) * (x 3) + (3 / 2 : K) * (x 1) * (x 4) - (1 / 2 : K) * (x 2) * (x 3) + (1 / 2 : K) * (x 2) * (x 4) - (x 3) * (x 4) + (x 4) ^ 2) * h3 + (-(1 / 2 : K) * (x 1) * (x 3) + (1 / 2 : K) * (x 1) * (x 4) + (1 / 2 : K) * (x 2) * (x 3) - (1 / 2 : K) * (x 2) * (x 4) + (x 3) ^ 2 - (x 3) * (x 4) - (x 4) ^ 2) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 3)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 3 hn0) hn1) hproduct
  have hzero : x 2 - x 3 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction49 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 3 : K)) * h2 + ((1 / 3 : K)) * h3 + ((1 / 3 : K)) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction50 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 1) + (1 / 2 : K) * (x 4)) = 0 := by
    linear_combination (-(1 / 2 : K) * (x 1)) * h2 + ((1 / 2 : K) * (x 1) + (1 / 2 : K) * (x 4)) * h3 + (-(1 / 2 : K)) * h4
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 1) + (1 / 2 : K) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3) - (1 / 2 : K) * (x 4)) * ((x 3) + (1 / 2 : K) * (x 4)) = 0 := by
    linear_combination (-(1 / 2 : K)) * h0 + (-(1 / 2 : K)) * h1 + ((x 1) - (1 / 2 : K) * (x 3) - (1 / 2 : K) * (x 4)) * h2 + ((1 / 2 : K) * (x 3) - (1 / 2 : K) * (x 4)) * h3 + (1) * h4 + ((x 1) + (x 3) - (3 / 2 : K) * (x 4)) * h5
  by_cases hn0 : ((x 3) - (1 / 2 : K) * (x 4)) = 0
  ·
    have hzero : x 0 = 0 := by
      linear_combination (1) * h3 + (1) * h5 + (-1) * hn0
    exact ok.nonzero 0 hzero
  have h6 : ((x 3) + (1 / 2 : K) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 0 - x 4 = 0 := by
    linear_combination (1) * h3 + (1) * h5 + (-1) * h6
  exact (by decide : (0 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction51 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 + x 4 - (x 1 + x 2) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 2 * ((x 3) - (x 4)) = 0 := by
    linear_combination (2 * (x 4)) * h0 + (-4 * (x 3) + 2 * (x 4)) * h1 + (-2 * (x 1) * (x 4) + (x 4) ^ 2) * h2 + (4 * (x 1) - 2 * (x 4)) * h3 + (-2 * (x 1) * (x 4) + 2 * (x 3) * (x 4) - (x 4) ^ 2) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 3) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 2 hn0) hn1) hproduct
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 2 : K)) * h2 + ((1 / 2 : K)) * h4 + ((1 / 2 : K)) * h5
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction52 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    linear_combination (-2 * (x 1) + (x 2) - (x 3) - (x 4)) * h0 + (2 * (x 1) - (x 2) + (x 3) + (x 4)) * h1 + ((x 2) * (x 3) + (x 4) ^ 2) * h2 + (-(x 2) - (x 4)) * h3 + ((x 3) - (x 4)) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) ^ 2 - (x 3) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 3)) * ((x 4)) * ((x 3) - (x 4)) = 0 := by
    linear_combination (-(x 2)) * h0 + ((x 2)) * h1 + (-(x 3) + (x 4)) * h5
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h6 : ((x 3) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (1) * h6
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction53 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 4)) * ((x 2) - (x 4)) = 0 := by
    linear_combination (-(x 2) - (x 4)) * h0 + (2 * (x 4)) * h1 + ((x 2)) * h2 + ((x 1) * (x 2) - (x 2) ^ 2 - (x 2) * (x 4)) * h3 + (-(x 1) + (x 2)) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 2 - x 4 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction54 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 0 * x 4 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 4)) * ((x 2) - (x 4)) * ((x 2) + (x 4)) = 0 := by
    linear_combination (-(x 4) ^ 2) * h0 + (-(x 2) ^ 2 + (x 3) * (x 4) + (x 4) ^ 2) * h1 + ((x 0) * (x 4)) * h2 + (-(x 0) * (x 2)) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  by_cases hn2 : ((x 2) - (x 4)) = 0
  ·
    have hzero : x 2 - x 4 = 0 := by
      linear_combination (1) * hn2
    exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 2) + (x 4)) = 0 := by
    by_contra hn3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3) hproduct
  have hproduct : ((x 4)) * ((x 1)) ^ 2 = 0 := by
    linear_combination (-(1 / 2 : K) * (x 4)) * h0 + ((1 / 2 : K) * (x 3)) * h1 + (-(1 / 2 : K) * (x 1)) * h3 + ((1 / 2 : K) * (x 1)) * h4 + ((1 / 2 : K) * (x 1) ^ 2) * h5
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * h5 + (-1) * hn0
    exact ok.nonzero 2 hzero
  have h6 : ((x 1)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 (pow_ne_zero 2 hn1)) hproduct
  have hzero : x 1 = 0 := by
    linear_combination (1) * h6
  exact ok.nonzero 1 hzero

theorem obstruction55 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction56 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction57 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction58 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction59 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction60 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction61 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction62 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction63 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction64 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction65 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hproduct : ((x 3) - (x 4)) * ((x 3) + (x 4)) = 0 := by
    linear_combination ((8 / 7 : K) * (x 1) - (11 / 7 : K) * (x 2) + (5 / 7 : K) * (x 3) - (5 / 7 : K) * (x 4)) * h0 + (-(8 / 7 : K)) * h1 + ((11 / 7 : K)) * h2 + (-(5 / 7 : K) * (x 3) + (5 / 7 : K) * (x 4)) * h3 + (-(8 / 7 : K) * (x 1) + (11 / 7 : K) * (x 2) + (17 / 7 : K) * (x 3) + (2 / 7 : K) * (x 4)) * h4
  by_cases hn0 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h5 : ((x 3) + (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 4)) ^ 2 = 0 := by
    linear_combination (-(1 / 16 : K) * (x 2) + (1 / 8 : K) * (x 4)) * h0 + ((1 / 16 : K)) * h2 + (-(1 / 8 : K) * (x 4)) * h3 + ((1 / 16 : K) * (x 2) + (1 / 16 : K) * (x 3) - (1 / 4 : K) * (x 4)) * h4 + (-(1 / 16 : K) * (x 2) - (1 / 16 : K) * (x 3) + (5 / 8 : K) * (x 4)) * h5
  have h6 : ((x 4)) = 0 := by
    by_contra hn0
    exact (pow_ne_zero 2 hn0) hproduct
  have hzero : x 0 = 0 := by
    linear_combination (1) * h0 + (-1) * h4 + (2) * h5 + (-3) * h6
  exact ok.nonzero 0 hzero

theorem obstruction66 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 2 * ((x 2) - 2 * (x 3) + (x 4)) = 0 := by
    linear_combination ((x 1) * (x 2) + 2 * (x 1) * (x 3) + 2 * (x 1) * (x 4) - (x 2) * (x 3) + (x 4) ^ 2) * h0 + (-2 * (x 2) - 4 * (x 3) - 4 * (x 4)) * h1 + ((x 2) + 2 * (x 3) + 3 * (x 4)) * h2 + ((x 1) * (x 2) + 2 * (x 1) * (x 3) + 2 * (x 1) * (x 4) - (x 2) ^ 2 - (x 2) * (x 3) - 3 * (x 2) * (x 4) - (x 4) ^ 2) * h3 + (3 * (x 2) + 2 * (x 3) + 5 * (x 4)) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - 2 * (x 3) + (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 2 hn0) hn1) hproduct
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h3 + ((1 / 2 : K)) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction67 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 2 * ((x 3) - (x 4)) = 0 := by
    linear_combination ((4 / 5 : K) * (x 1) * (x 3) + (3 / 5 : K) * (x 1) * (x 4) - (8 / 5 : K) * (x 2) * (x 3) + (2 / 5 : K) * (x 2) * (x 4) + (8 / 5 : K) * (x 3) ^ 2 - (8 / 5 : K) * (x 3) * (x 4)) * h0 + (-(4 / 5 : K) * (x 3) - (3 / 5 : K) * (x 4)) * h1 + ((8 / 5 : K) * (x 3) - (2 / 5 : K) * (x 4)) * h2 + (-(8 / 5 : K) * (x 3) + (8 / 5 : K) * (x 4)) * h3 + (-(4 / 5 : K) * (x 1) * (x 3) - (3 / 5 : K) * (x 1) * (x 4) + (8 / 5 : K) * (x 2) * (x 3) - (2 / 5 : K) * (x 2) * (x 4) + (8 / 5 : K) * (x 3) ^ 2 + (x 4) ^ 2) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 3) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 2 hn0) hn1) hproduct
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h0 + (-1) * h4 + (1) * h5
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction68 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 4)) * ((x 2) - (x 4)) = 0 := by
    linear_combination (-(x 2) * (x 4)) * h0 + ((x 3) + (x 4)) * h2 + (-(x 2)) * h3 + ((x 3) + (x 4)) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 2 - x 4 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction69 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction70 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 2 * ((x 2) - (x 3)) = 0 := by
    linear_combination ((x 2) + (x 3) - 2 * (x 4)) * h0 + (-(1 / 2 : K) * (x 1) * (x 2) - (1 / 2 : K) * (x 1) * (x 3) + (x 1) * (x 4) - (1 / 2 : K) * (x 2) * (x 3) - (3 / 2 : K) * (x 2) * (x 4) + (x 4) ^ 2) * h1 + (-(1 / 2 : K) * (x 2) - (1 / 2 : K) * (x 3) + 3 * (x 4)) * h2 + (-(1 / 2 : K) * (x 1) * (x 2) - (1 / 2 : K) * (x 1) * (x 3) + (x 1) * (x 4) + (1 / 2 : K) * (x 2) ^ 2 + (x 2) * (x 3) - (3 / 2 : K) * (x 2) * (x 4) - (x 4) ^ 2) * h3 + ((x 2) + (x 4)) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 3)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 2 hn0) hn1) hproduct
  have hzero : x 0 - x 4 = 0 := by
    linear_combination ((1 / 2 : K)) * h1 + ((1 / 2 : K)) * h3 + ((1 / 2 : K)) * h5
  exact (by decide : (0 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction71 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 + x 3 - (x 2 + x 4) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination (1) * h1 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction72 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 4)) ^ 3 * ((x 2) - (x 3)) = 0 := by
    linear_combination (-(x 3) * (x 4) - (x 4) ^ 2) * h0 + (-(x 1) * (x 3) ^ 2 + (x 1) * (x 4) ^ 2 + (x 2) * (x 3) * (x 4) + (x 2) * (x 4) ^ 2 + (x 3) * (x 4) ^ 2) * h1 + ((x 3) ^ 2 - (x 4) ^ 2) * h2 + ((x 1) * (x 3) + (x 1) * (x 4) - (x 2) * (x 3) - (x 2) * (x 4) - (x 4) ^ 2) * h3 + ((x 1) * (x 3) + (x 1) * (x 4) - (x 2) * (x 3) - (x 2) * (x 4) + (x 3) ^ 2 - (x 3) * (x 4) - 2 * (x 4) ^ 2) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 3)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero (pow_ne_zero 3 hn0) hn1) hproduct
  have hzero : x 2 - x 3 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction73 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 4)) * ((x 2) - (x 4)) = 0 := by
    linear_combination (-(x 3) - (x 4)) * h0 + ((x 3) + (x 4)) * h1 + ((x 3)) * h2 + (-(x 2) * (x 3)) * h3 + (-(x 2) + (x 3)) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h5 : ((x 2) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 2 - x 4 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction74 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h3 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h4 : x 1 * x 3 - (x 2 * x 4) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 1) ^ 2 - (x 2) * (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + ((x 3) + (x 4)) * h1 + (-(x 1)) * h3
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 1) ^ 2 - (x 2) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 2)) * ((x 4)) * ((x 1) - (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + ((x 4)) * h1 + ((x 3)) * h2 + (-(x 2)) * h3 + ((x 3)) * h4
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h6 : ((x 1) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 1 - x 4 = 0 := by
    linear_combination (1) * h6
  exact (by decide : (1 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction75 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 + x 4 - (x 1 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h2
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction76 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h0 + (-1) * h1 + (1) * h2
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction77 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 1 - (x 2 + x 4) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hzero : x 3 - x 4 = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction78 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 + x 4 - (x 1 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 2 : K)) * h2 + ((1 / 2 : K)) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction79 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 3) - (x 4)) * ((x 3) + (1 / 3 : K) * (x 4)) = 0 := by
    linear_combination (-(1 / 6 : K) * (x 1) * (x 3) + (1 / 6 : K) * (x 1) * (x 4) - (1 / 2 : K) * (x 3) * (x 4) + (1 / 2 : K) * (x 4) ^ 2) * h0 + ((1 / 3 : K) * (x 3) - (1 / 3 : K) * (x 4)) * h1 + (-(1 / 6 : K) * (x 1) * (x 3) + (1 / 6 : K) * (x 1) * (x 4) - (1 / 6 : K) * (x 2) * (x 4) + (1 / 2 : K) * (x 3) * (x 4) + (1 / 3 : K) * (x 4) ^ 2) * h2 + ((1 / 6 : K) * (x 2) - (5 / 6 : K) * (x 4)) * h3
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  by_cases hn1 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 0 - x 1 = 0 := by
      linear_combination (1) * h2 + (-1) * hn1
    exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))
  have h4 : ((x 3) + (1 / 3 : K) * (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hproduct : ((x 2) - (1 / 3 : K) * (x 4)) * ((x 2) + (1 / 3 : K) * (x 4)) = 0 := by
    linear_combination (-2 * (x 1) - (x 2) - (17 / 3 : K) * (x 4)) * h0 + (4) * h1 + (-2 * (x 1) + (x 2) - (4 / 3 : K) * (x 4)) * h2 + (7) * h3 + (7 * (x 1) - 2 * (x 2) - (13 / 3 : K) * (x 4)) * h4
  by_cases hn0 : ((x 2) - (1 / 3 : K) * (x 4)) = 0
  ·
    have hzeroA : x 2 + x 3 = 0 := by
      linear_combination (1) * h4 + (1) * hn0
    have hzeroB : x 0 + x 1 = 0 := by
      linear_combination (1) * h0 + (1) * h4 + (1) * hn0
    exact ok.noPairs 2 3 0 1 (by decide) hzeroA hzeroB
  have h5 : ((x 2) + (1 / 3 : K) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 2 - x 3 = 0 := by
    linear_combination (-1) * h4 + (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction80 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hproduct : ((x 3)) * ((x 4)) * ((x 3) - (x 4)) * ((x 3) + (x 4)) = 0 := by
    linear_combination (-(1 / 2 : K) * (x 1) * (x 3) ^ 2 + (1 / 2 : K) * (x 1) * (x 4) ^ 2 - (x 3) ^ 2 * (x 4) + (x 4) ^ 3) * h0 + ((x 3) ^ 2 - (x 4) ^ 2) * h1 + (-(1 / 2 : K) * (x 1) * (x 3) + (1 / 2 : K) * (x 1) * (x 4) - (1 / 2 : K) * (x 2) * (x 4) + (1 / 2 : K) * (x 3) * (x 4) + (x 4) ^ 2) * h2 + (-(1 / 2 : K) * (x 1) * (x 3) + (1 / 2 : K) * (x 1) * (x 4) + (1 / 2 : K) * (x 2) * (x 3) + (1 / 2 : K) * (x 3) ^ 2 - (x 3) * (x 4) - (x 4) ^ 2) * h3
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  by_cases hn2 : ((x 3) - (x 4)) = 0
  ·
    have hzero : x 3 - x 4 = 0 := by
      linear_combination (1) * hn2
    exact (by decide : (3 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))
  have h4 : ((x 3) + (x 4)) = 0 := by
    by_contra hn3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3) hproduct
  have hproduct : ((x 4)) * ((x 2) - (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + (1) * h3 + ((x 1) - (x 4)) * h4
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * h4 + (-1) * hn0
    exact ok.nonzero 3 hzero
  have h5 : ((x 2) - (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 2 - x 4 = 0 := by
    linear_combination (1) * h5
  exact (by decide : (2 : Fin 5) ≠ 4) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction81 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 + x 4 - (x 1 + x 3) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 2 : K)) * h2 + ((1 / 2 : K)) * h3
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction82 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hproduct : ((x 3)) * ((x 4)) * ((x 3) - (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + ((x 3)) * h1 + (-(x 1) * (x 3) + (x 3) * (x 4)) * h2 + ((x 1) - (x 3)) * h3
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 3 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h4 : ((x 3) - (x 4)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h2 + (-1) * h4
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction83 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 1 - (x 2 * x 4) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 4) = 0)
    (h3 : x 0 * x 4 - (x 1 * x 3) = 0)
    : False := by
  have hproduct : ((x 4)) * ((x 0) ^ 2 - (x 2) * (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + ((x 3) + (x 4)) * h1 + ((x 0)) * h3
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h4 : ((x 0) ^ 2 - (x 2) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 4)) * ((x 1) ^ 2 - (x 2) * (x 4)) = 0 := by
    linear_combination (-(x 4)) * h0 + ((x 3) + (x 4)) * h1 + (-(x 1)) * h2
  by_cases hn0 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 4 hzero
  have h5 : ((x 1) ^ 2 - (x 2) * (x 4)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hproduct : ((x 2)) * ((x 4)) * ((x 0) - (x 1)) = 0 := by
    linear_combination (-(x 1)) * h0 + ((x 1)) * h1 + ((x 2)) * h3
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 4)) = 0
  ·
    have hzero : x 4 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 4 hzero
  have h6 : ((x 0) - (x 1)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 0 - x 1 = 0 := by
    linear_combination (1) * h6
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction84 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h2 : x 0 + x 3 - (x 1 + x 2) = 0)
    : False := by
  have hzero : x 0 - x 1 = 0 := by
    linear_combination ((1 / 2 : K)) * h1 + ((1 / 2 : K)) * h2
  exact (by decide : (0 : Fin 5) ≠ 1) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction85 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 + x 2 - (x 1 + x 3) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 2) = 0)
    : False := by
  have hzero : x 0 - x 3 = 0 := by
    linear_combination ((1 / 2 : K)) * h0 + ((1 / 2 : K)) * h1
  exact (by decide : (0 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction86 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 + x 1 - (x 2 + x 3) = 0)
    (h1 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 2) + (x 3)) * ((x 1) - (x 3)) = 0 := by
    linear_combination ((x 3)) * h0 + (-1) * h2
  by_cases hn0 : ((x 2) + (x 3)) = 0
  ·
    have hzeroA : x 2 + x 3 = 0 := by
      linear_combination (1) * hn0
    have hzeroB : x 0 + x 1 = 0 := by
      linear_combination (1) * h0 + (1) * hn0
    exact ok.noPairs 2 3 0 1 (by decide) hzeroA hzeroB
  have h3 : ((x 1) - (x 3)) = 0 := by
    by_contra hn1
    exact (mul_ne_zero hn0 hn1) hproduct
  have hzero : x 0 - x 2 = 0 := by
    linear_combination (1) * h0 + (-1) * h3
  exact (by decide : (0 : Fin 5) ≠ 2) (ok.injective (sub_eq_zero.mp hzero))

theorem obstruction87 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : x 0 * x 1 - (x 2 * x 3) = 0)
    (h1 : x 0 * x 2 - (x 1 * x 3) = 0)
    (h2 : x 0 * x 3 - (x 1 * x 2) = 0)
    : False := by
  have hproduct : ((x 2)) * ((x 3)) * ((x 2) - (x 3)) * ((x 2) + (x 3)) = 0 := by
    linear_combination (-(x 2) ^ 2 + (x 3) ^ 2) * h0 + ((x 1) * (x 2)) * h1 + (-(x 1) * (x 3)) * h2
  by_cases hn0 : ((x 2)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 3)) = 0
  ·
    have hzero : x 3 = 0 := by
      linear_combination (1) * hn1
    exact ok.nonzero 3 hzero
  by_cases hn2 : ((x 2) - (x 3)) = 0
  ·
    have hzero : x 2 - x 3 = 0 := by
      linear_combination (1) * hn2
    exact (by decide : (2 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))
  have h3 : ((x 2) + (x 3)) = 0 := by
    by_contra hn3
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3) hproduct
  have hproduct : ((x 3)) * ((x 1) - (x 3)) * ((x 1) + (x 3)) = 0 := by
    linear_combination (-(x 3)) * h0 + ((x 1)) * h2 + ((x 1) ^ 2 - (x 3) ^ 2) * h3
  by_cases hn0 : ((x 3)) = 0
  ·
    have hzero : x 2 = 0 := by
      linear_combination (1) * h3 + (-1) * hn0
    exact ok.nonzero 2 hzero
  by_cases hn1 : ((x 1) - (x 3)) = 0
  ·
    have hzero : x 1 - x 3 = 0 := by
      linear_combination (1) * hn1
    exact (by decide : (1 : Fin 5) ≠ 3) (ok.injective (sub_eq_zero.mp hzero))
  have h4 : ((x 1) + (x 3)) = 0 := by
    by_contra hn2
    exact (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hproduct
  have hzero : x 1 - x 2 = 0 := by
    linear_combination (-1) * h3 + (1) * h4
  exact (by decide : (1 : Fin 5) ≠ 2) (ok.injective (sub_eq_zero.mp hzero))

end SunFive
