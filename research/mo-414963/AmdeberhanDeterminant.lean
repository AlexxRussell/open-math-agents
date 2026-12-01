import Mathlib

/-!
# Amdeberhan's determinant for Stern's triangle

The entries are the three binomial terms and middle-column correction in
Tewodros Amdeberhan's question https://mathoverflow.net/questions/414963.
The proof works in the folded monomial coordinates for the two shear substitutions
studied by Richard Stanley (arXiv:1901.04647) and David Speyer (JIS 25, 2022).
The invariant quadratic gives an integral triangular matrix with diagonal 2, -1, -1
repeating. The final theorem includes the specified twelve-periodic sign.
-/

namespace SternDeterminant

/-- The matrix in Tewodros Amdeberhan's determinant question. -/
def matrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun i j =>
  (Nat.choose i.val j.val : ℤ) +
    (if i.val ≤ j.val then Nat.choose (2 * r - i.val) (j.val - i.val) else 0) +
    Nat.choose (2 * r - i.val) j.val -
    (if j.val = r then Nat.choose (2 * r - i.val) r else 0)

/-- The sign pattern indexed from `r = 1`, with period twelve. -/
def sign (r : ℕ) : ℤ :=
  if r % 12 = 2 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
      r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 9 then -1 else 1

/-- The exact determinant identity in MathOverflow 414963. -/
def proposition : Prop :=
  ∀ r : ℕ, 1 ≤ r → Matrix.det (matrix r) = sign r * 2 ^ ((r + 3) / 3)

/-- Coefficients of the sum of the two shear substitutions before quotienting. -/
def coefficient (n i j : ℕ) : ℤ :=
  (Nat.choose i j : ℤ) + Nat.choose (n - i) (n - j)

/-- Matrix of the induced operator after identifying complementary monomials. -/
def quotientMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun j i =>
  coefficient (2 * r) i.val j.val +
    if j.val < r then coefficient (2 * r) i.val (2 * r - j.val) else 0

theorem matrix_eq_transpose (r : ℕ) : matrix r = (quotientMatrix r).transpose := by
  ext i j
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  have hchoose : (Nat.choose (2 * r - i.val) (2 * r - j.val) : ℤ) =
      if i.val ≤ j.val then Nat.choose (2 * r - i.val) (j.val - i.val) else 0 := by
    split
    · rename_i hij
      rw [show 2 * r - j.val = (2 * r - i.val) - (j.val - i.val) by omega,
        Nat.choose_symm (by omega)]
    · rename_i hij
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  simp only [matrix, Matrix.transpose_apply, quotientMatrix, coefficient]
  rw [hchoose]
  by_cases h : j.val < r
  · have hn : j.val ≠ r := by omega
    rw [if_pos h, if_neg hn, Nat.choose_eq_zero_of_lt (show i.val < 2 * r - j.val by omega),
      show 2 * r - (2 * r - j.val) = j.val by omega]
    simp
  · have he : j.val = r := by omega
    rw [if_neg h, if_pos he, he]
    ring

theorem sign_eq_power (r : ℕ) : sign r = (-1 : ℤ) ^ ((r + 1) / 2 + r - r / 3) := by
  let e := (r + 1) / 2 + r - r / 3
  change sign r = (-1 : ℤ) ^ e
  have hp : e % 2 = (if r % 12 = 2 ∨ r % 12 = 4 ∨ r % 12 = 5 ∨
      r % 12 = 6 ∨ r % 12 = 7 ∨ r % 12 = 9 then 1 else 0) := by
    have hmod : r % 12 < 12 := Nat.mod_lt _ (by decide)
    interval_cases h : r % 12 <;> simp [e] <;> omega
  unfold sign
  split
  · rename_i h
    rw [if_pos h] at hp
    rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_mul]
    norm_num
  · rename_i h
    rw [if_neg h] at hp
    rw [show e = 2 * (e / 2) by omega, pow_mul]
    norm_num

theorem proposition_of_signed_determinant
    (h : ∀ r : ℕ, Matrix.det (quotientMatrix r) =
      (-1 : ℤ) ^ ((r + 1) / 2 + r - r / 3) * 2 ^ (r / 3 + 1)) :
    proposition := by
  intro r _
  rw [matrix_eq_transpose, Matrix.det_transpose, h, sign_eq_power]
  congr 2
  omega

end SternDeterminant

namespace SternDeterminant
open Polynomial Finset

/-- The power sum w^j + z^j after setting the invariant quadratic q equal to 1. -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => -(1 + X)
  | n+2 => -(P (n+1) + X * P (n+1)) - (X * P n + X * (X * P n))

def phase (j : ℕ) : ℤ := if j % 3 = 0 then 2 else -1

private theorem phase_step (n : ℕ) : phase (n+2) = -phase (n+1) - phase n := by
  unfold phase
  split_ifs <;> omega

theorem P_above : ∀ n m : ℕ, n < m → (P n).coeff m = 0
  | 0, m, hm => by exact Polynomial.coeff_C_of_ne_zero hm.ne'
  | 1, m, hm => by simp [P, Polynomial.coeff_one, Polynomial.coeff_X, show m ≠ 0 by omega,
      show 1 ≠ m by omega]
  | n+2, m, hm => by
    obtain ⟨j,rfl⟩ : ∃ j, m = (j+1)+1 := ⟨m-2, by omega⟩
    simp only [P, coeff_sub, coeff_neg, coeff_add, coeff_X_mul]
    rw [P_above (n+1) _ (by omega), P_above (n+1) _ (by omega),
      P_above n _ (by omega), P_above n _ (by omega)]
    norm_num

theorem P_diagonal : ∀ n : ℕ, (P n).coeff n = phase n
  | 0 => by norm_num [P, phase, Polynomial.coeff_C]
  | 1 => by norm_num [P, phase, Polynomial.coeff_one, Polynomial.coeff_X]
  | n+2 => by
    rw [phase_step]
    simp only [P, coeff_sub, coeff_neg, coeff_add, coeff_X_mul]
    rw [P_above (n+1) _ (by omega), P_above n _ (by omega), P_diagonal (n+1), P_diagonal n]
    ring

noncomputable def triangle (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
  fun i j => (P j.val).coeff i.val

theorem det_triangle (r : ℕ) : (triangle r).det = ∏ i ∈ range (r+1), phase i := by
  rw [Matrix.det_of_isUpperTriangular (M := triangle r)]
  · rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => P_diagonal i.val
  · intro i j hij
    exact P_above j.val i.val hij


theorem phase_product (r : ℕ) :
    (∏ i ∈ range (r+1), phase i) = (-1 : ℤ) ^ (r-r/3) * 2^(r/3+1) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r
    · norm_num [phase, Finset.prod_range_succ]
    rcases r with _ | r
    · norm_num [phase, Finset.prod_range_succ]
    rcases r with _ | r
    · norm_num [phase, Finset.prod_range_succ]
    have hprev := ih r (by omega)
    have hp : phase (r+1) * phase (r+2) * phase (r+3) = 2 := by
      unfold phase
      split_ifs <;> norm_num
      all_goals omega
    rw [show r.succ.succ.succ-r.succ.succ.succ/3 = r-r/3+2 by omega,
      show r.succ.succ.succ/3+1 = (r/3+1)+1 by omega]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, hprev]
    rw [pow_add, pow_succ]
    linear_combination ((-1 : ℤ) ^ (r-r/3) * 2 ^ (r/3+1)) * hp

theorem det_triangle_closed (r : ℕ) :
    (triangle r).det = (-1 : ℤ) ^ (r-r/3) * 2^(r/3+1) :=
  (det_triangle r).trans (phase_product r)

end SternDeterminant

namespace SternDeterminant

open Polynomial
open scoped BigOperators Matrix

/-- The two shears applied to `x^(n-i) * y^i`, with `x` set to `1`. -/
noncomputable def shearColumn (n i : ℕ) : ℤ[X] :=
  (1 + X) ^ i + X ^ i * (1 + X) ^ (n - i)

theorem shearColumn_coeff {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (shearColumn n i).coeff j = coefficient n i j := by
  rw [shearColumn, coeff_add, coeff_one_add_X_pow, coeff_X_pow_mul', coefficient]
  congr 1
  split_ifs with hij
  · rw [coeff_one_add_X_pow, show n - j = (n - i) - (j - i) by omega,
      Nat.choose_symm (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Identify the two complementary indices, using the smaller representative. -/
def foldIndex (r : ℕ) (i : Fin (2 * r + 1)) : Fin (r + 1) :=
  ⟨min i.val (2 * r - i.val), by
    have hi := i.isLt
    by_cases h : i.val ≤ r
    · exact lt_of_le_of_lt ((min_le_left _ _).trans h) (Nat.lt_succ_self _)
    · exact lt_of_le_of_lt ((min_le_right _ _).trans (by omega)) (Nat.lt_succ_self _)⟩

/-- Add the two complementary coefficients, counting the central coefficient once. -/
noncomputable def foldCoeff (r : ℕ) (j : Fin (r + 1)) : ℤ[X] →ₗ[ℤ] ℤ :=
  lcoeff ℤ j.val + if j.val < r then lcoeff ℤ (2 * r - j.val) else 0

theorem foldCoeff_apply (r : ℕ) (j : Fin (r + 1)) (p : ℤ[X]) :
    foldCoeff r j p = p.coeff j.val + if j.val < r then p.coeff (2 * r - j.val) else 0 := by
  by_cases h : j.val < r <;> simp [foldCoeff, h]

private theorem reverse_coefficient {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    coefficient n (n - i) j = coefficient n i (n - j) := by
  rw [coefficient, coefficient, show n - (n - i) = i by omega,
    show n - (n - j) = j by omega, add_comm]

theorem fold_shearColumn (r : ℕ) (i : Fin (2 * r + 1)) (j : Fin (r + 1)) :
    foldCoeff r j (shearColumn (2 * r) i.val) = quotientMatrix r j (foldIndex r i) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [foldCoeff_apply, shearColumn_coeff (by omega) (by omega)]
  by_cases hjr : j.val < r
  · rw [if_pos hjr, shearColumn_coeff (by omega) (by omega)]
    unfold quotientMatrix
    rw [if_pos hjr]
    by_cases hir : i.val ≤ r
    · have h := Nat.min_eq_left (show i.val ≤ 2 * r - i.val by omega)
      simp only [foldIndex, h]
    · have h := Nat.min_eq_right (show 2 * r - i.val ≤ i.val by omega)
      simp only [foldIndex, h]
      rw [reverse_coefficient (by omega) (by omega), reverse_coefficient (by omega) (by omega),
        show 2 * r - (2 * r - j.val) = j.val by omega, add_comm]
  · rw [if_neg hjr, add_zero]
    unfold quotientMatrix
    rw [if_neg hjr, add_zero]
    by_cases hir : i.val ≤ r
    · have h := Nat.min_eq_left (show i.val ≤ 2 * r - i.val by omega)
      simp only [foldIndex, h]
    · have h := Nat.min_eq_right (show 2 * r - i.val ≤ i.val by omega)
      simp only [foldIndex, h]
      rw [reverse_coefficient (by omega) (by omega), show 2 * r - j.val = j.val by omega]

/-- Coefficients of a homogeneous binary form expressed in the two variables `x`, `y`. -/
noncomputable def substitute (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (x y : ℤ[X]) : ℤ[X] :=
  ∑ i, C (a i) * x ^ (2 * r - i.val) * y ^ i.val

/-- The coefficient-vector quotient identifies the complementary monomials. -/
def foldVector (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (j : Fin (r + 1)) : ℤ :=
  ∑ i, if foldIndex r i = j then a i else 0

/-- The actual polynomial action of the shears descends to the explicit binomial matrix. -/
theorem quotientMatrix_mulVec (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (j : Fin (r + 1)) :
    foldCoeff r j (substitute r a 1 (1 + X) + substitute r a (1 + X) X) =
      (quotientMatrix r *ᵥ foldVector r a) j := by
  have hsum : substitute r a 1 (1 + X) + substitute r a (1 + X) X =
      ∑ i, a i • shearColumn (2 * r) i.val := by
    rw [substitute, substitute, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← C_mul', shearColumn, one_pow]
    ring
  rw [hsum, map_sum, Matrix.mulVec_apply_eq_sum]
  simp only [LinearMap.map_smul, smul_eq_mul, fold_shearColumn, foldVector, Finset.mul_sum,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_comm]


/-- Reverse the homogeneous monomial index. -/
def complement (r : ℕ) (i : Fin (2 * r + 1)) : Fin (2 * r + 1) :=
  ⟨2 * r - i.val, by omega⟩

theorem complement_complement (r : ℕ) (i : Fin (2 * r + 1)) :
    complement r (complement r i) = i := by
  apply Fin.ext
  change 2 * r - (2 * r - i.val) = i.val
  have hi := i.isLt
  omega

/-- Include a low index as a full-degree monomial index. -/
def lowIndex (r : ℕ) (j : Fin (r + 1)) : Fin (2 * r + 1) :=
  ⟨j.val, by have hj := j.isLt; omega⟩

private theorem foldIndex_eq_iff (r : ℕ) (i : Fin (2 * r + 1)) (j : Fin (r + 1)) :
    foldIndex r i = j ↔ i = lowIndex r j ∨ (j.val < r ∧ i = complement r (lowIndex r j)) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.ext_iff, foldIndex, lowIndex, complement]
  by_cases hir : i.val ≤ r
  · rw [Nat.min_eq_left (show i.val ≤ 2 * r - i.val by omega)]
    omega
  · rw [Nat.min_eq_right (show 2 * r - i.val ≤ i.val by omega)]
    omega

theorem foldVector_apply (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (j : Fin (r + 1)) :
    foldVector r a j = a (lowIndex r j) +
      if j.val < r then a (complement r (lowIndex r j)) else 0 := by
  have hne (hj : j.val < r) : lowIndex r j ≠ complement r (lowIndex r j) := by
    simp only [ne_eq, Fin.ext_iff, lowIndex, complement]
    omega
  unfold foldVector
  by_cases hj : j.val < r
  · rw [if_pos hj]
    calc
      _ = (∑ i, if i = lowIndex r j then a i else 0) +
          (∑ i, if i = complement r (lowIndex r j) then a i else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [foldIndex_eq_iff]
        by_cases h : i = lowIndex r j
        · simp [h, hne hj]
        · simp [h, hj]
      _ = _ := by simp
  · simp [hj, foldIndex_eq_iff]

/-- The signed swap changes the signs of odd-indexed coefficients and reverses their order. -/
def signedReverseVector (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (i : Fin (2 * r + 1)) : ℤ :=
  (-1 : ℤ) ^ i.val * a (complement r i)

private theorem complement_sign (r : ℕ) (i : Fin (2 * r + 1)) :
    (-1 : ℤ) ^ (complement r i).val = (-1 : ℤ) ^ i.val := by
  rw [neg_one_pow_eq_pow_mod_two (complement r i).val, neg_one_pow_eq_pow_mod_two i.val]
  congr 1
  have hi := i.isLt
  change (2 * r - i.val) % 2 = i.val % 2
  omega

/-- On the quotient, the signed swap is diagonal. -/
def signMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  Matrix.diagonal fun j => (-1 : ℤ) ^ j.val

theorem foldVector_signedReverse (r : ℕ) (a : Fin (2 * r + 1) → ℤ) (j : Fin (r + 1)) :
    foldVector r (signedReverseVector r a) j = (signMatrix r *ᵥ foldVector r a) j := by
  rw [signMatrix, Matrix.mulVec_diagonal, foldVector_apply, foldVector_apply]
  simp only [signedReverseVector, complement_sign, complement_complement]
  change (-1 : ℤ) ^ j.val * a (complement r (lowIndex r j)) +
      (if j.val < r then (-1 : ℤ) ^ j.val * a (lowIndex r j) else 0) = _
  by_cases hj : j.val < r
  · rw [if_pos hj, if_pos hj]
    ring
  · have hcompl : complement r (lowIndex r j) = lowIndex r j := by
      apply Fin.ext
      have h := j.isLt
      change 2 * r - j.val = j.val
      omega
    simp [hj, hcompl]

theorem substitute_signedReverse (r : ℕ) (a : Fin (2*r+1) → ℤ) (x y : ℤ[X]) :
    substitute r (signedReverseVector r a) x y = substitute r a y (-x) := by
  let e : Fin (2*r+1) ≃ Fin (2*r+1) :=
    ⟨complement r, complement r, complement_complement r, complement_complement r⟩
  unfold substitute
  apply Fintype.sum_equiv e
  intro i
  have hi := i.isLt
  have hcomp : 2 * r - (complement r i).val = i.val := by
    change 2 * r - (2 * r - i.val) = i.val
    omega
  change C (signedReverseVector r a i) * x ^ (2*r-i.val) * y ^ i.val =
    C (a (complement r i)) * y ^ (2*r-(complement r i).val) * (-x) ^ (complement r i).val
  rw [signedReverseVector, hcomp, show -x = (-1 : ℤ[X]) * x by simp, mul_pow]
  simp only [Polynomial.C_mul, map_pow, map_neg, map_one]
  have hpow : (-1 : ℤ[X]) ^ (complement r i).val = (-1 : ℤ[X]) ^ i.val := by
    simpa using congrArg (Polynomial.C : ℤ →+* ℤ[X]) (complement_sign r i)
  rw [hpow]
  change (-1 : ℤ[X]) ^ i.val * C (a (complement r i)) * x ^ (2*r-i.val) * y ^ i.val =
    C (a (complement r i)) * y ^ i.val * ((-1) ^ i.val * x ^ (2*r-i.val))
  ring

/-- Applying the signed reversal and then the shears gives the two cyclic substitutions. -/
theorem quotientMatrix_sign_mulVec (r : ℕ) (a : Fin (2*r+1) → ℤ) (j : Fin (r+1)) :
    foldCoeff r j (substitute r a (1 + X) (-1) + substitute r a X (-(1 + X))) =
      ((quotientMatrix r * signMatrix r) *ᵥ foldVector r a) j := by
  have h := quotientMatrix_mulVec r (signedReverseVector r a) j
  have hsign : foldVector r (signedReverseVector r a) = signMatrix r *ᵥ foldVector r a :=
    funext (foldVector_signedReverse r a)
  rw [substitute_signedReverse, substitute_signedReverse, hsign, Matrix.mulVec_mulVec] at h
  exact h


end SternDeterminant

namespace SternDeterminant

open Polynomial
open scoped BigOperators Matrix

/-- The invariant quadratic, dehomogenized at `x = 1`. -/
noncomputable def ambientQuadratic : ℤ[X] := 1 + X + X ^ 2

/-- The dehomogenized symmetric basis, indexed by the power of `xy`. -/
noncomputable def coordinateBasis (r j : ℕ) : ℤ[X] := ambientQuadratic ^ (r - j) * X ^ j

theorem evaluation_homogenize (n : ℕ) (p x y : ℤ[X]) :
    (∑ i : Fin (n+1), C (p.coeff i.val) * x ^ (n-i.val) * y ^ i.val) =
      MvPolynomial.aeval ![y, x] (p.homogenize n) := by
  rw [homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · simp
    ring
  · simp

theorem substitute_coeffs (r : ℕ) (p x y : ℤ[X]) :
    substitute r (fun i => p.coeff i.val) x y =
      MvPolynomial.aeval ![y, x] (p.homogenize (2*r)) :=
  evaluation_homogenize (2*r) p x y

private theorem homogenize_coordinateBasis (r j : ℕ) (hj : j ≤ r) :
    (coordinateBasis r j).homogenize (2*r) =
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)^2 +
        MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 0^2)^(r-j) *
        (MvPolynomial.X 1 * MvPolynomial.X 0)^j := by
  have hx := MvPolynomial.isHomogeneous_X (R := ℤ) (1 : Fin 2)
  have hy := MvPolynomial.isHomogeneous_X (R := ℤ) (0 : Fin 2)
  have hq : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)^2 +
      MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 0^2).IsHomogeneous 2 :=
    ((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)
  apply homogenize_eq_of_isHomogeneous
  · convert (hq.pow (r-j)).mul ((hx.mul hy).pow j) using 1; omega
  · simp [coordinateBasis, ambientQuadratic]

theorem substitute_coordinateBasis (r j : ℕ) (hj : j ≤ r) (x y : ℤ[X]) :
    substitute r (fun i => (coordinateBasis r j).coeff i.val) x y =
      (x^2 + x*y + y^2)^(r-j) * (x*y)^j := by
  rw [substitute_coeffs, homogenize_coordinateBasis r j hj]
  simp

theorem foldVector_coeffs (r : ℕ) (p : ℤ[X]) (j : Fin (r+1)) :
    foldVector r (fun i => p.coeff i.val) j = foldCoeff r j p := by
  rw [foldVector_apply, foldCoeff_apply]
  rfl

/-- The two cyclic substitutions fix `q` and send `xy` to `-(1+X)` and `-X*(1+X)`. -/
theorem quotientMatrix_sign_coordinateBasis (r : ℕ) (j k : Fin (r+1)) :
    ((quotientMatrix r * signMatrix r) *ᵥ (fun i =>
      foldCoeff r i (coordinateBasis r j.val))) k =
      foldCoeff r k (ambientQuadratic ^ (r-j.val) *
        ((-(1+X) : ℤ[X]) ^ j.val + (-X*(1+X)) ^ j.val)) := by
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  have h := quotientMatrix_sign_mulVec r (fun i => (coordinateBasis r j.val).coeff i.val) k
  have hv : foldVector r (fun i => (coordinateBasis r j.val).coeff i.val) =
      fun i => foldCoeff r i (coordinateBasis r j.val) :=
    funext (foldVector_coeffs r (coordinateBasis r j.val))
  rw [substitute_coordinateBasis r j.val hj, substitute_coordinateBasis r j.val hj, hv] at h
  rw [← h]
  have hq : ((1 + X)^2 + (1 + X) * (-1) + (-1)^2 : ℤ[X]) = ambientQuadratic := by
    unfold ambientQuadratic
    ring
  have hq' : (X^2 + X * (-(1+X)) + (-(1+X))^2 : ℤ[X]) = ambientQuadratic := by
    unfold ambientQuadratic
    ring
  rw [hq, hq', mul_neg_one, ← mul_add]
  congr 2
  rw [neg_mul, mul_neg]


end SternDeterminant

namespace SternDeterminant

open Polynomial
open scoped BigOperators Matrix

private theorem linear_natDegree : (1 + X : ℤ[X]).natDegree = 1 := by
  rw [add_comm, ← C_1]
  exact natDegree_X_add_C 1

private theorem quadratic_natDegree : ambientQuadratic.natDegree = 2 := by
  have hpow : ((X : ℤ[X]) ^ 2).natDegree = 2 := natDegree_X_pow 2
  have h : (1 + X : ℤ[X]).natDegree < ((X : ℤ[X]) ^ 2).natDegree := by
    rw [linear_natDegree, hpow]
    omega
  rw [ambientQuadratic, add_comm, natDegree_add_eq_left_of_natDegree_lt h, hpow]

private theorem quadratic_monic : ambientQuadratic.Monic := by
  have h : (1 + X : ℤ[X]).degree < 2 := by
    exact lt_of_le_of_lt degree_le_natDegree (by rw [linear_natDegree]; decide)
  unfold ambientQuadratic
  rw [add_comm]
  exact monic_X_pow_add h

private theorem basis_monic (r j : ℕ) : (coordinateBasis r j).Monic :=
  (quadratic_monic.pow _).mul (monic_X_pow _)

private theorem basis_natDegree (r j : ℕ) (hj : j ≤ r) :
    (coordinateBasis r j).natDegree = 2 * r - j := by
  rw [coordinateBasis, natDegree_mul (pow_ne_zero _ quadratic_monic.ne_zero)
    (monic_X_pow j).ne_zero, natDegree_pow, quadratic_natDegree, natDegree_X_pow]
  omega

private theorem basis_coeff_below (r j i : ℕ) (hij : i < j) :
    (coordinateBasis r j).coeff i = 0 := by
  rw [coordinateBasis, coeff_mul_X_pow', if_neg (by omega)]

private theorem basis_coeff_low (r j : ℕ) : (coordinateBasis r j).coeff j = 1 := by
  rw [coordinateBasis, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_pow]
  simp [ambientQuadratic]

private theorem basis_coeff_high (r j : ℕ) (hj : j ≤ r) :
    (coordinateBasis r j).coeff (2 * r - j) = 1 := by
  rw [← basis_natDegree r j hj]
  exact (basis_monic r j).coeff_natDegree

/-- The columns are the folded coefficients of the quadratic basis. -/
noncomputable def coordinateMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  fun i j => foldCoeff r i (coordinateBasis r j.val)

theorem coordinateMatrix_zero_of_lt {r : ℕ} {i j : Fin (r + 1)} (hij : i < j) :
    coordinateMatrix r i j = 0 := by
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  have hij' : i.val < j.val := hij
  have hi : i.val < r := by omega
  rw [coordinateMatrix, foldCoeff_apply, if_pos hi, basis_coeff_below r j.val i.val hij',
    coeff_eq_zero_of_natDegree_lt (by rw [basis_natDegree r j.val hj]; omega), add_zero]

theorem coordinateMatrix_diag (r : ℕ) (j : Fin (r + 1)) :
    coordinateMatrix r j j = if j.val < r then 2 else 1 := by
  have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
  rw [coordinateMatrix, foldCoeff_apply, basis_coeff_low, basis_coeff_high r j.val hj]
  split <;> decide

theorem coordinateMatrix_det_ne_zero (r : ℕ) : (coordinateMatrix r).det ≠ 0 := by
  have htri : (coordinateMatrix r).IsLowerTriangular := by
    intro i j hij
    exact coordinateMatrix_zero_of_lt hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [coordinateMatrix_diag]; split <;> decide


end SternDeterminant

namespace SternDeterminant

open Finset Polynomial

private def homogenize {R : Type*} [CommRing R] (q v : R) (r : ℕ) (f : ℤ[X]) : R :=
  ∑ i ∈ range (r + 1), (f.coeff i : R) * q ^ (r - i) * v ^ i

private theorem homogenize_add {R : Type*} [CommRing R] (q v : R) (r : ℕ) (f g : ℤ[X]) :
    homogenize q v r (f + g) = homogenize q v r f + homogenize q v r g := by
  simp [homogenize, add_mul, sum_add_distrib]

private theorem homogenize_neg {R : Type*} [CommRing R] (q v : R) (r : ℕ) (f : ℤ[X]) :
    homogenize q v r (-f) = -homogenize q v r f := by
  simp [homogenize, sum_neg_distrib]

private theorem homogenize_sub {R : Type*} [CommRing R] (q v : R) (r : ℕ) (f g : ℤ[X]) :
    homogenize q v r (f - g) = homogenize q v r f - homogenize q v r g := by
  simp only [sub_eq_add_neg, homogenize_add, homogenize_neg]

private theorem homogenize_more {R : Type*} [CommRing R] (q v : R) {n : ℕ} {f : ℤ[X]}
    (h : f.coeff (n + 1) = 0) : homogenize q v (n + 1) f = q * homogenize q v n f := by
  unfold homogenize
  rw [sum_range_succ, h]
  simp only [Int.cast_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
  ring

private theorem homogenize_X {R : Type*} [CommRing R] (q v : R) (n : ℕ) (f : ℤ[X]) :
    homogenize q v (n + 1) (X * f) = v * homogenize q v n f := by
  unfold homogenize
  rw [sum_range_succ', coeff_X_mul_zero]
  simp only [Int.cast_zero, zero_mul, add_zero, mul_sum, coeff_X_mul]
  apply sum_congr rfl
  intro i hi
  rw [show n + 1 - (i + 1) = n - i by omega, pow_succ]
  ring

private theorem homogenize_extend {R : Type*} [CommRing R] (q v : R) {f : ℤ[X]} {j r : ℕ}
    (hj : j ≤ r) (hf : ∀ i, j < i → f.coeff i = 0) :
    homogenize q v r f = q ^ (r - j) * homogenize q v j f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j + (d + 1) = (j + d) + 1 by omega, homogenize_more q v (hf _ (by omega)),
      ih (by omega)]
    rw [show (j + d + 1) - j = d + 1 by omega, show j + d - j = d by omega, pow_succ]
    ring

private theorem homogenize_P {R : Type*} [CommRing R] (q v w z : R)
    (hadd : w + z = -(q + v)) (hmul : w * z = v * (q + v)) :
    ∀ j, homogenize q v j (P j) = w ^ j + z ^ j
  | 0 => by norm_num [homogenize, P]
  | 1 => by
    norm_num [homogenize, P, sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
    linear_combination -hadd
  | n + 2 => by
    rw [P, homogenize_sub, homogenize_neg, homogenize_add, homogenize_add,
      homogenize_more q v (P_above (n + 1) _ (by omega)), homogenize_X, homogenize_X,
      homogenize_more q v (P_above n _ (by omega)), homogenize_X, homogenize_X,
      homogenize_P q v w z hadd hmul (n + 1), homogenize_P q v w z hadd hmul n]
    calc
      _ = (w + z) * (w ^ (n + 1) + z ^ (n + 1)) - (w * z) * (w ^ n + z ^ n) := by
        rw [hadd, hmul]
        ring
      _ = w ^ (n + 2) + z ^ (n + 2) := by
        simp only [pow_succ]
        ring

theorem stern_action_identity {R : Type*} [CommRing R] (x y : R) (r j : ℕ) (hj : j ≤ r) :
    let q := x ^ 2 + x * y + y ^ 2
    let v := x * y
    let w := -y * (x + y)
    let z := -x * (x + y)
    q ^ (r - j) * (w ^ j + z ^ j) =
      ∑ i ∈ range (r + 1), ((P j).coeff i : R) * q ^ (r - i) * v ^ i := by
  let q := x ^ 2 + x * y + y ^ 2
  let v := x * y
  let w := -y * (x + y)
  let z := -x * (x + y)
  change q ^ (r - j) * (w ^ j + z ^ j) = homogenize q v r (P j)
  have hadd : w + z = -(q + v) := by dsimp [q, v, w, z]; ring
  have hmul : w * z = v * (q + v) := by dsimp [q, v, w, z]; ring
  rw [← homogenize_P q v w z hadd hmul j]
  exact (homogenize_extend q v hj (P_above j)).symm

end SternDeterminant

namespace SternDeterminant
open Finset Matrix

/-- In the monomial quotient the signed swap has a negative entry at each odd index. -/
theorem det_signMatrix (r : ℕ) : (signMatrix r).det = (-1 : ℤ)^((r+1)/2) := by
  rw [signMatrix, Matrix.det_diagonal, Fin.prod_univ_eq_prod_range]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r
    · norm_num [prod_range_succ]
    rcases r with _ | r
    · norm_num [prod_range_succ]
    have hprev := ih r (by omega)
    rw [prod_range_succ, prod_range_succ, hprev,
      show (r.succ.succ+1)/2 = (r+1)/2+1 by omega, pow_succ]
    have hpair : (-1 : ℤ)^(r+1) * (-1)^(r+2) = -1 := by
      rw [← pow_add, show r+1+(r+2) = 2*(r+1)+1 by omega, pow_add, pow_mul]
      norm_num
    linear_combination (-1 : ℤ)^((r+1)/2) * hpair

/-- Determinants can be compared over the integers even when the change of columns is non-unimodular. -/
theorem determinant_of_intertwiner (r : ℕ) (K : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (hK : K.det ≠ 0) (h : (quotientMatrix r * signMatrix r) * K = K * triangle r) :
    (quotientMatrix r).det = (-1 : ℤ)^((r+1)/2 + r-r/3) * 2^(r/3+1) := by
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_mul] at hd
  have hqs : (quotientMatrix r).det * (signMatrix r).det = (triangle r).det :=
    mul_right_cancel₀ hK (hd.trans (mul_comm _ _))
  rw [det_signMatrix, det_triangle_closed] at hqs
  let e := (r+1)/2
  let d := r-r/3
  have hu : ((-1 : ℤ)^e) * ((-1 : ℤ)^e) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show (r+1)/2+r-r/3 = e+d by dsimp [e,d]; omega, pow_add]
  calc
    (quotientMatrix r).det = ((quotientMatrix r).det * (-1 : ℤ)^e) * (-1 : ℤ)^e := by
      rw [mul_assoc, hu, mul_one]
    _ = _ := by rw [hqs]; dsimp [d]; ring

end SternDeterminant

namespace SternDeterminant
open Polynomial Matrix Finset

private theorem action_on_column (r : ℕ) (j : Fin (r+1)) :
    ambientQuadratic^(r-j.val) *
      ((-(1+X) : ℤ[X])^j.val + (-X*(1+X))^j.val) =
    ∑ i : Fin (r+1), ((P j.val).coeff i.val) • coordinateBasis r i.val := by
  have h := stern_action_identity (R := ℤ[X]) X 1 r j.val (Nat.le_of_lt_succ j.isLt)
  dsimp only at h
  have hq : (X^2 + X*1 + 1^2 : ℤ[X]) = ambientQuadratic := by
    unfold ambientQuadratic
    ring
  rw [hq] at h
  simp only [mul_one, neg_one_mul, add_comm X 1] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul', coordinateBasis]
  rw [← Polynomial.C_eq_intCast ((P j.val).coeff i.val), Int.cast_id, mul_assoc]

theorem matrix_intertwining (r : ℕ) :
    (quotientMatrix r * signMatrix r) * coordinateMatrix r = coordinateMatrix r * triangle r := by
  ext k j
  have h := quotientMatrix_sign_coordinateBasis r j k
  rw [action_on_column, map_sum] at h
  change ((quotientMatrix r * signMatrix r) *ᵥ (fun i => foldCoeff r i (coordinateBasis r j.val))) k = _
  rw [h, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- Amdeberhan's determinant identity for every positive matrix parameter r. -/
theorem amdeberhan : proposition := by
  apply proposition_of_signed_determinant
  intro r
  exact determinant_of_intertwiner r (coordinateMatrix r) (coordinateMatrix_det_ne_zero r)
    (matrix_intertwining r)

end SternDeterminant

namespace SternDeterminant

open Polynomial
open scoped Matrix

private abbrev Form := MvPolynomial (Fin 2) ℤ

/-- The first signed shear, with indeterminates ordered as y, x. -/
private noncomputable def cyclic : Form →ₐ[ℤ] Form :=
  MvPolynomial.aeval ![-MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]

private noncomputable def dehom : Form →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval ![X, 1]

private noncomputable def cycleSum (p : Form) : Form := cyclic p + cyclic (cyclic p)

private theorem cyclic_homogeneous {n : ℕ} {p : Form} (hp : p.IsHomogeneous n) :
    (cyclic p).IsHomogeneous n := by
  have hx := MvPolynomial.isHomogeneous_X (R := ℤ) (0 : Fin 2)
  have hy := MvPolynomial.isHomogeneous_X (R := ℤ) (1 : Fin 2)
  let f : Fin 2 → Form := ![-MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
  have hf (i : Fin 2) : (f i).IsHomogeneous 1 := by
    fin_cases i
    · simpa [f] using hy.neg
    · simpa [f] using hx.add hy
  simpa only [cyclic, f, one_mul] using hp.aeval f hf

private theorem cycleSum_homogeneous {n : ℕ} {p : Form} (hp : p.IsHomogeneous n) :
    (cycleSum p).IsHomogeneous n :=
  (cyclic_homogeneous hp).add (cyclic_homogeneous (cyclic_homogeneous hp))

private theorem dehom_cyclic (p : Form) :
    dehom (cyclic p) = MvPolynomial.aeval ![-1, 1 + X] p := by
  let f : Fin 2 → Form := ![-MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
  have hf : (fun i => dehom (f i)) = ![-1, 1+X] := by
    funext i
    fin_cases i <;> simp [dehom, f, add_comm]
  change dehom (MvPolynomial.aeval f p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact congrArg (fun g : Fin 2 → ℤ[X] => MvPolynomial.aeval g p) hf

private theorem dehom_cyclic_twice (p : Form) :
    dehom (cyclic (cyclic p)) = MvPolynomial.aeval ![-(1 + X), X] p := by
  rw [dehom_cyclic]
  let f : Fin 2 → Form := ![-MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]
  let t : Form →ₐ[ℤ] ℤ[X] := MvPolynomial.aeval ![-1, 1 + X]
  change t (MvPolynomial.aeval f p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun i => t (f i)) = ![-(1+X), X] := by
    funext i
    fin_cases i <;> simp [t, f]
  exact congrArg (fun g : Fin 2 → ℤ[X] => MvPolynomial.aeval g p) hf

private noncomputable def folded (r : ℕ) (p : Form) (i : Fin (r+1)) : ℤ :=
  foldCoeff r i (dehom p)

private theorem folded_action (r : ℕ) (p : Form) (hp : p.IsHomogeneous (2*r)) :
    (quotientMatrix r * signMatrix r) *ᵥ folded r p = folded r (cycleSum p) := by
  funext j
  have h := quotientMatrix_sign_mulVec r (fun i => (dehom p).coeff i.val) j
  have hf : foldVector r (fun i => (dehom p).coeff i.val) = folded r p :=
    funext (foldVector_coeffs r (dehom p))
  have hh : (dehom p).homogenize (2*r) = p :=
    homogenize_eq_of_isHomogeneous hp rfl
  rw [substitute_coeffs, substitute_coeffs, hh, hf, ← dehom_cyclic,
    ← dehom_cyclic_twice, ← map_add] at h
  exact h.symm

private theorem cyclic_cube_X (i : Fin 2) : cyclic (cyclic (cyclic (MvPolynomial.X i))) =
    -MvPolynomial.X i := by
  fin_cases i <;> simp [cyclic]

private noncomputable def formMonomial (r : ℕ) (j : Fin (r+1)) : Form :=
  MvPolynomial.X 1 ^ (2*r-j.val) * MvPolynomial.X 0 ^ j.val

private theorem formMonomial_homogeneous (r : ℕ) (j : Fin (r+1)) :
    (formMonomial r j).IsHomogeneous (2*r) := by
  unfold formMonomial
  convert (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) (2*r-j.val)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) j.val) using 1
  omega

private theorem formMonomial_cyclic_cube (r : ℕ) (j : Fin (r+1)) :
    cyclic (cyclic (cyclic (formMonomial r j))) = formMonomial r j := by
  unfold formMonomial
  simp only [map_mul, map_pow, cyclic_cube_X]
  rw [neg_pow, neg_pow]
  have hsign : (-1 : Form) ^ (2*r-j.val) * (-1) ^ j.val = 1 := by
    rw [← pow_add, show 2*r-j.val+j.val = 2*r by omega, pow_mul]
    simp
  calc
    _ = ((-1 : Form) ^ (2*r-j.val) * (-1) ^ j.val) *
        (MvPolynomial.X 1 ^ (2*r-j.val) * MvPolynomial.X 0 ^ j.val) := by ring
    _ = _ := by rw [hsign, one_mul]

private theorem cycleSum_square (p : Form) (h : cyclic (cyclic (cyclic p)) = p) :
    cycleSum (cycleSum p) = cycleSum p + (p + p) := by
  unfold cycleSum
  simp only [map_add]
  simp only [h]
  abel

private theorem folded_formMonomial (r : ℕ) (j : Fin (r+1)) :
    folded r (formMonomial r j) = Pi.single j 1 := by
  have he : dehom (formMonomial r j) = X ^ j.val := by
    simp [dehom, formMonomial]
  funext i
  rw [folded, he, foldCoeff_apply, coeff_X_pow]
  by_cases hi : i.val < r
  · have hj : j.val ≤ r := Nat.le_of_lt_succ j.isLt
    have hbig : 2*r-i.val ≠ j.val := by omega
    rw [if_pos hi, coeff_X_pow, if_neg hbig, add_zero]
    by_cases hij : i = j
    · subst i
      simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  · rw [if_neg hi, add_zero]
    by_cases hij : i = j
    · subst i
      simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]

private theorem folded_add (r : ℕ) (p q : Form) :
    folded r (p + q) = folded r p + folded r q := by
  funext i
  simp [folded]

/-- The signed, transposed integer matrix obeys the quadratic identity. -/
theorem quotient_sign_quadratic (r : ℕ) :
    let D := quotientMatrix r * signMatrix r
    D * D = D + (2 : ℤ) • (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) := by
  dsimp only
  apply Matrix.ext_of_mulVec_single
  intro j
  let D := quotientMatrix r * signMatrix r
  let p := formMonomial r j
  have hp := formMonomial_homogeneous r j
  have hfold : folded r p = Pi.single j 1 := folded_formMonomial r j
  change (D * D) *ᵥ Pi.single j 1 =
    (D + (2 : ℤ) • (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)) *ᵥ Pi.single j 1
  rw [← hfold, ← Matrix.mulVec_mulVec, folded_action r p hp,
    folded_action r _ (cycleSum_homogeneous hp), cycleSum_square p (formMonomial_cyclic_cube r j),
    folded_add, folded_add, Matrix.add_mulVec, folded_action r p hp,
    Matrix.smul_mulVec, Matrix.one_mulVec, two_smul]

/-- Multiplying the signed matrix by an integral matrix gives twice the identity. -/
theorem quotient_sign_right_factor (r : ℕ) :
    let D := quotientMatrix r * signMatrix r
    D * (D - 1) = (2 : ℤ) • (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) := by
  dsimp only
  rw [mul_sub, mul_one, quotient_sign_quadratic]
  abel

/-- Every doubled integer vector is in the integral image of the signed matrix. -/
theorem quotient_sign_image_contains_doubles (r : ℕ) (v : Fin (r+1) → ℤ) :
    ∃ w : Fin (r+1) → ℤ, (quotientMatrix r * signMatrix r) *ᵥ w = (2 : ℤ) • v := by
  refine ⟨((quotientMatrix r * signMatrix r) - 1) *ᵥ v, ?_⟩
  rw [Matrix.mulVec_mulVec, quotient_sign_right_factor, Matrix.smul_mulVec, Matrix.one_mulVec]


end SternDeterminant

#print axioms SternDeterminant.amdeberhan
#print axioms SternDeterminant.quotient_sign_image_contains_doubles
