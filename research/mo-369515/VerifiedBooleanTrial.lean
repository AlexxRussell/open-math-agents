import Mathlib

namespace BooleanZeta.Antisym

noncomputable def golden : ℝ := (1 + √5) / 2
noncomputable def correlation : ℝ := 2 / √5

theorem golden_pos : 0 < golden := by
  unfold golden
  positivity

theorem correlation_pos : 0 < correlation := by
  unfold correlation
  positivity

theorem correlation_le_one : correlation ≤ 1 := by
  have hs : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold correlation
  exact (div_le_one (by positivity)).2 hs.le

theorem correlation_sq : correlation ^ 2 = 4 / 5 := by
  rw [correlation, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

theorem contraction_bound {n : ℕ} (hn : 16 ≤ n) : correlation ^ n < 3 / 16 := by
  calc
    correlation ^ n ≤ correlation ^ 16 :=
      pow_le_pow_of_le_one correlation_pos.le correlation_le_one hn
    _ = (correlation ^ 2) ^ 8 := by rw [← pow_mul]
    _ = (4 / 5 : ℝ) ^ 8 := by rw [correlation_sq]
    _ < 3 / 16 := by norm_num

theorem reciprocal_golden_sq_lt : 2 / golden ^ 2 < 10 / 13 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hroot : (11 / 5 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdenom : 0 < golden ^ 2 := pow_pos golden_pos _
  apply (div_lt_iff₀ hdenom).2
  unfold golden
  nlinarith

/-- A uniform upper bound for the antisymmetric Rayleigh quotient. -/
theorem normalized_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    (2 * correlation ^ n - 1 - d ^ n) * golden ^ n / (1 - correlation ^ n) <
      -2 * golden ^ (n - 2) := by
  have hq := contraction_bound hn
  have hd' : 0 ≤ d ^ n := pow_nonneg hd _
  have hdenom : 0 < 1 - correlation ^ n := by linarith
  have hratio : (2 * correlation ^ n - 1 - d ^ n) / (1 - correlation ^ n) < -10 / 13 := by
    apply (div_lt_iff₀ hdenom).2
    linarith
  have hp : 0 < golden ^ n := pow_pos golden_pos _
  have hsplit : golden ^ n = golden ^ (n - 2) * golden ^ 2 := by
    rw [← pow_add, show n - 2 + 2 = n by omega]
  calc
    (2 * correlation ^ n - 1 - d ^ n) * golden ^ n / (1 - correlation ^ n) =
        ((2 * correlation ^ n - 1 - d ^ n) / (1 - correlation ^ n)) * golden ^ n := by ring
    _ < (-10 / 13 : ℝ) * golden ^ n := mul_lt_mul_of_pos_right hratio hp
    _ < -(2 / golden ^ 2) * golden ^ n :=
      mul_lt_mul_of_pos_right (by linarith [reciprocal_golden_sq_lt]) hp
    _ = -2 * golden ^ (n - 2) := by
      rw [hsplit]
      field_simp [golden_pos.ne']


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- A simple tensor with the same vector in each factor. -/
noncomputable def tensorVec (n : ℕ) (a : Fin 2 → ℝ) (x : Bits n) : ℝ :=
  ∏ i, a (x i)

/-- An entry of the repeated tensor power of a two-by-two matrix. -/
noncomputable def tensorMat (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Bits n) (Bits n) ℝ :=
  fun x y => ∏ i, M (x i) (y i)

theorem tensorVec_dot (n : ℕ) (a b : Fin 2 → ℝ) :
    tensorVec n a ⬝ᵥ tensorVec n b = (a ⬝ᵥ b) ^ n := by
  simp only [tensorVec, dotProduct, ← Finset.prod_mul_distrib]
  rw [Finset.sum_pow', Fintype.piFinset_univ]

theorem tensorMat_mulVec (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    tensorMat n M *ᵥ tensorVec n a = tensorVec n (M *ᵥ a) := by
  funext x
  simp only [Matrix.mulVec_apply_eq_sum, tensorMat, tensorVec, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2))),
    Fintype.piFinset_univ]

theorem tensorMat_transpose (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (tensorMat n M).transpose = tensorMat n M.transpose := rfl

theorem tensorVec_dot_mulVec (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    tensorVec n a ⬝ᵥ (tensorMat n M *ᵥ tensorVec n b) = (a ⬝ᵥ (M *ᵥ b)) ^ n := by
  rw [tensorMat_mulVec, tensorVec_dot]

/-- Difference of two simple tensor powers. -/
noncomputable def tensorDiff (n : ℕ) (a b : Fin 2 → ℝ) : Bits n → ℝ :=
  tensorVec n a - tensorVec n b

theorem tensorDiff_norm_sq (n : ℕ) (a b : Fin 2 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    tensorDiff n a b ⬝ᵥ tensorDiff n a b = 2 * (1 - (a ⬝ᵥ b) ^ n) := by
  simp only [tensorDiff, sub_dotProduct, dotProduct_sub, tensorVec_dot, ha, hb, one_pow]
  rw [dotProduct_comm b a]
  ring

theorem tensorDiff_quadratic (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    tensorDiff n a b ⬝ᵥ
        ((tensorMat n M + (tensorMat n M).transpose) *ᵥ tensorDiff n a b) =
      2 * ((a ⬝ᵥ (M *ᵥ a)) ^ n - (a ⬝ᵥ (M *ᵥ b)) ^ n - (b ⬝ᵥ (M *ᵥ a)) ^ n +
        (b ⬝ᵥ (M *ᵥ b)) ^ n) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
  simp only [tensorDiff, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, tensorVec_dot_mulVec]
  ring


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

/-- The positive shear in the two-element zeta matrix. -/
def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

noncomputable def normalizer : ℝ := √(1 + golden ^ 2)
noncomputable def u : Fin 2 → ℝ := ![golden / normalizer, 1 / normalizer]
noncomputable def v : Fin 2 → ℝ := ![1 / normalizer, golden / normalizer]
noncomputable def lower_pairing : ℝ := (2 * golden + 1) / ((1 + golden ^ 2) * golden)

private theorem golden_sq : golden ^ 2 = golden + 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold golden
  nlinarith

private theorem golden_mul_sqrt_five : golden * √5 = 1 + golden ^ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold golden
  nlinarith

private theorem normalizer_pos : 0 < normalizer := by
  unfold normalizer
  positivity

private theorem normalizer_sq : normalizer ^ 2 = 1 + golden ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem lower_pairing_pos : 0 < lower_pairing := by
  unfold lower_pairing
  have := golden_pos
  positivity

theorem u_unit : u ⬝ᵥ u = 1 := by
  norm_num [u, dotProduct, Fin.sum_univ_two]
  field_simp [normalizer_pos.ne']
  rw [normalizer_sq]
  ring

theorem v_unit : v ⬝ᵥ v = 1 := by
  norm_num [v, dotProduct, Fin.sum_univ_two]
  field_simp [normalizer_pos.ne']
  rw [normalizer_sq]

theorem u_dot_v : u ⬝ᵥ v = correlation := by
  norm_num [u, v, dotProduct, Fin.sum_univ_two, correlation]
  have hs : (√5 : ℝ) ≠ 0 := by positivity
  field_simp [normalizer_pos.ne', hs]
  rw [normalizer_sq, ← golden_mul_sqrt_five]
  ring

theorem shear_v : shear *ᵥ v = golden • u := by
  funext i
  fin_cases i <;> norm_num [shear, u, v, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · rw [← mul_div_assoc, ← pow_two, golden_sq]
    ring
  · rw [div_eq_mul_inv]

theorem u_shear_u : u ⬝ᵥ (shear *ᵥ u) = golden * correlation := by
  calc
    _ = ((golden ^ 2 + golden + 1) / normalizer ^ 2) := by
      norm_num [shear, u, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      ring
    _ = golden * correlation := by
      have hnum : golden ^ 2 + golden + 1 = 2 * golden ^ 2 := by linarith [golden_sq]
      rw [hnum, normalizer_sq, ← golden_mul_sqrt_five]
      unfold correlation
      have hs : (√5 : ℝ) ≠ 0 := by positivity
      field_simp [golden_pos.ne', hs]

theorem u_shear_v : u ⬝ᵥ (shear *ᵥ v) = golden := by
  rw [shear_v, dotProduct_smul, u_unit, smul_eq_mul, mul_one]

theorem v_shear_v : v ⬝ᵥ (shear *ᵥ v) = golden * correlation := by
  rw [shear_v, dotProduct_smul, dotProduct_comm v u, u_dot_v, smul_eq_mul]

theorem v_shear_u : v ⬝ᵥ (shear *ᵥ u) = golden * lower_pairing := by
  calc
    _ = ((2 * golden + 1) / normalizer ^ 2) := by
      norm_num [shear, u, v, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      ring
    _ = golden * lower_pairing := by
      rw [normalizer_sq, lower_pairing]
      field_simp [golden_pos.ne', show (1 + golden ^ 2 : ℝ) ≠ 0 by positivity]

/-- The quadratic quotient of the antisymmetric trial vector. -/
theorem antisymmetric_rayleigh_formula {n : ℕ} (hn : 16 ≤ n) :
    let w := tensorDiff n u v
    (w ⬝ᵥ ((tensorMat n shear + (tensorMat n shear).transpose) *ᵥ w)) / (w ⬝ᵥ w) =
      (2 * correlation ^ n - 1 - lower_pairing ^ n) * golden ^ n / (1 - correlation ^ n) := by
  dsimp only
  rw [tensorDiff_quadratic, tensorDiff_norm_sq n u v u_unit v_unit, u_dot_v,
      u_shear_u, u_shear_v, v_shear_u, v_shear_v]
  simp only [mul_pow]
  have hs := contraction_bound hn
  have hden : (1 - correlation ^ n) ≠ 0 := by linarith
  field_simp [hden]
  ring

theorem antisymmetric_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) :
    let w := tensorDiff n u v
    (w ⬝ᵥ ((tensorMat n shear + (tensorMat n shear).transpose) *ᵥ w)) / (w ⬝ᵥ w) <
      -2 * golden ^ (n - 2) := by
  dsimp only
  rw [antisymmetric_rayleigh_formula hn]
  exact normalized_rayleigh_lt hn lower_pairing_pos.le


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

def complement {n : ℕ} (x : Bits n) : Bits n := fun i => Fin.rev (x i)

noncomputable def booleanZeta (n : ℕ) : Matrix (Bits n) (Bits n) ℝ :=
  fun x y => if ∀ i, x i ≤ y i then 1 else 0

private theorem shear_entry (i j : Fin 2) : shear i j = if i ≤ j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [shear]

theorem tensor_shear_eq_zeta (n : ℕ) : tensorMat n shear = booleanZeta n := by
  ext x y
  unfold tensorMat booleanZeta
  by_cases h : ∀ i, x i ≤ y i
  · simp [shear_entry, h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [shear_entry, not_le_of_gt hi]

theorem trial_complement (n : ℕ) (x : Bits n) :
    tensorDiff n u v (complement x) = -tensorDiff n u v x := by
  have hu (i : Fin 2) : u (Fin.rev i) = v i := by
    fin_cases i <;> rfl
  have hv (i : Fin 2) : v (Fin.rev i) = u i := by
    fin_cases i <;> rfl
  simp only [tensorDiff, tensorVec, Pi.sub_apply, complement, hu, hv]
  ring

theorem trial_norm_pos {n : ℕ} (hn : 16 ≤ n) :
    0 < tensorDiff n u v ⬝ᵥ tensorDiff n u v := by
  rw [tensorDiff_norm_sq n u v u_unit v_unit, u_dot_v]
  have hs := contraction_bound hn
  linarith

theorem trial_ne_zero {n : ℕ} (hn : 16 ≤ n) : tensorDiff n u v ≠ 0 := by
  intro h
  have hnorm := trial_norm_pos hn
  rw [h, zero_dotProduct] at hnorm
  exact (lt_irrefl 0) hnorm

/-- An explicit nonzero antisymmetric trial vector with a strict Rayleigh bound. -/
theorem exists_zeta_antisymmetric_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ w : Bits n → ℝ, w ≠ 0 ∧ (∀ x, w (complement x) = -w x) ∧
      (w ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ w)) / (w ⬝ᵥ w) <
        -2 * golden ^ (n - 2) := by
  refine ⟨tensorDiff n u v, trial_ne_zero hn, trial_complement n, ?_⟩
  rw [← tensor_shear_eq_zeta]
  exact antisymmetric_rayleigh_lt hn


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

private theorem weighted_abs_mul_le (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * |x * y| ≤ x ^ 2 * (b / a) + y ^ 2 * (a / b) := by
  have h : x ^ 2 * (b / a) + y ^ 2 * (a / b) - 2 * |x * y| =
      (b * |x| - a * |y|) ^ 2 / (a * b) := by
    rw [← sq_abs x, ← sq_abs y, abs_mul]
    field_simp [ha.ne', hb.ne']
    ring
  have h' : 0 ≤ (b * |x| - a * |y|) ^ 2 / (a * b) :=
    div_nonneg (sq_nonneg _) (mul_nonneg ha.le hb.le)
  linarith

private theorem row_sum_of_weights {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (a b x : ι → ℝ) (s : ℝ) (ha : ∀ i, 0 < a i) (h : M *ᵥ b = s • a) :
    (∑ i, ∑ j, M i j * (x i ^ 2 * (b j / a i))) = s * (x ⬝ᵥ x) := by
  rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (x i ^ 2 / a i) * (M *ᵥ b) i := by
      rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [h, Pi.smul_apply, smul_eq_mul]
      field_simp [(ha i).ne']

/-- Positive paired weights give a sharp absolute quadratic bound for a nonnegative matrix. -/
theorem abs_dot_mulVec_le_of_pair {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (a b x : ι → ℝ) (s : ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : M *ᵥ b = s • a) (hAt : M.transpose *ᵥ a = s • b) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ s * (x ⬝ᵥ x) := by
  have hq : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, M i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have habs : |∑ i, ∑ j, M i j * (x i * x j)| ≤ ∑ i, ∑ j, |M i j * (x i * x j)| := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
  have hr := row_sum_of_weights M a b x s ha hA
  have hc : (∑ i, ∑ j, M i j * (x j ^ 2 * (a i / b j))) = s * (x ⬝ᵥ x) := by
    rw [Finset.sum_comm]
    exact row_sum_of_weights M.transpose b a x s hb hAt
  have htwo : 2 * |x ⬝ᵥ (M *ᵥ x)| ≤ 2 * (s * (x ⬝ᵥ x)) := by
    calc
      _ ≤ 2 * ∑ i, ∑ j, |M i j * (x i * x j)| := by rw [hq]; gcongr
      _ = ∑ i, ∑ j, M i j * (2 * |x i * x j|) := by
        simp only [Finset.mul_sum, abs_mul, abs_of_nonneg (hM _ _)]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ i, ∑ j, M i j * (x i ^ 2 * (b j / a i) + x j ^ 2 * (a i / b j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (weighted_abs_mul_le _ _ _ _ (ha i) (hb j)) (hM i j)
      _ = 2 * (s * (x ⬝ᵥ x)) := by
        simp only [mul_add, Finset.sum_add_distrib, hr, hc]
        ring
  linarith

theorem tensorVec_smul (n : ℕ) (s : ℝ) (a : Fin 2 → ℝ) :
    tensorVec n (s • a) = s ^ n • tensorVec n a := by
  funext x
  simp [tensorVec, Finset.prod_mul_distrib, smul_eq_mul]

theorem transpose_shear_u : shear.transpose *ᵥ u = golden • v := by
  have hφ : golden ^ 2 = golden + 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    unfold golden
    nlinarith
  funext i
  fin_cases i <;> norm_num [shear, u, v, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · rw [div_eq_mul_inv]
  · rw [← mul_div_assoc, ← pow_two, hφ]
    ring

private theorem u_pos (i : Fin 2) : 0 < u i := by
  have hn : 0 < normalizer := by unfold normalizer; positivity
  fin_cases i <;> simp [u, hn, div_pos golden_pos hn]

private theorem v_pos (i : Fin 2) : 0 < v i := by
  have hn : 0 < normalizer := by unfold normalizer; positivity
  fin_cases i <;> simp [v, hn, div_pos golden_pos hn]

/-- The absolute quadratic bound for the sum of the Boolean zeta matrix and its transpose. -/
theorem abs_boolean_quadratic_le (n : ℕ) (x : Bits n → ℝ) :
    |x ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ x)| ≤
      2 * golden ^ n * (x ⬝ᵥ x) := by
  have hA : booleanZeta n *ᵥ tensorVec n v = golden ^ n • tensorVec n u := by
    rw [← tensor_shear_eq_zeta, tensorMat_mulVec, shear_v, tensorVec_smul]
  have hAt : (booleanZeta n).transpose *ᵥ tensorVec n u = golden ^ n • tensorVec n v := by
    rw [← tensor_shear_eq_zeta, tensorMat_transpose, tensorMat_mulVec, transpose_shear_u, tensorVec_smul]
  have hM (i j : Bits n) : 0 ≤ booleanZeta n i j := by
    unfold booleanZeta
    split <;> norm_num
  have ha (x : Bits n) : 0 < tensorVec n u x := by
    exact Finset.prod_pos fun i _ => u_pos (x i)
  have hb (x : Bits n) : 0 < tensorVec n v x := by
    exact Finset.prod_pos fun i _ => v_pos (x i)
  have h := abs_dot_mulVec_le_of_pair _ _ _ x _ hM ha hb hA hAt
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec, ← two_mul,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem abs_eigenvalue_le (n : ℕ) {x : Bits n → ℝ} {eigenvalue : ℝ} (hx : x ≠ 0)
    (heig : (booleanZeta n + (booleanZeta n).transpose) *ᵥ x = eigenvalue • x) :
    |eigenvalue| ≤ 2 * golden ^ n := by
  have hn : 0 < x ⬝ᵥ x := by simpa using (Matrix.dotProduct_self_star_pos_iff.mpr hx)
  have h := abs_boolean_quadratic_le n x
  rw [heig, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hn] at h
  exact le_of_mul_le_mul_right h hn


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

noncomputable def plusTrial (n : ℕ) : Bits n → ℝ := tensorVec n u + tensorVec n v

theorem plusTrial_complement (n : ℕ) (x : Bits n) :
    plusTrial n (complement x) = plusTrial n x := by
  have hu (i : Fin 2) : u (Fin.rev i) = v i := by fin_cases i <;> rfl
  have hv (i : Fin 2) : v (Fin.rev i) = u i := by fin_cases i <;> rfl
  simp only [plusTrial, Pi.add_apply, tensorVec, complement, hu, hv]
  ring

theorem plusTrial_norm_sq (n : ℕ) : plusTrial n ⬝ᵥ plusTrial n = 2 * (1 + correlation ^ n) := by
  simp only [plusTrial, add_dotProduct, dotProduct_add, tensorVec_dot, u_unit, v_unit, one_pow]
  rw [dotProduct_comm v u, u_dot_v]
  ring

theorem plusTrial_quadratic (n : ℕ) :
    plusTrial n ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ plusTrial n) =
      2 * (2 * correlation ^ n + 1 + lower_pairing ^ n) * golden ^ n := by
  rw [← tensor_shear_eq_zeta, Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
  simp only [plusTrial, Matrix.mulVec_add, dotProduct_add, add_dotProduct, tensorVec_dot_mulVec,
    u_shear_u, u_shear_v, v_shear_u, v_shear_v, mul_pow]
  ring

/-- The sum of the two simple tensors has Rayleigh quotient greater than `φ^n`. -/
theorem plusTrial_rayleigh_gt (n : ℕ) :
    golden ^ n < (plusTrial n ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ plusTrial n)) /
      (plusTrial n ⬝ᵥ plusTrial n) := by
  rw [plusTrial_norm_sq, plusTrial_quadratic]
  have hs : 0 < correlation ^ n := pow_pos correlation_pos _
  have hd : 0 ≤ lower_pairing ^ n := pow_nonneg lower_pairing_pos.le _
  have hp : 0 < golden ^ n := pow_pos golden_pos _
  apply (lt_div_iff₀ (by linarith : 0 < 2 * (1 + correlation ^ n))).2
  have h := mul_lt_mul_of_pos_right (show 2 * (1 + correlation ^ n) <
    2 * (2 * correlation ^ n + 1 + lower_pairing ^ n) by linarith) hp
  calc
    _ = 2 * (1 + correlation ^ n) * golden ^ n := by ring
    _ < _ := h


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

/-- The subset whose coordinates are one. -/
def subsetOfBits {n : ℕ} (x : Bits n) : Finset (Fin n) := Finset.univ.filter fun i => x i = 1

/-- The zero-one indicator of a subset. -/
def bitsOfSubset {n : ℕ} (s : Finset (Fin n)) : Bits n := fun i => if i ∈ s then 1 else 0

@[simp] theorem mem_subsetOfBits {n : ℕ} (x : Bits n) (i : Fin n) :
    i ∈ subsetOfBits x ↔ x i = 1 := by simp [subsetOfBits]

/-- Boolean bit vectors correspond to subsets. -/
def bitsSubsetEquiv (n : ℕ) : Bits n ≃ Finset (Fin n) where
  toFun := subsetOfBits
  invFun := bitsOfSubset
  left_inv := by
    intro x
    funext i
    have h := Fin.eq_zero_or_eq_succ (x i)
    rcases h with h | ⟨j, h⟩
    · simp [bitsOfSubset, h]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [bitsOfSubset, h]
  right_inv := by
    intro s
    ext i
    by_cases h : i ∈ s <;> simp [bitsOfSubset, h]

theorem subsetOfBits_subset_iff {n : ℕ} (x y : Bits n) :
    subsetOfBits x ⊆ subsetOfBits y ↔ ∀ i, x i ≤ y i := by
  classical
  change (∀ i : Fin n, i ∈ subsetOfBits x → i ∈ subsetOfBits y) ↔ _
  simp only [mem_subsetOfBits]
  refine forall_congr' fun i => ?_
  generalize hx : x i = a
  generalize hy : y i = b
  fin_cases a <;> fin_cases b <;> decide

theorem bitsOfSubset_compl {n : ℕ} (s : Finset (Fin n)) :
    bitsOfSubset sᶜ = complement (bitsOfSubset s) := by
  funext i
  by_cases h : i ∈ s <;> simp [bitsOfSubset, complement, Finset.mem_compl, h]

noncomputable def setZeta (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun x y => if x ⊆ y then 1 else 0

/-- The zeta matrix indexed by subsets is the same matrix after reindexing. -/
theorem setZeta_reindex (n : ℕ) :
    (setZeta n).submatrix (bitsSubsetEquiv n) (bitsSubsetEquiv n) = booleanZeta n := by
  ext x y
  simp only [setZeta, Matrix.submatrix_apply, bitsSubsetEquiv, Equiv.coe_fn_mk,
    subsetOfBits_subset_iff, booleanZeta]

theorem setZeta_symm_reindex (n : ℕ) :
    (setZeta n + (setZeta n).transpose).submatrix (bitsSubsetEquiv n) (bitsSubsetEquiv n) =
      booleanZeta n + (booleanZeta n).transpose := by
  let e := bitsSubsetEquiv n
  change (setZeta n).submatrix e e + (setZeta n).transpose.submatrix e e = _
  rw [← Matrix.transpose_submatrix, setZeta_reindex]

end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

noncomputable def setBoolean (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  setZeta n + (setZeta n).transpose

theorem set_quadratic_reindex (n : ℕ) (w : Bits n → ℝ) :
    let w' := w ∘ (bitsSubsetEquiv n).symm
    w' ⬝ᵥ (setBoolean n *ᵥ w') =
      w ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ w) := by
  dsimp only
  rw [← setZeta_symm_reindex, ← setBoolean, Matrix.submatrix_mulVec_equiv]
  exact (dotProduct_comp_equiv_symm _ _ (bitsSubsetEquiv n).symm).symm

theorem set_norm_reindex (n : ℕ) (w : Bits n → ℝ) :
    (w ∘ (bitsSubsetEquiv n).symm) ⬝ᵥ (w ∘ (bitsSubsetEquiv n).symm) = w ⬝ᵥ w :=
  comp_equiv_dotProduct_comp_equiv _ _ (bitsSubsetEquiv n).symm

theorem exists_set_antisymmetric_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean n *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (n - 2) := by
  obtain ⟨w, hw, hc, ht⟩ := exists_zeta_antisymmetric_rayleigh_lt hn
  let e := bitsSubsetEquiv n
  refine ⟨w ∘ e.symm, ?_, ?_, ?_⟩
  · intro hz
    apply hw
    funext x
    simpa [Function.comp_def] using congr_fun hz (e x)
  · intro s
    exact (congrArg w (bitsOfSubset_compl s)).trans (hc _)
  · rw [set_quadratic_reindex n w, set_norm_reindex n w]
    exact ht

theorem exists_set_symmetric_rayleigh_gt (n : ℕ) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = w s) ∧
      golden ^ n < (w ⬝ᵥ (setBoolean n *ᵥ w)) / (w ⬝ᵥ w) := by
  let e := bitsSubsetEquiv n
  refine ⟨plusTrial n ∘ e.symm, ?_, ?_, ?_⟩
  · intro hzero
    have hpos : 0 < (plusTrial n ∘ e.symm) ⬝ᵥ (plusTrial n ∘ e.symm) := by
      rw [set_norm_reindex, plusTrial_norm_sq]
      have := pow_pos correlation_pos n
      positivity
    rw [hzero, zero_dotProduct] at hpos
    exact (lt_irrefl 0) hpos
  · intro s
    exact (congrArg (plusTrial n) (bitsOfSubset_compl s)).trans (plusTrial_complement n _)
  · rw [set_quadratic_reindex n (plusTrial n), set_norm_reindex n (plusTrial n)]
    exact plusTrial_rayleigh_gt n

theorem abs_set_eigenvalue_le (n : ℕ) {x : Finset (Fin n) → ℝ} {eigenvalue : ℝ} (hx : x ≠ 0)
    (heig : setBoolean n *ᵥ x = eigenvalue • x) : |eigenvalue| ≤ 2 * golden ^ n := by
  let e := bitsSubsetEquiv n
  have hv : x ∘ e ≠ 0 := by
    intro hz
    apply hx
    funext s
    simpa [Function.comp_def] using congr_fun hz (e.symm s)
  apply abs_eigenvalue_le n hv
  rw [← setZeta_symm_reindex, ← setBoolean, Matrix.submatrix_mulVec_equiv]
  have hcomp : (x ∘ e) ∘ e.symm = x := by
    funext s
    simp [Function.comp_def]
  rw [hcomp, heig]
  rfl


end BooleanZeta.Antisym

#print axioms BooleanZeta.Antisym.exists_set_antisymmetric_rayleigh_lt
#print axioms BooleanZeta.Antisym.exists_set_symmetric_rayleigh_gt
#print axioms BooleanZeta.Antisym.abs_set_eigenvalue_le
