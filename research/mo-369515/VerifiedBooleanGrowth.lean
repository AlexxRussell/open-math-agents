import OMAStatements.S_mo_369515

/-!
# Growth of the rational factor sets for the Boolean zeta symmetrization

Adjoining two ground elements preserves every old factor and introduces at least
one new factor. It introduces at least two new factors when the old ground set
has at least fourteen elements.

Source: https://mathoverflow.net/questions/369515
-/


namespace OMA.BooleanNesting

open OMA.S_mo_369515
open Matrix
open scoped Kronecker

noncomputable section

/-- Separate the first `n` coordinates and the last two coordinates of a subset. -/
def splitSubset (n : ℕ) : Finset (Fin (n + 2)) ≃ Finset (Fin n) × Finset (Fin 2) :=
  (finSumFinEquiv.symm.finsetCongr).trans Finset.sumEquiv.toEquiv

theorem splitSubset_symm_subset (n : ℕ) (s t : Finset (Fin n) × Finset (Fin 2)) :
    (splitSubset n).symm s ⊆ (splitSubset n).symm t ↔ s.1 ⊆ t.1 ∧ s.2 ⊆ t.2 := by
  change (Finset.sumEquiv.symm s).map finSumFinEquiv.toEmbedding ⊆
    (Finset.sumEquiv.symm t).map finSumFinEquiv.toEmbedding ↔ _
  rw [Finset.map_subset_map]
  exact Finset.sumEquiv.symm.le_iff_le

private def bitSet : Fin 4 → Finset (Fin 2) :=
  ![{0}, {1}, ∅, Finset.univ]

private theorem bitSet_bijective : Function.Bijective bitSet := by decide

private def bits : Fin 4 ≃ Finset (Fin 2) := Equiv.ofBijective bitSet bitSet_bijective

private def mergeIndex (n : ℕ) : Finset (Fin n) × Fin 4 ≃ Finset (Fin (n + 2)) :=
  (Equiv.prodCongr (Equiv.refl _) bits).trans (splitSubset n).symm

private def zetaTwo : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,0,0,1; 0,1,0,1; 1,1,1,1; 0,0,0,1]

private theorem zetaTwo_apply : ∀ i j : Fin 4,
    zetaTwo i j = if bitSet i ⊆ bitSet j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem mergeIndex_subset (n : ℕ) (s t : Finset (Fin n) × Fin 4) :
    mergeIndex n s ⊆ mergeIndex n t ↔ s.1 ⊆ t.1 ∧ bitSet s.2 ⊆ bitSet t.2 :=
  splitSubset_symm_subset n _ _

private theorem zeta_split (n : ℕ) :
    reindex (mergeIndex n).symm (mergeIndex n).symm (C (n + 2)) = C n ⊗ₖ zetaTwo := by
  ext ⟨s,i⟩ ⟨t,j⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, C, kronecker_apply,
    mergeIndex_subset, zetaTwo_apply]
  split_ifs <;> simp_all

private theorem symmetric_split (n : ℕ) :
    reindex (mergeIndex n).symm (mergeIndex n).symm (M (n + 2)) =
      C n ⊗ₖ zetaTwo + (C n).transpose ⊗ₖ zetaTwo.transpose := by
  change reindex (mergeIndex n).symm (mergeIndex n).symm (C (n + 2)) +
    (reindex (mergeIndex n).symm (mergeIndex n).symm (C (n + 2))).transpose = _
  rw [zeta_split, kroneckerMap_transpose]

/-- The first column is the difference of the two singleton coordinates. -/
private def changeBasis : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,1,0,0; -1,1,0,0; 0,0,1,0; 0,0,0,1]

private def changeBasisInv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1/2,-1/2,0,0; 1/2,1/2,0,0; 0,0,1,0; 0,0,0,1]

private theorem changeBasis_mul_inv : changeBasis * changeBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [changeBasis, changeBasisInv, mul_apply, Fin.sum_univ_succ, one_apply]

private def invariantZeta : Matrix (Fin 4) (Fin 4) ℚ := changeBasisInv * zetaTwo * changeBasis

private def invariantZetaT : Matrix (Fin 4) (Fin 4) ℚ :=
  changeBasisInv * zetaTwo.transpose * changeBasis

private theorem invariantZeta_top : invariantZeta 0 0 = 1 := by
  norm_num [invariantZeta, changeBasisInv, zetaTwo, changeBasis, mul_apply, Fin.sum_univ_succ]

private theorem invariantZetaT_top : invariantZetaT 0 0 = 1 := by
  norm_num [invariantZetaT, changeBasisInv, zetaTwo, changeBasis, mul_apply, vecMul,
    dotProduct, Fin.sum_univ_succ, transpose_apply]

private theorem invariantZeta_lower : ∀ i : Fin 3, invariantZeta i.succ 0 = 0 := by
  intro i
  fin_cases i <;>
    norm_num [invariantZeta, changeBasisInv, zetaTwo, changeBasis, mul_apply,
      Fin.sum_univ_succ]
  norm_num [cons_val_two, vecHead, vecTail]

private theorem invariantZetaT_lower : ∀ i : Fin 3, invariantZetaT i.succ 0 = 0 := by
  intro i
  fin_cases i <;>
    norm_num [invariantZetaT, changeBasisInv, zetaTwo, changeBasis, mul_apply, vecMul,
      dotProduct, Fin.sum_univ_succ, transpose_apply]
  norm_num [cons_val_two, vecHead, vecTail]

private def blockIndex (ι : Type*) : ι ⊕ (ι × Fin 3) ≃ ι × Fin 4 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i.1,i.2.succ))
  invFun := fun i => Fin.cases (Sum.inl i.1) (fun j => Sum.inr (i.1,j)) i.2
  left_inv := by rintro (i | ⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨i,j⟩; exact Fin.cases rfl (fun _ => rfl) j

private theorem invariant_charpoly_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (ι × Fin 4) (ι × Fin 4) ℚ) (A : Matrix ι ι ℚ)
    (htop : ∀ i j, K (i,0) (j,0) = A i j)
    (hlower : ∀ i j (k : Fin 3), K (i,k.succ) (j,0) = 0) : A.charpoly ∣ K.charpoly := by
  let topIndex : ι → ι × Fin 4 := fun i => (i,0)
  let lowerIndex : (ι × Fin 3) → ι × Fin 4 := fun i => (i.1,i.2.succ)
  have hb : reindex (blockIndex ι).symm (blockIndex ι).symm K =
      fromBlocks A (K.submatrix topIndex lowerIndex) 0 (K.submatrix lowerIndex lowerIndex) := by
    ext i j
    cases i <;> cases j <;>
      simp [reindex_apply, blockIndex, topIndex, lowerIndex, htop, hlower]
  rw [← charpoly_reindex (blockIndex ι).symm K, hb, charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

/-- The Boolean zeta characteristic polynomials nest when two coordinates are added. -/
theorem charpoly_dvd_add_two (n : ℕ) : (M n).charpoly ∣ (M (n + 2)).charpoly := by
  classical
  let I : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ := 1
  let R := I ⊗ₖ changeBasis
  let L := I ⊗ₖ changeBasisInv
  let N := C n ⊗ₖ zetaTwo + (C n).transpose ⊗ₖ zetaTwo.transpose
  have hRL : R * L = 1 := by
    simp only [R, L, I, ← mul_kronecker_mul, one_mul, changeBasis_mul_inv, one_kronecker_one]
  have hc : L * N * R = C n ⊗ₖ invariantZeta + (C n).transpose ⊗ₖ invariantZetaT := by
    simp only [L, N, R, I, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one,
      invariantZeta, invariantZetaT]
  have hchar : (L * N * R).charpoly = N.charpoly := by
    rw [charpoly_mul_comm (L * N) R, ← mul_assoc, hRL, one_mul]
  rw [← charpoly_reindex (mergeIndex n).symm (M (n+2)), symmetric_split n,
    show (C n ⊗ₖ zetaTwo + (C n).transpose ⊗ₖ zetaTwo.transpose).charpoly = N.charpoly from rfl,
    ← hchar, hc]
  apply invariant_charpoly_dvd
  · intro i j
    simp [M, invariantZeta_top, invariantZetaT_top]
  · intro i j k
    simp [invariantZeta_lower, invariantZetaT_lower]

def factorSet (n : ℕ) : Finset (Polynomial ℚ) :=
  (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset

theorem factorSet_subset_add_two (n : ℕ) : factorSet n ⊆ factorSet (n + 2) := by
  classical
  have h := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (Matrix.charpoly_monic (M n)).ne_zero (Matrix.charpoly_monic (M (n + 2))).ne_zero).mp
    (charpoly_dvd_add_two n)
  intro p hp
  simp only [factorSet, Multiset.mem_toFinset] at hp ⊢
  exact Multiset.mem_of_le h hp

theorem card_factorSet_add_two (n : ℕ) :
    (factorSet (n + 2) \ factorSet n).card + (factorSet n).card = (factorSet (n + 2)).card :=
  Finset.card_sdiff_add_card_eq_card (factorSet_subset_add_two n)

theorem even_factor_count_of_increment (hbase : (factorSet 4).card = 5)
    (hincrement : ∀ n : ℕ, 4 ≤ n → Even n → (factorSet (n + 2) \ factorSet n).card = 2) :
    ∀ n : ℕ, 3 ≤ n → Even n → (factorSet n).card = n + 1 := by
  have hind : ∀ k : ℕ, (factorSet (4 + 2 * k)).card = 4 + 2 * k + 1 := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      have hi := card_factorSet_add_two (4 + 2 * k)
      have he : Even (4 + 2 * k) := ⟨2 + k, by omega⟩
      rw [hincrement _ (by omega) he, ih] at hi
      rw [show 4 + 2 * (k + 1) = (4 + 2 * k) + 2 by omega]
      omega
  intro n hn he
  obtain ⟨k,hk⟩ := he
  rw [show n = 4 + 2 * (k - 2) by omega]
  exact hind (k - 2)

end

end OMA.BooleanNesting

namespace OMA.BooleanGrowth

open Matrix Polynomial UniqueFactorizationMonoid
open scoped BigOperators Matrix

/-- An algebraic root of the newer monic polynomial which the older polynomial does not
share supplies a new monic irreducible factor over the rationals. -/
theorem new_factor_of_distinct_root (P Q : ℚ[X]) (hQ : Q.Monic) (x : ℝ)
    (hnew : Polynomial.aeval x Q = 0) (hold : Polynomial.aeval x P ≠ 0) :
    ∃ f ∈ (normalizedFactors Q).toFinset, f ∉ (normalizedFactors P).toFinset := by
  classical
  have hi : IsIntegral ℚ x := ⟨Q, hQ, hnew⟩
  refine ⟨minpoly ℚ x, Multiset.mem_toFinset.mpr ?_, ?_⟩
  · apply (Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mpr
    exact ⟨minpoly.irreducible hi, minpoly.monic hi, minpoly.dvd ℚ x hnew⟩
  · intro hf
    obtain ⟨q, rfl⟩ := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hf)
    apply hold
    rw [map_mul, minpoly.aeval, zero_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subtracting a Hermitian matrix from a spectral upper bound gives a positive
semidefinite matrix. -/
theorem spectral_slack_posSemidef {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, hA.eigenvalues i ≤ lam) :
    (lam • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  let U := hA.eigenvectorUnitary
  let Δ : Matrix ι ι ℝ := diagonal fun i => lam - hA.eigenvalues i
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hd : Δ.PosSemidef := posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hlam i)
  have hd' : Δ = lam • 1 - diagonal hA.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Δ]
    · simp [Δ, hij]
  have hA' : A = e (diagonal hA.eigenvalues) := by
    simpa [e, U] using hA.spectral_theorem
  have he : e Δ = lam • 1 - A := by
    rw [hd', map_sub, map_smul, map_one, ← hA']
  rw [← he]
  simpa [e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
    hd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)

/-- A spectral upper bound bounds all Rayleigh numerators. -/
theorem quadratic_le_of_eigenvalues_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, hA.eigenvalues i ≤ lam) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ lam * (v ⬝ᵥ v) := by
  have h := (spectral_slack_posSemidef hA lam hlam).dotProduct_mulVec_nonneg v
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using h

/-- The evaluations of a rational characteristic polynomial over the reals vanish exactly
at the eigenvalues listed by the Hermitian spectral theorem. -/
theorem charpoly_real_eval_zero_iff {A : Matrix ι ι ℚ}
    (hA : (A.map (algebraMap ℚ ℝ)).IsHermitian) (x : ℝ) :
    Polynomial.aeval x A.charpoly = 0 ↔ ∃ i, hA.eigenvalues i = x := by
  change Polynomial.eval₂ (algebraMap ℚ ℝ) x A.charpoly = 0 ↔ _
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, hA.charpoly_eq, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩


end OMA.BooleanGrowth

namespace OMA.BooleanGrowth

open Matrix
open scoped BigOperators Matrix Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinates of a pure tensor in the product index. -/
def tensorVector (v : ι → ℝ) (w : κ → ℝ) : ι × κ → ℝ := fun i => v i.1 * w i.2

theorem mulVec_kronecker_tensor (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (v : ι → ℝ) (w : κ → ℝ) :
    (A ⊗ₖ B) *ᵥ tensorVector v w = tensorVector (A *ᵥ v) (B *ᵥ w) := by
  funext ⟨i,j⟩
  simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type]
  change (∑ a, ∑ b, (A i a * B j b) * (v a * w b)) =
    (∑ a, A i a * v a) * ∑ b, B j b * w b
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tensor_dotProduct (x y : ι → ℝ) (v w : κ → ℝ) :
    tensorVector x v ⬝ᵥ tensorVector y w = (x ⬝ᵥ y) * (v ⬝ᵥ w) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  change (∑ i, ∑ j, (x i * v j) * (y i * w j)) =
    (∑ i, x i * y i) * ∑ j, v j * w j
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor_dotProduct_mulVec (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (x y : ι → ℝ) (v w : κ → ℝ) :
    tensorVector x v ⬝ᵥ ((A ⊗ₖ B) *ᵥ tensorVector y w) =
      (x ⬝ᵥ (A *ᵥ y)) * (v ⬝ᵥ (B *ᵥ w)) := by
  rw [mulVec_kronecker_tensor, tensor_dotProduct]

theorem quadratic_transpose (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (A.transpose *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_comm v (v ᵥ* A), dotProduct_mulVec]

/-- The real quadratic form of the symmetrized Kronecker zeta matrix on a pure tensor. -/
theorem quadratic_symmetric_kronecker (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (v : ι → ℝ) (w : κ → ℝ) :
    tensorVector v w ⬝ᵥ ((A ⊗ₖ B + A.transpose ⊗ₖ B.transpose) *ᵥ tensorVector v w) =
      (v ⬝ᵥ ((A + A.transpose) *ᵥ v)) * (w ⬝ᵥ (B *ᵥ w)) := by
  rw [Matrix.add_mulVec, dotProduct_add, tensor_dotProduct_mulVec, tensor_dotProduct_mulVec,
    quadratic_transpose B w, Matrix.add_mulVec, dotProduct_add, add_mul]

theorem quadratic_submatrix_equiv (A : Matrix ι ι ℝ) (e : κ ≃ ι) (v : κ → ℝ) :
    v ⬝ᵥ ((A.submatrix e e) *ᵥ v) =
      (v ∘ e.symm) ⬝ᵥ (A *ᵥ (v ∘ e.symm)) := by
  rw [submatrix_mulVec_equiv]
  exact dotProduct_comp_equiv_symm _ _ e.symm


end OMA.BooleanGrowth

namespace OMA.BooleanGrowth

open Matrix UniqueFactorizationMonoid
open OMA.S_mo_369515 OMA.BooleanNesting
open scoped BigOperators Matrix Kronecker

private abbrev Layer (n : ℕ) := Finset (Fin n)

private noncomputable def realZeta (n : ℕ) : Matrix (Layer n) (Layer n) ℝ :=
  (C n).map (algebraMap ℚ ℝ)

private noncomputable def realBoolean (n : ℕ) : Matrix (Layer n) (Layer n) ℝ :=
  (M n).map (algebraMap ℚ ℝ)

private theorem realZeta_apply (n : ℕ) (i j : Layer n) :
    realZeta n i j = if i ⊆ j then 1 else 0 := by
  by_cases h : i ⊆ j <;> simp [realZeta, Matrix.map_apply, C, h]

private theorem realBoolean_eq (n : ℕ) :
    realBoolean n = realZeta n + (realZeta n).transpose := by
  ext i j
  simp [realZeta, realBoolean, M, Matrix.map_apply, Matrix.add_apply, transpose_apply]

private theorem realBoolean_hermitian (n : ℕ) : (realBoolean n).IsHermitian := by
  rw [realBoolean_eq]
  ext i j
  simp [Matrix.add_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, add_comm]

private theorem realBoolean_diag (n : ℕ) (i : Layer n) : realBoolean n i i = 2 := by
  rw [realBoolean_eq, Matrix.add_apply, Matrix.transpose_apply, realZeta_apply]
  simp
  norm_num

private theorem realZeta_split (n : ℕ) :
    (realZeta (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm =
      realZeta n ⊗ₖ realZeta 2 := by
  ext ⟨s,a⟩ ⟨t,b⟩
  simp only [submatrix_apply, kronecker_apply, realZeta_apply, splitSubset_symm_subset]
  split_ifs <;> simp_all

private theorem realBoolean_split (n : ℕ) :
    (realBoolean (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm =
      realZeta n ⊗ₖ realZeta 2 + (realZeta n).transpose ⊗ₖ (realZeta 2).transpose := by
  rw [realBoolean_eq]
  change (realZeta (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm +
    (realZeta (n+2)).transpose.submatrix (splitSubset n).symm (splitSubset n).symm = _
  rw [← Matrix.transpose_submatrix, realZeta_split, kroneckerMap_transpose]

private theorem zetaTwo_weight_gt :
    (1 : Layer 2 → ℝ) ⬝ᵥ (1 : Layer 2 → ℝ) <
      (1 : Layer 2 → ℝ) ⬝ᵥ (realZeta 2 *ᵥ (1 : Layer 2 → ℝ)) := by
  simp only [dotProduct, Pi.one_apply, one_mul, Matrix.mulVec_apply, mul_one]
  have hdiag (i : Layer 2) : (1:ℝ) ≤ ∑ j : Layer 2, realZeta 2 i j := by
    have hs := Finset.single_le_sum (f := fun j : Layer 2 => realZeta 2 i j)
      (fun j _ => by rw [realZeta_apply]; split <;> norm_num) (Finset.mem_univ i)
    simpa [realZeta_apply] using hs
  have hempty : (1:ℝ) < ∑ j : Layer 2, realZeta 2 ∅ j := by
    norm_num [realZeta_apply, Fintype.card_finset, Fintype.card_fin]
  exact Finset.sum_lt_sum (fun i _ => hdiag i) ⟨∅, Finset.mem_univ _, hempty⟩

/-- The larger Boolean zeta matrix has a real eigenvalue above every eigenvalue of the
smaller one. The replicated maximizing vector supplies the strict Rayleigh bound. -/
theorem exists_new_real_eigenvalue (n : ℕ) :
    ∃ x : ℝ, Polynomial.aeval x (M (n+2)).charpoly = 0 ∧
      Polynomial.aeval x (M n).charpoly ≠ 0 := by
  classical
  let A := realBoolean n
  let B := realBoolean (n+2)
  let hA : A.IsHermitian := realBoolean_hermitian n
  let hB : B.IsHermitian := realBoolean_hermitian (n+2)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hB.eigenvalues Finset.univ_nonempty
  let a := hA.eigenvalues i
  let b := hB.eigenvalues j
  have ha : 0 < a := by
    let v : Layer n → ℝ := Pi.single ∅ 1
    have h := quadratic_le_of_eigenvalues_le hA a (fun k => hi k (Finset.mem_univ _)) v
    have hv : A *ᵥ v = (A.transpose ∅) := mulVec_single_one A ∅
    rw [hv] at h
    have h' : (2:ℝ) ≤ a := by
      simpa [v, Matrix.transpose_apply, show A ∅ ∅ = 2 from realBoolean_diag n ∅,
        single_dotProduct] using h
    linarith
  let v : Layer n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : A *ᵥ v = a • v := hA.mulVec_eigenvectorBasis i
  have hv_ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hA.eigenvectorBasis.orthonormal.ne_zero i
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hv_ne
  have hquad : v ⬝ᵥ (A *ᵥ v) = a * (v ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  let one : Layer 2 → ℝ := 1
  let w := tensorVector v one
  have hnorm : w ⬝ᵥ w = (v ⬝ᵥ v) * (one ⬝ᵥ one) :=
    tensor_dotProduct _ _ _ _
  have hone : one ≠ 0 := by
    intro h
    have := congr_fun h ∅
    simp [one] at this
  have hone_pos : 0 < one ⬝ᵥ one := by
    simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hone
  have hbound := quadratic_le_of_eigenvalues_le hB b (fun k => hj k (Finset.mem_univ _))
    (w ∘ splitSubset n)
  change (w ∘ splitSubset n) ⬝ᵥ (realBoolean (n+2) *ᵥ (w ∘ splitSubset n)) ≤ _ at hbound
  have hsub : w ⬝ᵥ (((realBoolean (n+2)).submatrix (splitSubset n).symm
      (splitSubset n).symm) *ᵥ w) =
      (w ∘ splitSubset n) ⬝ᵥ (realBoolean (n+2) *ᵥ (w ∘ splitSubset n)) := by
    simpa only [Equiv.symm_symm] using
      quadratic_submatrix_equiv (realBoolean (n+2)) (splitSubset n).symm w
  rw [← hsub, comp_equiv_dotProduct_comp_equiv, realBoolean_split, hnorm] at hbound
  have ht :
      w ⬝ᵥ ((realZeta n ⊗ₖ realZeta 2 + (realZeta n).transpose ⊗ₖ
        (realZeta 2).transpose) *ᵥ w) =
      (a * (v ⬝ᵥ v)) * (one ⬝ᵥ (realZeta 2 *ᵥ one)) := by
    unfold w
    rw [quadratic_symmetric_kronecker, ← realBoolean_eq]
    exact congrArg (fun z : ℝ => z * (one ⬝ᵥ (realZeta 2 *ᵥ one))) hquad
  rw [ht] at hbound
  have hab : a < b := by
    have hh : a * ((v ⬝ᵥ v) * (one ⬝ᵥ one)) < b * ((v ⬝ᵥ v) * (one ⬝ᵥ one)) :=
      calc
        _ = (a * (v ⬝ᵥ v)) * (one ⬝ᵥ one) := by ring
        _ < (a * (v ⬝ᵥ v)) * (one ⬝ᵥ (realZeta 2 *ᵥ one)) :=
          mul_lt_mul_of_pos_left zetaTwo_weight_gt (mul_pos ha hv_pos)
        _ ≤ _ := hbound
    exact lt_of_mul_lt_mul_right hh (le_of_lt (mul_pos hv_pos hone_pos))
  refine ⟨b, (charpoly_real_eval_zero_iff hB b).mpr ⟨j, rfl⟩, ?_⟩
  intro hold
  obtain ⟨k, hk⟩ := (charpoly_real_eval_zero_iff hA b).mp hold
  exact (not_le_of_gt hab) (hk ▸ hi k (Finset.mem_univ k))

/-- Some normalized irreducible factor of the newer rational characteristic polynomial
does not occur in the earlier one. -/
theorem new_factor_add_two (n : ℕ) :
    ∃ f ∈ (normalizedFactors (M (n+2)).charpoly).toFinset,
      f ∉ (normalizedFactors (M n).charpoly).toFinset := by
  obtain ⟨x, hn, ho⟩ := exists_new_real_eigenvalue n
  exact new_factor_of_distinct_root _ _ (Matrix.charpoly_monic _) x hn ho

/-- The normalized rational factor set strictly increases every two coordinates. -/
theorem factorSet_ssubset_add_two (n : ℕ) : factorSet n ⊂ factorSet (n+2) := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨factorSet_subset_add_two n, ?_⟩
  obtain ⟨f, hnew, hold⟩ := new_factor_add_two n
  change f ∈ factorSet (n+2) at hnew
  change f ∉ factorSet n at hold
  intro h
  exact hold (h.symm ▸ hnew)

theorem factorSet_card_strict_add_two (n : ℕ) : (factorSet n).card < (factorSet (n+2)).card :=
  Finset.card_lt_card (factorSet_ssubset_add_two n)


end OMA.BooleanGrowth

namespace OMA.BooleanGrowth

open Matrix
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem quadratic_abs_ge (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) := by
  simp only [dotProduct, Matrix.mulVec_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hi := le_abs_self (v i * v j)
  rw [abs_mul] at hi
  calc
    _ = A i j * (v i * v j) := by simp [Matrix.row]; ring
    _ ≤ A i j * (|v i| * |v j|) := mul_le_mul_of_nonneg_left hi (hA i j)
    _ = _ := by simp [Matrix.row]; ring

omit [DecidableEq ι] in
private theorem norm_sq_abs_eq (v : ι → ℝ) :
    (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = v ⬝ᵥ v := by
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]

/-- The absolute values of a top real eigenvector of an entrywise nonnegative
symmetric matrix give another eigenvector for the same eigenvalue. -/
theorem absolute_top_eigenvector {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ A i j) (lam : ℝ) (hmax : ∀ i, hA.eigenvalues i ≤ lam)
    (v : ι → ℝ) (hv : A *ᵥ v = lam • v) :
    A *ᵥ (fun i => |v i|) = lam • (fun i => |v i|) := by
  let w : ι → ℝ := fun i => |v i|
  have h := quadratic_le_of_eigenvalues_le hA lam hmax w
  have h' : lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) := by
    have hval := quadratic_abs_ge A hnonneg v
    rw [hv, dotProduct_smul, smul_eq_mul, ← norm_sq_abs_eq] at hval
    exact hval
  have heq : lam * (w ⬝ᵥ w) = w ⬝ᵥ (A *ᵥ w) := le_antisymm h' h
  let D : Matrix ι ι ℝ := lam • 1 - A
  have hzero : star w ⬝ᵥ (D *ᵥ w) = 0 := by
    simp [D, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, heq]
  have hker := ((spectral_slack_posSemidef hA lam hmax).dotProduct_mulVec_zero_iff w).mp hzero
  have hwe : lam • w - A *ᵥ w = 0 := by
    simpa [D, sub_mulVec, smul_mulVec] using hker
  exact (sub_eq_zero.mp hwe).symm

/-- If a row is everywhere positive, no nonzero top eigenvector can vanish at that row. -/
theorem top_nonzero_at_positive_row {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ A i j) (hub : ι) (hhub : ∀ j, 0 < A hub j)
    (lam : ℝ) (hmax : ∀ i, hA.eigenvalues i ≤ lam)
    (v : ι → ℝ) (hv : A *ᵥ v = lam • v) (hnz : v ≠ 0) : v hub ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hnz
  have hj' : |v j| > 0 := abs_pos.mpr hj
  have hpos : 0 < (A *ᵥ (fun i => |v i|)) hub := by
    rw [mulVec_apply, dotProduct]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hnonneg hub i) (abs_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hhub j) hj'⟩
  have he := absolute_top_eigenvector hA hnonneg lam hmax v hv
  rw [he] at hpos
  intro hzero
  simp [hzero] at hpos

/-- Evaluation at a positive row is injective on the top eigenspace. -/
theorem top_eigenvectors_equal_of_coordinate {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ A i j) (hub : ι) (hhub : ∀ j, 0 < A hub j)
    (lam : ℝ) (hmax : ∀ i, hA.eigenvalues i ≤ lam)
    (u v : ι → ℝ) (hu : A *ᵥ u = lam • u) (hv : A *ᵥ v = lam • v)
    (he : u hub = v hub) : u = v := by
  by_contra hn
  have hsub : A *ᵥ (u-v) = lam • (u-v) := by
    rw [mulVec_sub, hu, hv, smul_sub]
  have htop := top_nonzero_at_positive_row hA hnonneg hub hhub lam hmax (u-v) hsub
    (sub_ne_zero.mpr hn)
  exact htop (by simp [he])

/-- A top eigenvector cannot exhibit an opposite-sign pair at an all-positive row. -/
theorem top_excludes_opposite_pair {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hnonneg : ∀ i j, 0 ≤ A i j) (hub alt : ι) (hhub : ∀ j, 0 < A hub j)
    (lam : ℝ) (hmax : ∀ i, hA.eigenvalues i ≤ lam)
    (v : ι → ℝ) (hv : A *ᵥ v = lam • v) (hflip : v alt = -v hub) : v = 0 := by
  by_contra hn
  have hvhub := top_nonzero_at_positive_row hA hnonneg hub hhub lam hmax v hv hn
  let w : ι → ℝ := fun i => |v i|
  let c : ℝ := v hub / |v hub|
  have ha : A *ᵥ w = lam • w := absolute_top_eigenvector hA hnonneg lam hmax v hv
  have hc : A *ᵥ (c • w) = lam • (c • w) := by rw [Matrix.mulVec_smul, ha, smul_comm]
  have he : v hub = (c • w) hub := by
    change v hub = (v hub / |v hub|) * |v hub|
    exact (div_mul_cancel₀ _ (abs_ne_zero.mpr hvhub)).symm
  have heq := top_eigenvectors_equal_of_coordinate hA hnonneg hub hhub lam hmax v (c • w) hv hc he
  have halt : v alt = c * |v alt| := congr_fun heq alt
  have hh : v hub = c * |v hub| := congr_fun heq hub
  rw [hflip, abs_neg] at halt
  apply hvhub
  linarith


end OMA.BooleanGrowth

namespace OMA.BooleanGrowth

open Polynomial UniqueFactorizationMonoid

private theorem eval_eq_zero_of_dvd (x : ℝ) {f g : ℚ[X]} (h : f ∣ g)
    (he : Polynomial.aeval x f = 0) : Polynomial.aeval x g = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, he, zero_mul]

private theorem fresh_minpoly (P Q : ℚ[X]) (hQ : Q.Monic) (x : ℝ)
    (hnew : Polynomial.aeval x Q = 0) (hold : Polynomial.aeval x P ≠ 0) :
    minpoly ℚ x ∈ (normalizedFactors Q).toFinset \ (normalizedFactors P).toFinset := by
  classical
  have hi : IsIntegral ℚ x := ⟨Q, hQ, hnew⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Multiset.mem_toFinset.mpr ?_, ?_⟩
  · exact (Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mpr
      ⟨minpoly.irreducible hi, minpoly.monic hi, minpoly.dvd ℚ x hnew⟩
  · intro hm
    exact hold (eval_eq_zero_of_dvd x (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hm))
      (minpoly.aeval ℚ x))

/-- A real root of the new characteristic polynomial outside a rational invariant sector,
and a real root in that sector, give two distinct new rational factors if neither root
is in the old characteristic polynomial. -/
theorem two_new_factors_of_sector_roots (P Q R : ℚ[X]) (hQ : Q.Monic)
    (x y : ℝ) (hx : Polynomial.aeval x Q = 0) (hyQ : Polynomial.aeval y Q = 0)
    (hy : Polynomial.aeval y R = 0)
    (hxP : Polynomial.aeval x P ≠ 0) (hyP : Polynomial.aeval y P ≠ 0)
    (hxR : Polynomial.aeval x R ≠ 0) :
    2 ≤ ((normalizedFactors Q).toFinset \ (normalizedFactors P).toFinset).card := by
  classical
  apply Finset.one_lt_card_iff.mpr
  refine ⟨minpoly ℚ x, minpoly ℚ y, fresh_minpoly P Q hQ x hx hxP,
    fresh_minpoly P Q hQ y hyQ hyP, ?_⟩
  intro hm
  apply hxR
  have hdiv : minpoly ℚ x ∣ R := hm.symm ▸ minpoly.dvd ℚ y hy
  exact eval_eq_zero_of_dvd x hdiv (minpoly.aeval ℚ x)


end OMA.BooleanGrowth

namespace OMA.BooleanGrowth

open Matrix
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rational or real compression onto the minus space of an involution, represented on
the original index type. The extra symmetric coordinates are in its zero eigenspace. -/
def minusSector {F : Type*} [Field F] (A : Matrix ι ι F) (e : ι ≃ ι) : Matrix ι ι F :=
  (1 / 2 : F) • (A - A.submatrix id e)

omit [Fintype ι] [DecidableEq ι] in
theorem minusSector_apply {F : Type*} [Field F] (A : Matrix ι ι F) (e : ι ≃ ι) (i j : ι) :
    minusSector A e i j = (1 / 2) * (A i j - A i (e j)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem minusSector_map (A : Matrix ι ι ℚ) (e : ι ≃ ι) :
    (minusSector A e).map (algebraMap ℚ ℝ) =
      minusSector (A.map (algebraMap ℚ ℝ)) e := by
  ext i j
  simp only [minusSector_apply, Matrix.map_apply, map_mul, map_sub, map_div₀, map_one, map_ofNat]

omit [Fintype ι] [DecidableEq ι] in
private theorem cross_symm {F : Type*} {A : Matrix ι ι F} {e : ι ≃ ι}
    (hh : Function.Involutive e) (hcomm : ∀ i j, A (e i) (e j) = A i j)
    (i j : ι) : A (e i) j = A i (e j) := by
  simpa only [hh j] using hcomm i (e j)

omit [Fintype ι] [DecidableEq ι] in
theorem minusSector_hermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (e : ι ≃ ι)
    (hh : Function.Involutive e) (hcomm : ∀ i j, A (e i) (e j) = A i j) :
    (minusSector A e).IsHermitian := by
  have hsym (i j : ι) : A j i = A i j := by
    simpa [conjTranspose_apply] using congrArg (fun B : Matrix ι ι ℝ => B i j) hA
  ext i j
  simp only [conjTranspose_apply, star_trivial, minusSector_apply]
  rw [hsym i j, hsym (e i) j, cross_symm hh hcomm]

omit [DecidableEq ι] in
theorem minusSector_mulVec_of_anti (A : Matrix ι ι ℝ) (e : ι ≃ ι)
    (hh : Function.Involutive e) (v : ι → ℝ) (hv : ∀ i, v (e i) = -v i) :
    (minusSector A e) *ᵥ v = A *ᵥ v := by
  have h : v ∘ e.symm = -v := by
    funext i
    change v (e.symm i) = -v i
    have hs' : e.symm i = e i := by
      apply e.injective
      rw [e.apply_symm_apply, hh]
    rw [hs', hv]
  rw [minusSector, smul_mulVec, sub_mulVec, submatrix_mulVec_equiv, h, mulVec_neg]
  change (1 / 2 : ℝ) • (A *ᵥ v - -(A *ᵥ v)) = A *ᵥ v
  rw [sub_neg_eq_add, ← two_smul ℝ]
  rw [smul_smul, one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0), one_smul]

omit [DecidableEq ι] in
theorem minusSector_eigenvector_is_anti {A : Matrix ι ι ℝ} (e : ι ≃ ι)
    (hh : Function.Involutive e) (hcomm : ∀ i j, A (e i) (e j) = A i j)
    (v : ι → ℝ) (lam : ℝ) (hlam : lam ≠ 0) (hv : (minusSector A e) *ᵥ v = lam • v) :
    ∀ i, v (e i) = -v i := by
  intro i
  have hr (j : ι) : minusSector A e (e i) j = -(minusSector A e i j) := by
    rw [minusSector_apply, minusSector_apply, cross_symm hh hcomm, hcomm]
    ring
  have hmul : ((minusSector A e) *ᵥ v) (e i) = -((minusSector A e) *ᵥ v) i := by
    simp only [mulVec_apply, dotProduct, Matrix.row, hr, neg_mul, Finset.sum_neg_distrib]
  rw [hv] at hmul
  apply mul_left_cancel₀ hlam
  simpa only [Pi.smul_apply, smul_eq_mul, mul_neg] using hmul

/-- A spectral lower bound bounds every Rayleigh numerator from below. -/
theorem quadratic_ge_of_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, lam ≤ hA.eigenvalues i) (v : ι → ℝ) :
    lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  let U := hA.eigenvectorUnitary
  let Δ : Matrix ι ι ℝ := diagonal fun i => hA.eigenvalues i - lam
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hd : Δ.PosSemidef := posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hlam i)
  have hd' : Δ = diagonal hA.eigenvalues - lam • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Δ]
    · simp [Δ, hij]
  have hA' : A = e (diagonal hA.eigenvalues) := by
    simpa [e, U] using hA.spectral_theorem
  have he : e Δ = A - lam • 1 := by
    rw [hd', map_sub, map_smul, map_one, ← hA']
  have hp : (A - lam • (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [← he]
    simpa [e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
  have h := hp.dotProduct_mulVec_nonneg v
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using h


end OMA.BooleanGrowth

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

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

/-- The real form of the actual rational matrix in the problem. -/
theorem official_matrix_eq (n : ℕ) :
    (OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) = setBoolean n := by
  ext i j
  simp only [OMA.S_mo_369515.M, OMA.S_mo_369515.C, setBoolean, setZeta, Matrix.map_apply,
    Matrix.add_apply, Matrix.transpose_apply, map_add]
  split_ifs <;> norm_num

theorem official_abs_eigenvalue_le (n : ℕ) {x : Finset (Fin n) → ℝ} {eigenvalue : ℝ}
    (hx : x ≠ 0)
    (heig : (OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ x = eigenvalue • x) :
    |eigenvalue| ≤ 2 * golden ^ n := by
  rw [official_matrix_eq] at heig
  exact abs_set_eigenvalue_le n hx heig

theorem exists_official_antisymmetric_rayleigh_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ ((OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ w)) / (w ⬝ᵥ w) <
        -2 * golden ^ (n - 2) := by
  rw [official_matrix_eq]
  exact exists_set_antisymmetric_rayleigh_lt hn

theorem exists_official_symmetric_rayleigh_gt (n : ℕ) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = w s) ∧
      golden ^ n < (w ⬝ᵥ ((OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ w)) / (w ⬝ᵥ w) := by
  rw [official_matrix_eq]
  exact exists_set_symmetric_rayleigh_gt n


end BooleanZeta.Antisym

namespace OMA.BooleanGrowth

open Matrix UniqueFactorizationMonoid
open OMA.S_mo_369515 BooleanZeta.Antisym
open scoped Matrix

private noncomputable def actualReal (n : ℕ) : Matrix (Layer n) (Layer n) ℝ :=
  (M n).map (algebraMap ℚ ℝ)

private theorem actual_hermitian (n : ℕ) : (actualReal n).IsHermitian := by
  rw [actualReal, official_matrix_eq]
  ext i j
  simp [setBoolean, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, add_comm]

private theorem actual_nonneg (n : ℕ) (i j : Layer n) : 0 ≤ actualReal n i j := by
  rw [actualReal, official_matrix_eq]
  simp only [setBoolean, Matrix.add_apply, Matrix.transpose_apply, setZeta]
  split_ifs <;> norm_num

private theorem actual_hub_positive (n : ℕ) (j : Layer n) : 0 < actualReal n ∅ j := by
  rw [actualReal, official_matrix_eq]
  simp only [setBoolean, Matrix.add_apply, Matrix.transpose_apply, setZeta,
    Finset.empty_subset, if_true]
  split_ifs <;> norm_num

private def subsetComplement (n : ℕ) : Layer n ≃ Layer n :=
  ⟨fun i => iᶜ, fun i => iᶜ, compl_compl, compl_compl⟩

private theorem subsetComplement_involution (n : ℕ) :
    Function.Involutive (subsetComplement n) :=
  (subsetComplement n).left_inv

private theorem actual_complement_invariance (n : ℕ) (i j : Layer n) :
    actualReal n (subsetComplement n i) (subsetComplement n j) = actualReal n i j := by
  rw [actualReal, official_matrix_eq]
  simp only [subsetComplement, Equiv.coe_fn_mk, setBoolean, Matrix.add_apply,
    Matrix.transpose_apply, setZeta, Finset.compl_subset_compl]
  exact add_comm _ _

private theorem actual_old_exclusion (n : ℕ) (x : ℝ) (hx : 2 * golden ^ n < |x|) :
    Polynomial.aeval x (M n).charpoly ≠ 0 := by
  intro h
  let ha := actual_hermitian n
  obtain ⟨j, hj⟩ := (charpoly_real_eval_zero_iff ha x).mp h
  let v : Layer n → ℝ := ⇑(ha.eigenvectorBasis j)
  have hvnz : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| ha.eigenvectorBasis.orthonormal.ne_zero j
  have hv : actualReal n *ᵥ v = x • v := hj ▸ ha.mulVec_eigenvectorBasis j
  exact (not_le_of_gt hx) (official_abs_eigenvalue_le n hvnz hv)

private theorem golden_sq_gt_two : (2:ℝ) < golden ^ 2 := by
  have h := (div_lt_iff₀ (pow_pos golden_pos 2)).mp reciprocal_golden_sq_lt
  linarith

/-- The two distinct new rational factors above the finite initial range. -/
theorem two_new_factors_of_large_dimension (n : ℕ) (hn : 16 ≤ n+2) :
    2 ≤ ((normalizedFactors (M (n+2)).charpoly).toFinset \
      (normalizedFactors (M n).charpoly).toFinset).card := by
  classical
  let m := n+2
  let A := actualReal m
  let hA := actual_hermitian m
  let e := subsetComplement m
  let he := subsetComplement_involution m
  let hcomm := actual_complement_invariance m
  let H := minusSector (M m) e
  let B := H.map (algebraMap ℚ ℝ)
  have hBA : B = minusSector A e := minusSector_map (M m) e
  let hB : B.IsHermitian := hBA.symm ▸ minusSector_hermitian hA e he hcomm
  obtain ⟨ix, _, hix⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  let x := hA.eigenvalues ix
  have hxmax (i : Layer m) : hA.eigenvalues i ≤ x := hix i (Finset.mem_univ i)
  obtain ⟨iy, _, hiy⟩ := Finset.exists_min_image Finset.univ hB.eigenvalues Finset.univ_nonempty
  let y := hB.eigenvalues iy
  have hymin (i : Layer m) : y ≤ hB.eigenvalues i := hiy i (Finset.mem_univ i)
  have hlarge_x : 2 * golden ^ n < x := by
    obtain ⟨w, hw, _, hRay⟩ := exists_official_symmetric_rayleigh_gt m
    have hp : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hw
    have hbound := quadratic_le_of_eigenvalues_le hA x hxmax w
    calc
      _ < golden ^ m := by
        change 2 * golden ^ n < golden ^ (n+2)
        rw [pow_add, mul_comm (golden ^ n)]
        exact mul_lt_mul_of_pos_right golden_sq_gt_two (pow_pos golden_pos _)
      _ < (w ⬝ᵥ (A *ᵥ w)) / (w ⬝ᵥ w) := hRay
      _ ≤ _ := (div_le_iff₀ hp).mpr hbound
  have hlarge_y : y < -2 * golden ^ n := by
    obtain ⟨w, hw, hanti, hRay⟩ := exists_official_antisymmetric_rayleigh_lt hn
    have hp : 0 < w ⬝ᵥ w := by
      simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hw
    have hbound := quadratic_ge_of_le_eigenvalues hB y hymin w
    have hW : (minusSector A e) *ᵥ w = A *ᵥ w :=
      minusSector_mulVec_of_anti A e he w hanti
    rw [hBA, hW] at hbound
    have hyRay : y ≤ (w ⬝ᵥ (A *ᵥ w)) / (w ⬝ᵥ w) := (le_div_iff₀ hp).mpr hbound
    change (w ⬝ᵥ (A *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (m - 2) at hRay
    have hm : m - 2 = n := by dsimp [m]; omega
    rw [hm] at hRay
    exact hyRay.trans_lt hRay
  have hpow : 0 < golden ^ n := pow_pos golden_pos n
  have hxpos : 0 < x := by linarith
  have hyneg : y < 0 := by linarith
  have lift_nonzero (s : ℝ) (hs : s ≠ 0) (v : Layer m → ℝ) (hv : B *ᵥ v = s • v) :
      A *ᵥ v = s • v ∧ ∀ i, v (e i) = -v i := by
    rw [hBA] at hv
    have ha := minusSector_eigenvector_is_anti e he hcomm v s hs hv
    rw [minusSector_mulVec_of_anti A e he v ha] at hv
    exact ⟨hv, ha⟩
  have xQ : Polynomial.aeval x (M m).charpoly = 0 :=
    (charpoly_real_eval_zero_iff hA x).mpr ⟨ix, rfl⟩
  have yR : Polynomial.aeval y H.charpoly = 0 :=
    (charpoly_real_eval_zero_iff hB y).mpr ⟨iy, rfl⟩
  have yQ : Polynomial.aeval y (M m).charpoly = 0 := by
    let v : Layer m → ℝ := ⇑(hB.eigenvectorBasis iy)
    have hvnz : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 <| hB.eigenvectorBasis.orthonormal.ne_zero iy
    have hv : B *ᵥ v = y • v := hB.mulVec_eigenvectorBasis iy
    have hlift := (lift_nonzero y (ne_of_lt hyneg) v hv).1
    have heig : Module.End.HasEigenvalue (Matrix.toLin' A) y := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      exact ⟨Module.End.mem_eigenspace_iff.mpr hlift, hvnz⟩
    change Polynomial.eval₂ (algebraMap ℚ ℝ) y (M m).charpoly = 0
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map]
    have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' A) y).mp heig
    rw [Matrix.charpoly_toLin'] at hr
    change A.charpoly.IsRoot y
    exact hr
  have xR : Polynomial.aeval x H.charpoly ≠ 0 := by
    intro hx
    obtain ⟨i, hi⟩ := (charpoly_real_eval_zero_iff hB x).mp hx
    let v : Layer m → ℝ := ⇑(hB.eigenvectorBasis i)
    have hvnz : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 <| hB.eigenvectorBasis.orthonormal.ne_zero i
    have hv : B *ᵥ v = x • v := hi ▸ hB.mulVec_eigenvectorBasis i
    obtain ⟨hlift, ha⟩ := lift_nonzero x (ne_of_gt hxpos) v hv
    have hz := top_excludes_opposite_pair hA (actual_nonneg m) ∅ (e ∅)
      (actual_hub_positive m) x hxmax v hlift (ha ∅)
    exact hvnz hz
  have xP := actual_old_exclusion n x (by rwa [abs_of_pos hxpos])
  have yP := actual_old_exclusion n y (by rw [abs_of_neg hyneg]; linarith)
  exact two_new_factors_of_sector_roots (M n).charpoly (M m).charpoly H.charpoly
    (Matrix.charpoly_monic _) x y xQ yQ yR xP yP xR

/-- The exact lower-step conclusion, restricted only by the finite initial range. -/
theorem two_new_factors_large (n : ℕ) (hn : 14 ≤ n) :
    let fresh := (normalizedFactors (M (n+2)).charpoly).toFinset \
      (normalizedFactors (M n).charpoly).toFinset
    ∃ p ∈ fresh, ∃ q ∈ fresh, p ≠ q := by
  dsimp only
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    Finset.one_lt_card_iff.mp (two_new_factors_of_large_dimension n (by omega))
  exact ⟨p, hp, q, hq, hpq⟩


end OMA.BooleanGrowth

#print axioms OMA.BooleanGrowth.factorSet_card_strict_add_two
#print axioms OMA.BooleanGrowth.two_new_factors_large
