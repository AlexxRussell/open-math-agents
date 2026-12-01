import Mathlib
import OMAStatements.S_mo_369515

/-!
# A lower bound for the rational factor count of the Boolean zeta matrix

A symmetric tensor trial gives the larger matrix an eigenvalue beyond the old
spectral interval. A second trial lies in the minus space of complementation.
The symmetric-sector lower bound and strict descent in the minus sector show
that its negative eigenvalue is new. The rational minus compression separates
the minimal polynomials of the two new eigenvalues. Exact rational
certificates cover the initial cases. The old factors persist when two
coordinates are added, giving at least `n + 1` distinct factors in degree `n`.

Source: https://mathoverflow.net/questions/369515
-/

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

end

end OMA.BooleanNesting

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

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

noncomputable def leftFrame : Matrix (Fin 2) (Fin 2) ℝ :=
  !![golden / normalizer, -1 / normalizer; 1 / normalizer, golden / normalizer]

noncomputable def rightFrame : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / normalizer, -golden / normalizer; golden / normalizer, 1 / normalizer]

noncomputable def singularValues (i : Fin 2) : ℝ := if i = 0 then golden else golden⁻¹

private theorem normalizer_positive : 0 < normalizer := by unfold normalizer; positivity
private theorem normalizer_sq_eq : normalizer ^ 2 = 1 + golden ^ 2 := Real.sq_sqrt (by positivity)
private theorem golden_sq_eq : golden ^ 2 = golden + 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold golden
  nlinarith

private theorem golden_ge_one : 1 ≤ golden := by
  have h : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold golden
  linarith

theorem leftFrame_orthogonal : leftFrame * leftFrame.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftFrame, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [normalizer_positive.ne']
  all_goals rw [normalizer_sq_eq]
  all_goals ring

theorem rightFrame_orthogonal : rightFrame * rightFrame.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightFrame, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [normalizer_positive.ne']
  all_goals rw [normalizer_sq_eq]
  all_goals ring

theorem shear_rightFrame : shear * rightFrame = leftFrame * Matrix.diagonal singularValues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shear, leftFrame, rightFrame, singularValues, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [normalizer_positive.ne', golden_pos.ne']
  all_goals nlinarith [golden_sq_eq]

theorem shear_svd : shear = leftFrame * Matrix.diagonal singularValues * rightFrame.transpose := by
  rw [← shear_rightFrame, Matrix.mul_assoc, rightFrame_orthogonal, Matrix.mul_one]

theorem tensorMat_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorMat n (A * B) = tensorMat n A * tensorMat n B := by
  ext x z
  simp only [tensorMat, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2))), Fintype.piFinset_univ]

theorem tensorMat_diagonal (n : ℕ) (a : Fin 2 → ℝ) :
    tensorMat n (Matrix.diagonal a) = Matrix.diagonal (tensorVec n a) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorMat, tensorVec]
  · rw [Matrix.diagonal_apply_ne _ h, tensorMat]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem tensorMat_one (n : ℕ) : tensorMat n (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have hvec : tensorVec n (1 : Fin 2 → ℝ) = 1 := by
    funext x
    simp [tensorVec]
  have h2 : Matrix.diagonal (1 : Fin 2 → ℝ) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [← h2, tensorMat_diagonal, hvec]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem tensorMat_orthogonal (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A * A.transpose = 1) :
    tensorMat n A * (tensorMat n A).transpose = 1 := by
  rw [tensorMat_transpose, ← tensorMat_mul, hA, tensorMat_one]

theorem tensor_shear_svd (n : ℕ) :
    booleanZeta n = tensorMat n leftFrame * Matrix.diagonal (tensorVec n singularValues) *
      (tensorMat n rightFrame).transpose := by
  rw [← tensor_shear_eq_zeta, shear_svd, tensorMat_mul, tensorMat_mul, tensorMat_diagonal,
    ← tensorMat_transpose]


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

private theorem sv_pos (i : Fin 2) : 0 < singularValues i := by
  unfold singularValues
  split
  · exact golden_pos
  · exact inv_pos.mpr golden_pos

private theorem sv_le_golden (i : Fin 2) : singularValues i ≤ golden := by
  unfold singularValues
  split
  · rfl
  · have hp : 1 ≤ golden := by
      unfold golden
      have h : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    exact ((inv_le_one₀ golden_pos).2 hp).trans hp

private theorem smaller_singularValue {n : ℕ} (hn : 2 ≤ n) (x : Bits n) (hx : x ≠ 0) :
    tensorVec n singularValues x ≤ golden ^ (n - 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hiv : x i ≠ 0 := hi
  rw [tensorVec, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
    singularValues, if_neg hiv]
  have hp : (∏ j ∈ Finset.univ.erase i, singularValues (x j)) ≤ golden ^ (n - 1) := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, golden :=
        Finset.prod_le_prod (fun j _ => (sv_pos (x j)).le) (fun j _ => sv_le_golden (x j))
      _ = _ := by simp
  calc
    _ ≤ golden ^ (n - 1) * golden⁻¹ :=
      mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr golden_pos.le)
    _ = _ := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      field_simp [golden_pos.ne']

private theorem orthogonal_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A * A.transpose = 1) (w : ι → ℝ) :
    (A.transpose *ᵥ w) ⬝ᵥ (A.transpose *ᵥ w) = w ⬝ᵥ w := by
  calc
    _ = w ⬝ᵥ (A *ᵥ (A.transpose *ᵥ w)) :=
      Matrix.dotProduct_transpose_mulVec A (A.transpose *ᵥ w) w
    _ = _ := by rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

private theorem dot_top_equal (n : ℕ) (w : Bits n → ℝ) (hw : ∀ x, w (complement x) = w x) :
    ((tensorMat n leftFrame).transpose *ᵥ w) 0 =
      ((tensorMat n rightFrame).transpose *ᵥ w) 0 := by
  have hu (i : Fin 2) : leftFrame i 0 = u i := by fin_cases i <;> rfl
  have hv (i : Fin 2) : rightFrame i 0 = v i := by fin_cases i <;> rfl
  have huv (i : Fin 2) : v (Fin.rev i) = u i := by fin_cases i <;> rfl
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, tensorMat, Pi.zero_apply, hu, hv]
  let e : Bits n ≃ Bits n :=
    ⟨complement, complement, fun x => funext fun j => Fin.rev_rev (x j),
      fun x => funext fun j => Fin.rev_rev (x j)⟩
  apply Fintype.sum_equiv e
  intro x
  change (∏ j, u (x j)) * w x = (∏ j, v (Fin.rev (x j))) * w (complement x)
  simp only [huv, hw]

/-- On the complement-symmetric sector the rank-one term is nonnegative.
The remaining singular values contribute at most `φ^(n-2)` per shear. -/
theorem symmetric_old_quadratic_bound {n : ℕ} (hn : 2 ≤ n) (w : Bits n → ℝ)
    (hw : ∀ x, w (complement x) = w x) :
    (-2 * golden ^ (n - 2)) * (w ⬝ᵥ w) ≤
      w ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ w) := by
  let a := (tensorMat n leftFrame).transpose *ᵥ w
  let b := (tensorMat n rightFrame).transpose *ᵥ w
  let d := tensorVec n singularValues
  let g := golden ^ (n - 2)
  have hG : 0 ≤ g := pow_nonneg golden_pos.le _
  have ha : a ⬝ᵥ a = w ⬝ᵥ w := orthogonal_dot _ (tensorMat_orthogonal n _ leftFrame_orthogonal) w
  have hb : b ⬝ᵥ b = w ⬝ᵥ w := orthogonal_dot _ (tensorMat_orthogonal n _ rightFrame_orthogonal) w
  have ha0 : a 0 = b 0 := dot_top_equal n w hw
  have hd (x : Bits n) : 0 ≤ d x :=
    Finset.prod_nonneg fun j _ => (sv_pos (x j)).le
  have hq : w ⬝ᵥ (booleanZeta n *ᵥ w) = a ⬝ᵥ (Matrix.diagonal d *ᵥ b) := by
    rw [tensor_shear_svd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [← Matrix.transpose_transpose (tensorMat n leftFrame), Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  have hpoint (x : Bits n) : -(g / 2) * (a x ^ 2 + b x ^ 2) ≤ a x * (d x * b x) := by
    by_cases hx : x = 0
    · subst x
      rw [ha0]
      have hleft : -(g / 2) * (b 0 ^ 2 + b 0 ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact hleft.trans (by nlinarith [mul_nonneg (hd 0) (sq_nonneg (b 0))])
    · have hsmall : d x ≤ g := smaller_singularValue hn x hx
      have h1 : -(g / 2) * (a x ^ 2 + b x ^ 2) ≤ -(d x / 2) * (a x ^ 2 + b x ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 0 ≤ d x * ((a x + b x) ^ 2) := mul_nonneg (hd x) (sq_nonneg _)
      exact h1.trans (by nlinarith)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  have hbound : -g * (w ⬝ᵥ w) ≤ w ⬝ᵥ (booleanZeta n *ᵥ w) := by
    have hleft : (∑ x, -(g / 2) * (a x ^ 2 + b x ^ 2)) = -g * (w ⬝ᵥ w) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [pow_two]
      change -(g / 2) * ((a ⬝ᵥ a) + (b ⬝ᵥ b)) = _
      rw [ha, hb]
      ring
    have hright : (∑ x, a x * (d x * b x)) = w ⬝ᵥ (booleanZeta n *ᵥ w) := by
      rw [hq]
      simp only [dotProduct, Matrix.mulVec_diagonal]
    simpa only [hleft, hright] using hsum
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec]
  change (-2 * g) * (w ⬝ᵥ w) ≤ _
  linarith

theorem symmetric_set_old_quadratic_bound {n : ℕ} (hn : 2 ≤ n) (w : Finset (Fin n) → ℝ)
    (hw : ∀ s, w sᶜ = w s) :
    (-2 * golden ^ (n - 2)) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (setBoolean n *ᵥ w) := by
  let e := bitsSubsetEquiv n
  have hrev (x : Bits n) : e (complement x) = (e x)ᶜ := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change complement x = bitsOfSubset (e x)ᶜ
    rw [bitsOfSubset_compl]
    exact congrArg complement (e.symm_apply_apply x).symm
  have hv (x : Bits n) : (w ∘ e) (complement x) = (w ∘ e) x := by
    simp only [Function.comp_apply, hrev, hw]
  have hcomp : (w ∘ e) ∘ e.symm = w := by
    funext s
    simp [Function.comp_def]
  rw [← hcomp, set_norm_reindex, set_quadratic_reindex]
  exact symmetric_old_quadratic_bound hn _ hv



end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

private theorem denominator_pos {n : ℕ} (hn : 0 < n) : 0 < 1 - correlation ^ n := by
  have hs : correlation < 1 := by
    unfold correlation
    have hs : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact (div_lt_one (by positivity)).2 hs
  exact sub_pos.mpr (pow_lt_one₀ correlation_pos.le hs hn.ne')

private theorem lower_pairing_ge : (7 / 10 : ℝ) ≤ lower_pairing := by
  have hsq : golden ^ 2 = golden + 1 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    unfold golden
    nlinarith
  have hphi : golden ≤ 3 := by
    unfold golden
    have hs : (√5 : ℝ) < 5 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    linarith
  have he : (1 + golden ^ 2) * golden = 3 * golden + 1 := by
    rw [hsq]
    linear_combination hsq
  rw [lower_pairing, he]
  apply (le_div_iff₀ (by have := golden_pos; positivity)).2
  linarith

private theorem phi_four_reciprocal : 2 / golden ^ 4 < (3 / 10 : ℝ) := by
  have hsq : (13 / 5 : ℝ) < golden ^ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hroot : (11 / 5 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold golden
    nlinarith
  have hp : (13 / 5 : ℝ) ^ 2 < (golden ^ 2) ^ 2 := by
    apply pow_lt_pow_left₀ hsq (by norm_num) (by decide)
  rw [← pow_mul] at hp
  apply (div_lt_iff₀ (pow_pos golden_pos _)).2
  linarith

private theorem ratio_lt {n : ℕ} (hn : 7 ≤ n) :
    (2 * correlation ^ n - 1 - lower_pairing ^ n) / (1 - correlation ^ n) < -3 / 10 := by
  have hdenom := denominator_pos (show 0 < n by omega)
  apply (div_lt_iff₀ hdenom).2
  rcases eq_or_lt_of_le hn with he | ht
  · subst n
    have hs : correlation ≤ (179 / 200 : ℝ) := by
      by_contra! h
      have h' := pow_lt_pow_left₀ h (by norm_num) (by decide : 2 ≠ 0)
      rw [correlation_sq] at h'
      norm_num at h'
    have hq : correlation ^ 7 ≤ (4 / 5 : ℝ) ^ 3 * (179 / 200) := by
      rw [show (7 : ℕ) = 2 * 3 + 1 by decide, pow_add, pow_mul, correlation_sq, pow_one]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have hd := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 10) lower_pairing_ge 7
    norm_num at hq hd
    linarith
  · have hq : correlation ^ n ≤ (4 / 5 : ℝ) ^ 4 := by
      calc
        _ ≤ correlation ^ 8 := pow_le_pow_of_le_one correlation_pos.le correlation_le_one (by omega)
        _ = _ := by rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, correlation_sq]
    have hd := pow_nonneg lower_pairing_pos.le n
    norm_num at hq
    linarith

/-- The same antisymmetric trial already beats the rank-one-corrected symmetric threshold at n=7. -/
theorem refined_scalar_lt {n : ℕ} (hn : 7 ≤ n) :
    (2 * correlation ^ n - 1 - lower_pairing ^ n) * golden ^ n / (1 - correlation ^ n) <
      -2 * golden ^ (n - 4) := by
  have hp := pow_pos golden_pos n
  calc
    _ = ((2 * correlation ^ n - 1 - lower_pairing ^ n) / (1 - correlation ^ n)) * golden ^ n := by ring
    _ < (-3 / 10 : ℝ) * golden ^ n := mul_lt_mul_of_pos_right (ratio_lt hn) hp
    _ < -(2 / golden ^ 4) * golden ^ n :=
      mul_lt_mul_of_pos_right (by linarith [phi_four_reciprocal]) hp
    _ = _ := by
      rw [show golden ^ n = golden ^ (n - 4) * golden ^ 4 by rw [← pow_add]; congr 1; omega]
      field_simp [golden_pos.ne']

/-- For n >= 7, the explicit antisymmetric vector beats the older symmetric-block threshold. -/
theorem refined_rayleigh_lt {n : ℕ} (hn : 7 ≤ n) :
    let w := tensorDiff n u v
    (w ⬝ᵥ ((booleanZeta n + (booleanZeta n).transpose) *ᵥ w)) / (w ⬝ᵥ w) <
      -2 * golden ^ (n - 4) := by
  dsimp only
  rw [← tensor_shear_eq_zeta, tensorDiff_quadratic, tensorDiff_norm_sq n u v u_unit v_unit, u_dot_v,
      u_shear_u, u_shear_v, v_shear_u, v_shear_v]
  have hden : (1 - correlation ^ n) ≠ 0 := (denominator_pos (by omega)).ne'
  have he : 2 * ((golden * correlation) ^ n - golden ^ n - (golden * lower_pairing) ^ n +
      (golden * correlation) ^ n) / (2 * (1 - correlation ^ n)) =
      (2 * correlation ^ n - 1 - lower_pairing ^ n) * golden ^ n / (1 - correlation ^ n) := by
    simp only [mul_pow]
    field_simp [hden]
    ring
  rw [he]
  exact refined_scalar_lt hn

theorem exists_set_refined_antisymmetric_rayleigh_lt {n : ℕ} (hn : 7 ≤ n) :
    ∃ w : Finset (Fin n) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean n *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (n - 4) := by
  let v := tensorDiff n u v
  let e := bitsSubsetEquiv n
  refine ⟨v ∘ e.symm, ?_, ?_, ?_⟩
  · intro hzero
    have hd : 0 < 1 - correlation ^ n := denominator_pos (by omega)
    have hv : 0 < v ⬝ᵥ v := by
      dsimp [v]
      rw [tensorDiff_norm_sq n u BooleanZeta.Antisym.v u_unit v_unit, u_dot_v]
      positivity
    rw [← set_norm_reindex n v, hzero, zero_dotProduct] at hv
    exact (lt_irrefl 0) hv
  · intro s
    exact (congrArg v (bitsOfSubset_compl s)).trans (trial_complement n _)
  · rw [set_quadratic_reindex n v, set_norm_reindex n v]
    exact refined_rayleigh_lt hn



end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open OMA.BooleanNesting OMA.BooleanGrowth
open Matrix
open scoped BigOperators Matrix Kronecker

private abbrev SetsAntisymNested (n : ℕ) := Finset (Fin n)

private noncomputable def splitOrderIso (n : ℕ) : SetsAntisymNested (n+2) ≃o SetsAntisymNested n × SetsAntisymNested 2 where
  toEquiv := splitSubset n
  map_rel_iff' := by
    intro s t
    have h := splitSubset_symm_subset n (splitSubset n s) (splitSubset n t)
    simpa only [Prod.le_def, Equiv.symm_apply_apply] using h.symm

private theorem split_compl (n : ℕ) (x : SetsAntisymNested (n+2)) :
    splitSubset n xᶜ = ((splitSubset n x).1ᶜ, (splitSubset n x).2ᶜ) :=
  map_compl' (splitOrderIso n) x

private theorem split_zeta (n : ℕ) :
    (setZeta (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm =
      setZeta n ⊗ₖ setZeta 2 := by
  ext ⟨s,a⟩ ⟨t,b⟩
  simp only [setZeta, submatrix_apply, kronecker_apply, splitSubset_symm_subset]
  split_ifs <;> simp_all

private theorem split_matrix (n : ℕ) :
    (setBoolean (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm =
      setZeta n ⊗ₖ setZeta 2 + (setZeta n).transpose ⊗ₖ (setZeta 2).transpose := by
  change (setZeta (n+2)).submatrix (splitSubset n).symm (splitSubset n).symm +
    (setZeta (n+2)).transpose.submatrix (splitSubset n).symm (splitSubset n).symm = _
  rw [← Matrix.transpose_submatrix, split_zeta, kroneckerMap_transpose]

private theorem one_weight_gt :
    (1 : SetsAntisymNested 2 → ℝ) ⬝ᵥ (1 : SetsAntisymNested 2 → ℝ) <
      (1 : SetsAntisymNested 2 → ℝ) ⬝ᵥ (setZeta 2 *ᵥ (1 : SetsAntisymNested 2 → ℝ)) := by
  simp only [dotProduct, Pi.one_apply, one_mul, Matrix.mulVec_apply, mul_one]
  have hdiag (i : SetsAntisymNested 2) : (1:ℝ) ≤ ∑ j : SetsAntisymNested 2, setZeta 2 i j := by
    have hs := Finset.single_le_sum (f := fun j : SetsAntisymNested 2 => setZeta 2 i j)
      (fun j _ => by rw [setZeta]; split <;> norm_num) (Finset.mem_univ i)
    simpa [setZeta] using hs
  have hempty : (1:ℝ) < ∑ j : SetsAntisymNested 2, setZeta 2 ∅ j := by
    norm_num [setZeta, Fintype.card_finset, Fintype.card_fin]
  exact Finset.sum_lt_sum (fun i _ => hdiag i) ⟨∅, Finset.mem_univ _, hempty⟩

/-- A negative eigenvector in the minus sector in dimension n gives a strict smaller
Rayleigh trial in the minus sector two dimensions higher. -/
theorem exists_anti_trial_below_old_negative {n : ℕ} {a : ℝ} (ha : a < 0)
    {v : SetsAntisymNested n → ℝ} (hv : v ≠ 0) (hanti : ∀ x, v xᶜ = -v x)
    (he : setBoolean n *ᵥ v = a • v) :
    ∃ w : SetsAntisymNested (n+2) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean (n+2) *ᵥ w)) / (w ⬝ᵥ w) < a := by
  let ones : SetsAntisymNested 2 → ℝ := 1
  let w := tensorVector v ones
  let w' := w ∘ splitSubset n
  have hvpos : 0 < v ⬝ᵥ v := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hv
  have hones : ones ≠ 0 := by
    intro hz
    have hh := congr_fun hz ∅
    simp [ones] at hh
  have honespos : 0 < ones ⬝ᵥ ones := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hones
  have hw_norm : w' ⬝ᵥ w' = (v ⬝ᵥ v) * (ones ⬝ᵥ ones) := by
    rw [show w' = w ∘ splitSubset n by rfl, comp_equiv_dotProduct_comp_equiv]
    exact tensor_dotProduct _ _ _ _
  have hwpos : 0 < w' ⬝ᵥ w' := hw_norm ▸ mul_pos hvpos honespos
  have hwne : w' ≠ 0 := by
    intro hzero
    rw [hzero, zero_dotProduct] at hwpos
    exact (lt_irrefl _) hwpos
  refine ⟨w', hwne, ?_, ?_⟩
  · intro s
    simp only [w', Function.comp_apply, split_compl, w, tensorVector, ones, Pi.one_apply,
      mul_one, hanti]
  · apply (div_lt_iff₀ hwpos).2
    rw [hw_norm]
    have hsub : w ⬝ᵥ (((setBoolean (n+2)).submatrix (splitSubset n).symm
        (splitSubset n).symm) *ᵥ w) = w' ⬝ᵥ (setBoolean (n+2) *ᵥ w') := by
      simpa only [Equiv.symm_symm] using
        quadratic_submatrix_equiv (setBoolean (n+2)) (splitSubset n).symm w
    rw [← hsub, split_matrix]
    change (tensorVector v ones) ⬝ᵥ ((setZeta n ⊗ₖ setZeta 2 +
      (setZeta n).transpose ⊗ₖ (setZeta 2).transpose) *ᵥ tensorVector v ones) < _
    rw [quadratic_symmetric_kronecker, ← setBoolean, he, dotProduct_smul, smul_eq_mul]
    have hneg : a * (v ⬝ᵥ v) < 0 := mul_neg_of_neg_of_pos ha hvpos
    calc
      _ < (a * (v ⬝ᵥ v)) * (ones ⬝ᵥ ones) := mul_lt_mul_of_neg_left one_weight_gt hneg
      _ = _ := by ring


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped BigOperators Matrix

private abbrev SetsAntisymEigen (n : ℕ) := Finset (Fin n)

private theorem setBoolean_swap (n : ℕ) (s t : SetsAntisymEigen n) : setBoolean n s t = setBoolean n t s := by
  simp [setBoolean, Matrix.add_apply, Matrix.transpose_apply, add_comm]

private theorem setBoolean_compl (n : ℕ) (s t : SetsAntisymEigen n) :
    setBoolean n sᶜ tᶜ = setBoolean n s t := by
  simp [setBoolean, setZeta, Matrix.add_apply, Matrix.transpose_apply, add_comm]

theorem setBoolean_mulVec_compl (n : ℕ) (w : SetsAntisymEigen n → ℝ) (s : SetsAntisymEigen n) :
    (setBoolean n *ᵥ w) (sᶜ) = (setBoolean n *ᵥ (fun t => w (tᶜ))) s := by
  let e : SetsAntisymEigen n ≃ SetsAntisymEigen n := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  apply Fintype.sum_equiv e
  intro t
  change setBoolean n sᶜ t * w t = setBoolean n s tᶜ * w tᶜᶜ
  rw [compl_compl, ← setBoolean_compl n s tᶜ, compl_compl]

/-- The symmetrized zeta operator followed by the orthogonal complement-odd projection. -/
noncomputable def antisymCompression (n : ℕ) : Matrix (SetsAntisymEigen n) (SetsAntisymEigen n) ℝ :=
  fun s t => (setBoolean n s t - setBoolean n sᶜ t) / 2

theorem compression_hermitian (n : ℕ) : (antisymCompression n).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, star_trivial, antisymCompression]
  rw [setBoolean_swap n t s, setBoolean_swap n tᶜ s, ← setBoolean_compl n s tᶜ, compl_compl]

private theorem compression_apply (n : ℕ) (w : SetsAntisymEigen n → ℝ) (s : SetsAntisymEigen n) :
    (antisymCompression n *ᵥ w) s = ((setBoolean n *ᵥ w) s - (setBoolean n *ᵥ w) (sᶜ)) / 2 := by
  simp only [Matrix.mulVec_apply_eq_sum, antisymCompression, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem compression_apply_compl (n : ℕ) (w : SetsAntisymEigen n → ℝ) (s : SetsAntisymEigen n) :
    (antisymCompression n *ᵥ w) (sᶜ) = -(antisymCompression n *ᵥ w) s := by
  rw [compression_apply, compression_apply, compl_compl]
  ring

theorem compression_mulVec_of_anti (n : ℕ) (w : SetsAntisymEigen n → ℝ)
    (hw : ∀ s, w (sᶜ) = -w s) : antisymCompression n *ᵥ w = setBoolean n *ᵥ w := by
  funext s
  have hflip : (fun t => w (tᶜ)) = -w := funext hw
  rw [compression_apply, setBoolean_mulVec_compl, hflip, Matrix.mulVec_neg, Pi.neg_apply]
  ring

private theorem exists_eigenvalue_lt_of_trial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {b : ℝ} {w : ι → ℝ} (hw : w ≠ 0)
    (htrial : (w ⬝ᵥ (A *ᵥ w)) / (w ⬝ᵥ w) < b) :
    ∃ t : ℝ, t < b ∧ ∃ z : ι → ℝ, z ≠ 0 ∧ A *ᵥ z = t • z := by
  have hnorm : 0 < w ⬝ᵥ w := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hw
  have hstrict := (div_lt_iff₀ hnorm).mp htrial
  let hneg := hA.neg
  have hex : ∃ i, -b < hneg.eigenvalues i := by
    by_contra! h
    have hquad := OMA.BooleanGrowth.quadratic_le_of_eigenvalues_le hneg (-b) h w
    rw [Matrix.neg_mulVec, dotProduct_neg] at hquad
    linarith
  obtain ⟨i, hi⟩ := hex
  let z : ι → ℝ := ⇑(hneg.eigenvectorBasis i)
  have hz : z ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hneg.eigenvectorBasis.orthonormal.ne_zero i
  have he : (-A) *ᵥ z = hneg.eigenvalues i • z := hneg.mulVec_eigenvectorBasis i
  refine ⟨-hneg.eigenvalues i, by linarith, z, hz, ?_⟩
  rw [Matrix.neg_mulVec] at he
  rw [neg_smul, ← he, neg_neg]

/-- The antisymmetric compression supplies an actual eigenvector of the original matrix. -/
theorem exists_set_antisymmetric_eigenvalue_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ t : ℝ, t < -2 * golden ^ (n - 2) ∧ ∃ w : SetsAntisymEigen n → ℝ, w ≠ 0 ∧
      (∀ s, w (sᶜ) = -w s) ∧ setBoolean n *ᵥ w = t • w := by
  obtain ⟨w, hw, hc, hq⟩ := exists_set_antisymmetric_rayleigh_lt hn
  have ht : (w ⬝ᵥ (antisymCompression n *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (n - 2) := by
    rwa [compression_mulVec_of_anti n w hc]
  obtain ⟨t, ht, z, hz, he⟩ := exists_eigenvalue_lt_of_trial (compression_hermitian n) hw ht
  have hneg : t < 0 := ht.trans (by
    have hp := pow_pos golden_pos (n - 2)
    nlinarith)
  have hanti (s : SetsAntisymEigen n) : z (sᶜ) = -z s := by
    apply mul_left_cancel₀ hneg.ne
    simpa only [he, Pi.smul_apply, smul_eq_mul, mul_neg] using compression_apply_compl n z s
  exact ⟨t, ht, z, hz, hanti, (compression_mulVec_of_anti n z hanti).symm.trans he⟩

theorem exists_official_antisymmetric_eigenvalue_lt {n : ℕ} (hn : 16 ≤ n) :
    ∃ t : ℝ, t < -2 * golden ^ (n - 2) ∧ ∃ w : SetsAntisymEigen n → ℝ, w ≠ 0 ∧
      (∀ s, w (sᶜ) = -w s) ∧
      (OMA.S_mo_369515.M n).map (algebraMap ℚ ℝ) *ᵥ w = t • w := by
  rw [official_matrix_eq]
  exact exists_set_antisymmetric_eigenvalue_lt hn


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped Matrix

private abbrev SetsRefinedNovelty (n : ℕ) := Finset (Fin n)

private theorem minimum_compression (n : ℕ) :
    ∃ b : ℝ,
      (∀ w : SetsRefinedNovelty n → ℝ, (∀ s, w sᶜ = -w s) →
        b * (w ⬝ᵥ w) ≤ w ⬝ᵥ (setBoolean n *ᵥ w)) ∧
      (b < 0 → ∃ w : SetsRefinedNovelty n → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧ setBoolean n *ᵥ w = b • w) := by
  let h := compression_hermitian n
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  refine ⟨h.eigenvalues i, ?_, ?_⟩
  · intro w hw
    have hb := OMA.BooleanGrowth.quadratic_ge_of_le_eigenvalues h (h.eigenvalues i)
      (fun j => hi j (Finset.mem_univ j)) w
    rwa [compression_mulVec_of_anti n w hw] at hb
  · intro hnegative
    let w : SetsRefinedNovelty n → ℝ := ⇑(h.eigenvectorBasis i)
    have hw : w ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| h.eigenvectorBasis.orthonormal.ne_zero i
    have he : antisymCompression n *ᵥ w = h.eigenvalues i • w := h.mulVec_eigenvectorBasis i
    have ha (s : SetsRefinedNovelty n) : w sᶜ = -w s := by
      apply mul_left_cancel₀ hnegative.ne
      simpa only [he, Pi.smul_apply, smul_eq_mul, mul_neg] using compression_apply_compl n w s
    exact ⟨w, hw, ha, (compression_mulVec_of_anti n w ha).symm.trans he⟩

private theorem low_eigenvector_is_anti {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : b < -2 * golden ^ (n - 2)) (w : SetsRefinedNovelty n → ℝ)
    (he : setBoolean n *ᵥ w = b • w) : ∀ s, w sᶜ = -w s := by
  let v := w + fun s => w sᶜ
  have hv (s : SetsRefinedNovelty n) : v sᶜ = v s := by
    simp [v, add_comm]
  have hcomp : setBoolean n *ᵥ (fun s => w sᶜ) = b • (fun s => w sᶜ) := by
    funext s
    rw [← setBoolean_mulVec_compl, he, Pi.smul_apply, Pi.smul_apply]
  have hve : setBoolean n *ᵥ v = b • v := by
    simp only [v, Matrix.mulVec_add, he, hcomp, smul_add]
  have hz : v = 0 := by
    by_contra hne
    have hpos : 0 < v ⬝ᵥ v := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hne
    have hbound := symmetric_set_old_quadratic_bound hn v hv
    rw [hve, dotProduct_smul, smul_eq_mul] at hbound
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hb hpos)) hbound
  intro s
  have hs := congr_fun hz s
  change w s + w sᶜ = 0 at hs
  linarith

/-- A new anti trial beneath the old symmetric-sector cutoff implies a genuinely new
negative eigenvalue. Strict descent in the old antisymmetric sector supplies the other comparison. -/
theorem exists_genuinely_new_negative_eigenvalue {n : ℕ} (hn : 2 ≤ n)
    (trial : ∃ w : SetsRefinedNovelty (n+2) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean (n+2) *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (n - 2)) :
    ∃ b : ℝ, b < 0 ∧ (∃ w : SetsRefinedNovelty (n+2) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      setBoolean (n+2) *ᵥ w = b • w) ∧
      ∀ z : SetsRefinedNovelty n → ℝ, setBoolean n *ᵥ z = b • z → z = 0 := by
  obtain ⟨old, hold, holdex⟩ := minimum_compression n
  obtain ⟨new, hnew, hnewex⟩ := minimum_compression (n+2)
  have compare {a : ℝ} (h : ∃ w : SetsRefinedNovelty (n+2) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean (n+2) *ᵥ w)) / (w ⬝ᵥ w) < a) : new < a := by
    obtain ⟨w, hw, hanti, hwlt⟩ := h
    have hp : 0 < w ⬝ᵥ w := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hw
    exact ((le_div_iff₀ hp).mpr (hnew w hanti)).trans_lt hwlt
  have hcut := compare trial
  have hneg : new < 0 := hcut.trans (by
    have hp := pow_pos golden_pos (n - 2)
    nlinarith)
  have ha : new < old := by
    by_cases h : old < 0
    · obtain ⟨v, hv, hanti, he⟩ := holdex h
      exact compare (exists_anti_trial_below_old_negative h hv hanti he)
    · exact hneg.trans_le (le_of_not_gt h)
  refine ⟨new, hneg, hnewex hneg, ?_⟩
  intro z he
  by_contra hz
  have hanti := low_eigenvector_is_anti hn hcut z he
  have hbound := hold z hanti
  rw [he, dotProduct_smul, smul_eq_mul] at hbound
  have hpos : 0 < z ⬝ᵥ z := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hz
  exact (not_le_of_gt (mul_lt_mul_of_pos_right ha hpos)) hbound


end BooleanZeta.Antisym

namespace BooleanZeta.Antisym

open scoped Matrix
open OMA.S_mo_369515

private abbrev SetsSix := Finset (Fin 6)

private def trialSixRat (s : SetsSix) : ℚ :=
  if s.card = 1 ∨ s.card = 2 then 1 else if s.card = 4 ∨ s.card = 5 then -1 else 0

private theorem trialSixRat_norm : trialSixRat ⬝ᵥ trialSixRat = (42 : ℚ) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem trialSixRat_quad : trialSixRat ⬝ᵥ ((M 6) *ᵥ trialSixRat) = (-276 : ℚ) := by
  decide +kernel

/-- A short exact certificate where the uniform antisymmetric trial threshold begins in degree seven. -/
theorem exists_set_antisym_six_trial :
    ∃ w : SetsSix → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean 6 *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ 2 := by
  let f := algebraMap ℚ ℝ
  let w := f ∘ trialSixRat
  have hnorm : w ⬝ᵥ w = (42 : ℝ) := by
    have h := congrArg f trialSixRat_norm
    rw [RingHom.map_dotProduct] at h
    simpa [w] using h
  have hquad : w ⬝ᵥ (setBoolean 6 *ᵥ w) = (-276 : ℝ) := by
    have h := congrArg f trialSixRat_quad
    rw [RingHom.map_dotProduct] at h
    have hm : f ∘ (M 6 *ᵥ trialSixRat) = setBoolean 6 *ᵥ w := by
      rw [← official_matrix_eq]
      exact funext (fun i => (f.map_mulVec (M 6) trialSixRat i))
    rw [hm] at h
    simpa [w] using h
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hz
    rw [hz, zero_dotProduct] at hnorm
    norm_num at hnorm
  · intro s
    have hc : sᶜ.card = 6 - s.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hs : s.card ≤ 6 := by simpa using s.card_le_univ
    simp only [w, Function.comp_apply, trialSixRat, hc]
    split_ifs <;> (try norm_num) <;> omega
  · rw [hnorm, hquad]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hlt : (√5 : ℝ) < 3 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    have hphi : golden ^ 2 < 3 := by unfold golden; nlinarith
    linarith


end BooleanZeta.Antisym

namespace BooleanZeta.Small

open Matrix Polynomial UniqueFactorizationMonoid OMA.S_mo_369515
open scoped Matrix
open BooleanZeta.Antisym

private abbrev SetsSmallFreshFactors (n : ℕ) := Finset (Fin n)
private abbrev RatVec (n : ℕ) := SetsSmallFreshFactors n → ℚ

private theorem base_zero_poly : (M 0).charpoly = X - Polynomial.C 2 := by
  rw [Matrix.charpoly, Matrix.det_unique]
  have htwo : Polynomial.C (2 : ℚ) = (1 : Polynomial ℚ) + 1 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, Polynomial.C_add, Polynomial.C_1]
  simp [Matrix.charmatrix, M, OMA.S_mo_369515.C, htwo]

private theorem base_one_poly : (M 1).charpoly = (X - Polynomial.C 1) * (X - Polynomial.C 3) := by
  let f : Fin 2 → SetsSmallFreshFactors 1 := ![∅, Finset.univ]
  have hf : Function.Bijective f := by decide +revert
  let e := Equiv.ofBijective f hf
  rw [← Matrix.charpoly_reindex e.symm (M 1), Matrix.charpoly_fin_two]
  have hmat : Matrix.reindex e.symm e.symm (M 1) = !![(2:ℚ),1;1,2] := by
    ext i j
    change M 1 (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> norm_num [M, OMA.S_mo_369515.C, f, Matrix.transpose_apply]
  rw [hmat, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num
  rw [show (4:ℚ)=1+3 by norm_num, Polynomial.C_add, Polynomial.C_1]
  ring

private def ep : RatVec 2 := fun s => if s.card = 0 ∨ s.card = 2 then 1 else 0
private def mid : RatVec 2 := fun s => if s.card = 1 then 1 else 0
private def anti : RatVec 2 := fun s => if s.card = 0 then 1 else if s.card = 2 then -1 else 0
private def zeroVec : RatVec 3 := fun s => if s.card = 1 then -1 else if s.card = 2 then 1 else 0
private def sevenVec : RatVec 3 := fun s => if s.card = 0 ∨ s.card = 3 then 3 else 2

private theorem ep_action : M 2 *ᵥ ep = (3 : ℚ) • ep + (2 : ℚ) • mid :=
  funext (by decide +kernel)
private theorem mid_action : M 2 *ᵥ mid = (2 : ℚ) • ep + (2 : ℚ) • mid :=
  funext (by decide +kernel)
private theorem anti_action : M 2 *ᵥ anti = anti :=
  funext (by decide +kernel)
private theorem zero_action : M 3 *ᵥ zeroVec = 0 :=
  funext (by decide +kernel)
private theorem seven_action : M 3 *ᵥ sevenVec = (7 : ℚ) • sevenVec :=
  funext (by decide +kernel)

private noncomputable def realV {n : ℕ} (v : RatVec n) : SetsSmallFreshFactors n → ℝ := fun s => v s
private noncomputable def realM (n : ℕ) : Matrix (SetsSmallFreshFactors n) (SetsSmallFreshFactors n) ℝ :=
  (M n).map (algebraMap ℚ ℝ)

private theorem realM_action {n : ℕ} (v : RatVec n) : realM n *ᵥ realV v = realV (M n *ᵥ v) := by
  funext s
  exact ((algebraMap ℚ ℝ).map_mulVec (M n) v s).symm

private theorem aeval_zero_of_eig {n : ℕ} (x : ℝ) {v : SetsSmallFreshFactors n → ℝ} (hv : v ≠ 0)
    (he : realM n *ᵥ v = x • v) : Polynomial.aeval x (M n).charpoly = 0 := by
  have hvec : Module.End.HasEigenvector (realM n).mulVecLin x v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly (realM n).mulVecLin x).1
    (Module.End.hasEigenvalue_of_hasEigenvector hvec)
  rw [Matrix.charpoly_mulVecLin] at hroot
  change Polynomial.eval₂ (algebraMap ℚ ℝ) x (M n).charpoly = 0
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map]
  exact hroot

private theorem two_poly_one : Polynomial.aeval (1 : ℝ) (M 2).charpoly = 0 := by
  apply aeval_zero_of_eig 1 (v := realV anti)
  · intro hz
    have h := congr_fun hz ∅
    norm_num [realV, anti] at h
  · rw [realM_action, anti_action, one_smul]

private noncomputable def largeTwo : ℝ := (5 + √17)/2

private theorem largeTwo_gt : 2 < largeTwo := by
  unfold largeTwo
  have h := Real.sqrt_nonneg (17 : ℝ)
  linarith

private theorem two_poly_large : Polynomial.aeval largeTwo (M 2).charpoly = 0 := by
  let v := (largeTwo - 2) • realV ep + (2 : ℝ) • realV mid
  have hs : largeTwo ^ 2 - 5 * largeTwo + 2 = 0 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)
    unfold largeTwo
    nlinarith
  apply aeval_zero_of_eig largeTwo (v := v)
  · intro hz
    have h := congr_fun hz ∅
    have ht : largeTwo - 2 ≠ 0 := (sub_pos.mpr largeTwo_gt).ne'
    apply ht
    simpa [v, realV, ep, mid] using h
  · rw [show v = (largeTwo - 2) • realV ep + (2 : ℝ) • realV mid from rfl,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, realM_action, realM_action,
      ep_action, mid_action]
    funext s
    simp only [realV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat]
    linear_combination -(ep s : ℝ) * hs

private theorem three_poly_zero : Polynomial.aeval (0 : ℝ) (M 3).charpoly = 0 := by
  apply aeval_zero_of_eig 0 (v := realV zeroVec)
  · intro hz
    have h := congr_fun hz ({0} : SetsSmallFreshFactors 3)
    norm_num [realV, zeroVec] at h
  · rw [realM_action, zero_action, zero_smul]
    funext s
    simp [realV]

private theorem three_poly_seven : Polynomial.aeval (7 : ℝ) (M 3).charpoly = 0 := by
  apply aeval_zero_of_eig 7 (v := realV sevenVec)
  · intro hz
    have h := congr_fun hz ∅
    norm_num [realV, sevenVec] at h
  · rw [realM_action, seven_action]
    funext s
    norm_num [realV, Pi.smul_apply, smul_eq_mul]

theorem two_fresh_zero :
    2 ≤ ((normalizedFactors (M 2).charpoly).toFinset \
      (normalizedFactors (M 0).charpoly).toFinset).card := by
  apply OMA.BooleanGrowth.two_new_factors_of_sector_roots _ _ (X - Polynomial.C 1)
    (Matrix.charpoly_monic _) largeTwo 1 two_poly_large two_poly_one
  · norm_num
  · rw [base_zero_poly]
    simp only [map_sub, aeval_X, map_ofNat, sub_ne_zero]
    exact largeTwo_gt.ne'
  · norm_num [base_zero_poly]
  · simp only [map_sub, aeval_X, map_one, sub_ne_zero]
    exact (by linarith [largeTwo_gt] : (1 : ℝ) < largeTwo).ne'

theorem two_fresh_one :
    2 ≤ ((normalizedFactors (M 3).charpoly).toFinset \
      (normalizedFactors (M 1).charpoly).toFinset).card := by
  exact OMA.BooleanGrowth.two_new_factors_of_sector_roots _ _ X (Matrix.charpoly_monic _)
    7 0 three_poly_seven three_poly_zero (by norm_num) (by norm_num [base_one_poly])
    (by norm_num [base_one_poly]) (by norm_num)

private theorem realM_hermitian (n : ℕ) : (realM n).IsHermitian := by
  change ((M n).map (algebraMap ℚ ℝ)).IsHermitian
  rw [official_matrix_eq]
  ext i j
  simp [setBoolean, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.transpose_apply, add_comm]

private theorem positive_fresh_root (n : ℕ) :
    ∃ x : ℝ, 0 < x ∧ Polynomial.aeval x (M (n+2)).charpoly = 0 ∧
      Polynomial.aeval x (M n).charpoly ≠ 0 := by
  let hA := realM_hermitian (n+2)
  obtain ⟨w, hw, _, htrial⟩ := exists_official_symmetric_rayleigh_gt (n+2)
  have hwpos : 0 < w ⬝ᵥ w := by simpa using Matrix.dotProduct_self_star_pos_iff.mpr hw
  have h := (lt_div_iff₀ hwpos).mp htrial
  change golden ^ (n+2) * (w ⬝ᵥ w) < w ⬝ᵥ (realM (n+2) *ᵥ w) at h
  have hex : ∃ i, golden ^ (n+2) < hA.eigenvalues i := by
    by_contra! hnow
    exact (not_le_of_gt h) (OMA.BooleanGrowth.quadratic_le_of_eigenvalues_le hA _ hnow w)
  obtain ⟨i, hi⟩ := hex
  have hφ : 2 < golden ^ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hroot : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    unfold golden
    nlinarith
  have hcomp : 2 * golden ^ n < golden ^ (n+2) := by
    rw [pow_add, mul_comm 2]
    exact mul_lt_mul_of_pos_left hφ (pow_pos golden_pos _)
  refine ⟨hA.eigenvalues i, (pow_pos golden_pos _).trans hi,
      (OMA.BooleanGrowth.charpoly_real_eval_zero_iff hA _).2 ⟨i,rfl⟩, ?_⟩
  intro hs
  let hB := realM_hermitian n
  obtain ⟨j, hj⟩ := (OMA.BooleanGrowth.charpoly_real_eval_zero_iff hB _).1 hs
  let z : SetsSmallFreshFactors n → ℝ := ⇑(hB.eigenvectorBasis j)
  have hz : z ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hB.eigenvectorBasis.orthonormal.ne_zero j
  have he : realM n *ᵥ z = (hB.eigenvalues j) • z := hB.mulVec_eigenvectorBasis j
  have hbound := official_abs_eigenvalue_le n hz he
  have hbound' : |hA.eigenvalues i| ≤ 2 * golden ^ n :=
    le_trans (le_of_eq (congrArg abs hj.symm)) hbound
  exact (not_le_of_gt (hcomp.trans hi)) ((le_abs_self _).trans hbound')

private def invTwo (s t : SetsSmallFreshFactors 2) : ℚ :=
  match min s.card t.card, max s.card t.card, (s ∩ t).card with
  | 0, 0, 0 | 2, 2, 2 => 7 / 16
  | 0, 1, 0 | 1, 2, 1 => -1 / 8
  | 0, 2, 0 => -1 / 16
  | 1, 1, 0 => 1 / 12
  | 1, 1, 1 => 5 / 12
  | _, _, _ => 0

private def invThree (s t : SetsSmallFreshFactors 3) : ℚ :=
  match min s.card t.card, max s.card t.card, (s ∩ t).card with
  | 0, 0, 0 | 3, 3, 3 => 29 / 120
  | 0, 1, 0 | 0, 2, 0 | 1, 3, 1 | 2, 3, 2 => -1 / 30
  | 0, 3, 0 => -1 / 120
  | 1, 1, 0 | 2, 2, 1 => 7 / 360
  | 1, 1, 1 | 2, 2, 2 => 41 / 180
  | 1, 2, 0 => 1 / 180
  | 1, 2, 1 => -13 / 360
  | _, _, _ => 0

private theorem no_negative_root_of_inverse (n : ℕ) (t : ℚ) (B : Matrix (SetsSmallFreshFactors n) (SetsSmallFreshFactors n) ℚ)
    (h : (M n + Matrix.scalar (SetsSmallFreshFactors n) t) * B = 1) :
    Polynomial.aeval (-(t : ℝ)) (M n).charpoly ≠ 0 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  change (M n + Matrix.scalar (SetsSmallFreshFactors n) t).det * B.det = 1 at hd
  have hdet : (M n + Matrix.scalar (SetsSmallFreshFactors n) t).det ≠ 0 := by
    intro hz
    have h0 : (0 : ℚ) = 1 := calc
      0 = (M n + Matrix.scalar (SetsSmallFreshFactors n) t).det * B.det := by rw [hz, zero_mul]
      _ = 1 := hd
    exact zero_ne_one h0
  rw [show -(t : ℝ) = algebraMap ℚ ℝ (-t) by simp,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Matrix.eval_charpoly, map_neg]
  have he : -Matrix.scalar (SetsSmallFreshFactors n) t - M n = -(M n + Matrix.scalar (SetsSmallFreshFactors n) t) := by abel
  rw [he, Matrix.det_neg]
  exact (_root_.map_ne_zero (algebraMap ℚ ℝ)).2
    (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)) hdet)

private theorem two_poly_neg_one : Polynomial.aeval (-1 : ℝ) (M 2).charpoly ≠ 0 := by
  have h : ∀ p : SetsSmallFreshFactors 2 × SetsSmallFreshFactors 2,
      ((M 2 + Matrix.scalar (SetsSmallFreshFactors 2) 1) * Matrix.of invTwo : Matrix (SetsSmallFreshFactors 2) (SetsSmallFreshFactors 2) ℚ) p.1 p.2 =
        (1 : Matrix (SetsSmallFreshFactors 2) (SetsSmallFreshFactors 2) ℚ) p.1 p.2 := by decide +kernel
  simpa using no_negative_root_of_inverse 2 1 (Matrix.of invTwo)
    (Matrix.ext fun i j => h (i, j))

private theorem three_poly_neg_three : Polynomial.aeval (-3 : ℝ) (M 3).charpoly ≠ 0 := by
  have h : ∀ p : SetsSmallFreshFactors 3 × SetsSmallFreshFactors 3,
      ((M 3 + Matrix.scalar (SetsSmallFreshFactors 3) 3) * Matrix.of invThree : Matrix (SetsSmallFreshFactors 3) (SetsSmallFreshFactors 3) ℚ) p.1 p.2 =
        (1 : Matrix (SetsSmallFreshFactors 3) (SetsSmallFreshFactors 3) ℚ) p.1 p.2 := by decide +kernel
  simpa using no_negative_root_of_inverse 3 3 (Matrix.of invThree)
    (Matrix.ext fun i j => h (i, j))

private def negOneFour : RatVec 4 := fun s => if s.card = 1 then -1 else if s.card = 3 then 1 else 0
private def negThreeFive : RatVec 5 := fun s => match s.card with
  | 1 => -2
  | 2 => -1
  | 3 => 1
  | 4 => 2
  | _ => 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem negOneFour_action : M 4 *ᵥ negOneFour = (-1 : ℚ) • negOneFour :=
  funext (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem negThreeFive_action : M 5 *ᵥ negThreeFive = (-3 : ℚ) • negThreeFive :=
  funext (by decide +kernel)

private theorem four_poly_neg_one : Polynomial.aeval (-1 : ℝ) (M 4).charpoly = 0 := by
  apply aeval_zero_of_eig (-1) (v := realV negOneFour)
  · intro hz
    have h := congr_fun hz ({0} : SetsSmallFreshFactors 4)
    norm_num [realV, negOneFour] at h
  · rw [realM_action, negOneFour_action]
    funext s
    norm_num [realV, Pi.smul_apply, smul_eq_mul]

private theorem five_poly_neg_three : Polynomial.aeval (-3 : ℝ) (M 5).charpoly = 0 := by
  apply aeval_zero_of_eig (-3) (v := realV negThreeFive)
  · intro hz
    have h := congr_fun hz ({0} : SetsSmallFreshFactors 5)
    norm_num [realV, negThreeFive] at h
  · rw [realM_action, negThreeFive_action]
    funext s
    norm_num [realV, Pi.smul_apply, smul_eq_mul]

theorem two_fresh_two :
    2 ≤ ((normalizedFactors (M 4).charpoly).toFinset \
      (normalizedFactors (M 2).charpoly).toFinset).card := by
  obtain ⟨x, hx, hnew, hold⟩ := positive_fresh_root 2
  refine OMA.BooleanGrowth.two_new_factors_of_sector_roots _ _ (X + Polynomial.C 1)
    (Matrix.charpoly_monic _) x (-1) hnew four_poly_neg_one (by norm_num) hold two_poly_neg_one ?_
  simp only [map_add, aeval_X, map_one]
  positivity

theorem two_fresh_three :
    2 ≤ ((normalizedFactors (M 5).charpoly).toFinset \
      (normalizedFactors (M 3).charpoly).toFinset).card := by
  obtain ⟨x, hx, hnew, hold⟩ := positive_fresh_root 3
  refine OMA.BooleanGrowth.two_new_factors_of_sector_roots _ _ (X + Polynomial.C 3)
    (Matrix.charpoly_monic _) x (-3) hnew five_poly_neg_three (by norm_num) hold three_poly_neg_three ?_
  simp only [map_add, aeval_X, map_ofNat]
  positivity



end BooleanZeta.Small

namespace BooleanZeta.Antisym

open OMA.S_mo_369515 OMA.BooleanGrowth UniqueFactorizationMonoid
open scoped Matrix

private abbrev SetsAllFreshFactors (n : ℕ) := Finset (Fin n)

private noncomputable def actual (n : ℕ) : Matrix (SetsAllFreshFactors n) (SetsAllFreshFactors n) ℝ :=
  (M n).map (algebraMap ℚ ℝ)

private theorem actual_hermitian (n : ℕ) : (actual n).IsHermitian := by
  rw [actual, official_matrix_eq]
  ext i j
  simp [setBoolean, Matrix.add_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, add_comm]

private theorem actual_nonneg (n : ℕ) (i j : SetsAllFreshFactors n) : 0 ≤ actual n i j := by
  rw [actual, official_matrix_eq]
  simp only [setBoolean, Matrix.add_apply, Matrix.transpose_apply, setZeta]
  split_ifs <;> norm_num

private theorem actual_hub_positive (n : ℕ) (j : SetsAllFreshFactors n) : 0 < actual n ∅ j := by
  rw [actual, official_matrix_eq]
  simp only [setBoolean, Matrix.add_apply, Matrix.transpose_apply, setZeta, Finset.empty_subset, if_true]
  split_ifs <;> norm_num

private def reversal (n : ℕ) : SetsAllFreshFactors n ≃ SetsAllFreshFactors n :=
  ⟨fun i => iᶜ, fun i => iᶜ, compl_compl, compl_compl⟩

private theorem reversal_involutive (n : ℕ) : Function.Involutive (reversal n) := (reversal n).left_inv

private theorem actual_complement_invariant (n : ℕ) (i j : SetsAllFreshFactors n) :
    actual n (reversal n i) (reversal n j) = actual n i j := by
  rw [actual, official_matrix_eq]
  simp only [reversal, Equiv.coe_fn_mk, setBoolean, Matrix.add_apply, Matrix.transpose_apply,
    setZeta, Finset.compl_subset_compl]
  exact add_comm _ _

private theorem aeval_zero_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (x : ℝ) {v : ι → ℝ} (hv : v ≠ 0)
    (he : A.map (algebraMap ℚ ℝ) *ᵥ v = x • v) : Polynomial.aeval x A.charpoly = 0 := by
  let A' := A.map (algebraMap ℚ ℝ)
  have hvec : Module.End.HasEigenvector A'.mulVecLin x v :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly A'.mulVecLin x).1
    (Module.End.hasEigenvalue_of_hasEigenvector hvec)
  rw [Matrix.charpoly_mulVecLin] at hroot
  change Polynomial.eval₂ (algebraMap ℚ ℝ) x A.charpoly = 0
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map]
  exact hroot

private theorem trial_from_six (n : ℕ) (hn : 4 ≤ n) :
    ∃ w : SetsAllFreshFactors (n+2) → ℝ, w ≠ 0 ∧ (∀ s, w sᶜ = -w s) ∧
      (w ⬝ᵥ (setBoolean (n+2) *ᵥ w)) / (w ⬝ᵥ w) < -2 * golden ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    exact exists_set_antisym_six_trial
  · obtain ⟨w, hw, hanti, hRay⟩ := exists_set_refined_antisymmetric_rayleigh_lt (n := n+2) (by omega)
    rw [show n+2-4=n-2 by omega] at hRay
    exact ⟨w, hw, hanti, hRay⟩

/-- The strict spectral pair argument applies in every dimension from six onwards. -/
theorem two_fresh_from_four (n : ℕ) (hn : 4 ≤ n) :
    2 ≤ ((normalizedFactors (M (n+2)).charpoly).toFinset \
      (normalizedFactors (M n).charpoly).toFinset).card := by
  let m := n+2
  let A := actual m
  let hA := actual_hermitian m
  let e := reversal m
  let he := reversal_involutive m
  let hcomm := actual_complement_invariant m
  let H := minusSector (M m) e
  let B := H.map (algebraMap ℚ ℝ)
  have hBA : B = minusSector A e := minusSector_map (M m) e
  let hB : B.IsHermitian := hBA.symm ▸ minusSector_hermitian hA e he hcomm
  obtain ⟨ix, _, hix⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  let x := hA.eigenvalues ix
  have hxmax (i : SetsAllFreshFactors m) : hA.eigenvalues i ≤ x := hix i (Finset.mem_univ i)
  have hlarge_x : 2 * golden ^ n < x := by
    obtain ⟨w, hw, _, hRay⟩ := exists_official_symmetric_rayleigh_gt m
    have hp : 0 < w ⬝ᵥ w := by simpa using Matrix.dotProduct_star_self_pos_iff.mpr hw
    have hbound := quadratic_le_of_eigenvalues_le hA x hxmax w
    have hphi : 2 < golden ^ 2 := by
      have h := (div_lt_iff₀ (pow_pos golden_pos 2)).mp reciprocal_golden_sq_lt
      linarith
    calc
      _ < golden ^ m := by
        change 2 * golden ^ n < golden ^ (n+2)
        rw [pow_add, mul_comm (golden ^ n)]
        exact mul_lt_mul_of_pos_right hphi (pow_pos golden_pos _)
      _ < (w ⬝ᵥ (A *ᵥ w)) / (w ⬝ᵥ w) := hRay
      _ ≤ _ := (div_le_iff₀ hp).mpr hbound
  have hxpos : 0 < x := (mul_pos (by norm_num) (pow_pos golden_pos n)).trans hlarge_x
  obtain ⟨y, hyneg, ⟨v, hv, hvanti, hvEig⟩, hyOld⟩ :=
    exists_genuinely_new_negative_eigenvalue (n := n) (by omega) (trial_from_six n hn)
  have hyA : A *ᵥ v = y • v := by
    change ((M m).map (algebraMap ℚ ℝ)) *ᵥ v = _
    rw [official_matrix_eq]
    exact hvEig
  have hyB : B *ᵥ v = y • v := by
    rw [hBA, minusSector_mulVec_of_anti A e he v hvanti]
    exact hyA
  have xQ : Polynomial.aeval x (M m).charpoly = 0 :=
    (charpoly_real_eval_zero_iff hA x).mpr ⟨ix, rfl⟩
  have yQ := aeval_zero_of_eigenvector (M m) y hv hyA
  have yR := aeval_zero_of_eigenvector H y hv hyB
  have xR : Polynomial.aeval x H.charpoly ≠ 0 := by
    intro hx
    obtain ⟨i, hi⟩ := (charpoly_real_eval_zero_iff hB x).mp hx
    let z : SetsAllFreshFactors m → ℝ := ⇑(hB.eigenvectorBasis i)
    have hz : z ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hB.eigenvectorBasis.orthonormal.ne_zero i
    have hv : B *ᵥ z = x • z := hi ▸ hB.mulVec_eigenvectorBasis i
    rw [hBA] at hv
    have hanti := minusSector_eigenvector_is_anti e he hcomm z x (ne_of_gt hxpos) hv
    rw [minusSector_mulVec_of_anti A e he z hanti] at hv
    exact hz (top_excludes_opposite_pair hA (actual_nonneg m) ∅ (e ∅)
      (actual_hub_positive m) x hxmax z hv (hanti ∅))
  let hAold := actual_hermitian n
  have xP : Polynomial.aeval x (M n).charpoly ≠ 0 := by
    intro hp
    obtain ⟨i, hi⟩ := (charpoly_real_eval_zero_iff hAold x).mp hp
    let z : SetsAllFreshFactors n → ℝ := ⇑(hAold.eigenvectorBasis i)
    have hz : z ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hAold.eigenvectorBasis.orthonormal.ne_zero i
    have hEig : actual n *ᵥ z = x • z := hi ▸ hAold.mulVec_eigenvectorBasis i
    have hbound := official_abs_eigenvalue_le n hz hEig
    exact (not_le_of_gt hlarge_x) ((le_abs_self _).trans hbound)
  have yP : Polynomial.aeval y (M n).charpoly ≠ 0 := by
    intro hp
    obtain ⟨i, hi⟩ := (charpoly_real_eval_zero_iff hAold y).mp hp
    let z : SetsAllFreshFactors n → ℝ := ⇑(hAold.eigenvectorBasis i)
    have hz : z ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 <| hAold.eigenvectorBasis.orthonormal.ne_zero i
    have hEig : actual n *ᵥ z = y • z := hi ▸ hAold.mulVec_eigenvectorBasis i
    rw [actual, official_matrix_eq] at hEig
    exact hz (hyOld z hEig)
  exact two_new_factors_of_sector_roots (M n).charpoly (M m).charpoly H.charpoly
    (Matrix.charpoly_monic _) x y xQ yQ yR xP yP xR

theorem two_fresh_all (n : ℕ) :
    2 ≤ ((normalizedFactors (M (n+2)).charpoly).toFinset \
      (normalizedFactors (M n).charpoly).toFinset).card := by
  by_cases hn : 4 ≤ n
  · exact two_fresh_from_four n hn
  · interval_cases n
    · exact BooleanZeta.Small.two_fresh_zero
    · exact BooleanZeta.Small.two_fresh_one
    · exact BooleanZeta.Small.two_fresh_two
    · exact BooleanZeta.Small.two_fresh_three

/-- Two new rational irreducible factors at every step on each parity subsequence. -/
theorem two_new_factors_all (n : ℕ) :
    let fresh := (normalizedFactors (M (n+2)).charpoly).toFinset \
      (normalizedFactors (M n).charpoly).toFinset
    ∃ p ∈ fresh, ∃ q ∈ fresh, p ≠ q := by
  dsimp only
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (two_fresh_all n)
  exact ⟨p, hp, q, hq, hpq⟩


end BooleanZeta.Antisym

namespace OMA.BooleanNesting

open OMA.S_mo_369515 Matrix
open scoped Kronecker

noncomputable section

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

end

end OMA.BooleanNesting

namespace BooleanZeta.Small

open Polynomial UniqueFactorizationMonoid OMA.S_mo_369515

private theorem base_zero_count :
    (normalizedFactors (M 0).charpoly).toFinset.card = 1 := by
  rw [base_zero_poly, normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C 2)]
  simp

private theorem base_one_count :
    (normalizedFactors (M 1).charpoly).toFinset.card = 2 := by
  have h1 := Polynomial.monic_X_sub_C (1 : ℚ)
  have h3 := Polynomial.monic_X_sub_C (3 : ℚ)
  have h13 : (X - Polynomial.C 1 : Polynomial ℚ) ≠ X - Polynomial.C 3 := by
    intro h
    have h' := congrArg (Polynomial.eval 1) h
    norm_num at h'
  rw [base_one_poly, normalizedFactors_mul h1.ne_zero h3.ne_zero,
    normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C 1),
    normalizedFactors_irreducible (Polynomial.irreducible_X_sub_C 3),
    h1.normalize_eq_self, h3.normalize_eq_self]
  have h13' : (X - 1 : Polynomial ℚ) ≠ X - Polynomial.C 3 := by simpa using h13
  simp [h13']

/-- The symmetrized Boolean zeta matrix has at least `n + 1` distinct monic
irreducible factors in its rational characteristic polynomial, for every `n`. -/
theorem factor_count_lower_bound (n : ℕ) :
    n + 1 ≤ (normalizedFactors (M n).charpoly).toFinset.card := by
  let factors := fun j : ℕ => (normalizedFactors (M j).charpoly).toFinset
  have nested (j : ℕ) : factors j ⊆ factors (j+2) := by
    have hd := (dvd_iff_normalizedFactors_le_normalizedFactors
      (Matrix.charpoly_monic (M j)).ne_zero (Matrix.charpoly_monic (M (j+2))).ne_zero).mp
      (OMA.BooleanNesting.charpoly_dvd_add_two j)
    exact fun _ h => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hd (Multiset.mem_toFinset.mp h))
  change n + 1 ≤ (factors n).card
  induction n using Nat.twoStepInduction with
  | zero => exact base_zero_count.ge
  | one => exact base_one_count.ge
  | more j hj _ =>
    have hnew : 2 ≤ (factors (j+2) \ factors j).card := BooleanZeta.Antisym.two_fresh_all j
    have hsplit := Finset.card_sdiff_add_card_eq_card (nested j)
    omega

end BooleanZeta.Small

#print axioms BooleanZeta.Small.factor_count_lower_bound
