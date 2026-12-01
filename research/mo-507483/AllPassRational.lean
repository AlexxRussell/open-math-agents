import AllPassGram

namespace OMA.AllPassGram

open Polynomial
open scoped BigOperators
open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def allPass (a : ι → ℝ) (s : ℝ) : ℝ :=
  ∏ j, (a j - s) / (a j + s)

noncomputable def residue (a : ι → ℝ) (i : ι) : ℝ :=
  2 * a i * ∏ j ∈ Finset.univ.erase i, (a i + a j) / (a j - a i)

private noncomputable def rootProduct (a : ι → ℝ) (s : Finset ι) : ℝ[X] :=
  ∏ i ∈ s, (X + C (a i))

private theorem rootProduct_eq (a : ι → ℝ) (i : ι) :
    rootProduct a Finset.univ = (X + C (a i)) * rootProduct a (Finset.univ.erase i) :=
  (Finset.mul_prod_erase Finset.univ (fun j => X + C (a j)) (Finset.mem_univ i)).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem rootProduct_eval (a : ι → ℝ) (s : Finset ι) (x : ℝ) :
    (rootProduct a s).eval x = ∏ i ∈ s, (x + a i) := by
  simp [rootProduct, eval_prod]

omit [Fintype ι] [DecidableEq ι] in
private theorem rootProduct_monic (a : ι → ℝ) (s : Finset ι) :
    IsMonicOfDegree (rootProduct a s) s.card := by
  constructor
  · simp [rootProduct, natDegree_prod_of_monic, monic_X_add_C]
  · exact monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

theorem residue_ne_zero (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (i : ι) : residue a i ≠ 0 := by
  unfold residue
  refine mul_ne_zero (ne_of_gt (mul_pos (by norm_num) (apos i))) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  exact div_ne_zero (ne_of_gt (add_pos (apos i) (apos j)))
    (sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hj) (ha he)))

theorem allPass_partial_fraction (a : ι → ℝ)
    (ha : Function.Injective a) (x : ℝ) (hx : ∀ i, a i + x ≠ 0) :
    allPass a x = (-1) ^ Fintype.card ι + ∑ i, residue a i / (x + a i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [allPass]
  let d : ℝ := (-1) ^ Fintype.card ι
  let P := rootProduct (fun i => -a i) Finset.univ
  let Q := rootProduct a Finset.univ
  let R : ℝ[X] := ∏ i, (C (a i) - X)
  let M : ℝ[X] := ∑ i, C (residue a i) * rootProduct a (Finset.univ.erase i)
  have hR : R = C d * P := by
    dsimp only [R, P, rootProduct]
    calc
      _ = ∏ i : ι, C (-1) * (X + C (-a i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [map_neg, map_one]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
  have hp : IsMonicOfDegree P (Fintype.card ι) := by
    simpa [P] using rootProduct_monic (fun i => -a i) Finset.univ
  have hq : IsMonicOfDegree Q (Fintype.card ι) := by
    simpa [Q] using rootProduct_monic a Finset.univ
  have hMdeg : M.natDegree < Fintype.card ι := by
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    refine lt_of_le_of_lt (b := Fintype.card ι - 1)
      (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
    intro i _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(rootProduct_monic a (Finset.univ.erase i)).natDegree_eq,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hval (i : ι) : R.eval (-a i) = M.eval (-a i) := by
    classical
    have hother (j : ι) (hji : j ≠ i) :
        (rootProduct a (Finset.univ.erase j)).eval (-a i) = 0 := by
      rw [rootProduct_eval]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
        (by ring)
    have hterm (j : ι) (hj : j ∈ Finset.univ.erase i) : a j - a i ≠ 0 :=
      sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hj) (ha he))
    have hh (j : ι) : a j - -a i = a i + a j := by ring
    have hm : M.eval (-a i) =
        residue a i * ∏ j ∈ Finset.univ.erase i, (a j - a i) := by
      simp only [M, eval_finsetSum, eval_mul, eval_C]
      rw [Finset.sum_eq_single i]
      · simp [rootProduct_eval, sub_eq_neg_add]
      · intro j _ hji
        rw [hother j hji, mul_zero]
      · simp
    rw [hm]
    simp only [R, eval_prod, eval_sub, eval_C, eval_X, hh, residue]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => a i + a j) (Finset.mem_univ i)]
    have hmul : a i + a i = 2 * a i := by ring
    rw [hmul, mul_assoc (2 * a i), ← Finset.prod_mul_distrib]
    refine congrArg ((2 * a i) * ·) (Finset.prod_congr rfl ?_)
    intro j hj
    exact (div_mul_cancel₀ _ (hterm j hj)).symm
  have hpoly : C d * (P - Q) = M := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i => -a i) (fun i j hij => ha (neg_injective hij)) ?_ ?_
    · intro i
      have hqroot : Q.eval (-a i) = 0 := by
        dsimp only [Q]
        rw [rootProduct_eq a i]
        simp
      rw [mul_sub, ← hR, eval_sub, eval_mul, hqroot, mul_zero, sub_zero]
      exact hval i
    · refine max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_) hMdeg
      exact hp.natDegree_sub_lt (ne_of_gt Fintype.card_pos) hq
  have hQ : Q.eval x ≠ 0 := by
    dsimp only [Q]
    rw [rootProduct_eval]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa only [add_comm] using hx i
  have hqeval (i : ι) :
      Q.eval x = (x + a i) * (rootProduct a (Finset.univ.erase i)).eval x := by
    dsimp only [Q]
    rw [rootProduct_eq a i]
    simp
  have hBr : allPass a x = R.eval x / Q.eval x := by
    simp only [allPass, R, eval_prod, eval_sub, eval_C, eval_X, Q, rootProduct_eval]
    rw [Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl (fun _ _ => add_comm _ _)
  rw [hBr]
  apply (div_eq_iff hQ).2
  have he : R.eval x - d * Q.eval x = M.eval x := by
    rw [← hpoly, mul_sub, ← hR]
    simp [eval_sub]
  rw [add_mul, Finset.sum_mul]
  have hterms : (∑ i, residue a i / (x + a i) * Q.eval x) = M.eval x := by
    simp only [M, eval_finsetSum, eval_mul, eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hqeval i, ← mul_assoc, div_mul_cancel₀ _]
    simpa only [add_comm] using hx i
  rw [hterms]
  change R.eval x = d * Q.eval x + M.eval x
  linarith

omit [DecidableEq ι] in
theorem allPass_at_rate (a : ι → ℝ) (i : ι) : allPass a (a i) = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem allPass_derivative_at_rate (a : ι → ℝ) (apos : ∀ i, 0 < a i) (i : ι) :
    HasDerivAt (allPass a) (-(residue a i)⁻¹) (a i) := by
  let factor (j : ι) (s : ℝ) := (a j - s) / (a j + s)
  let others (s : ℝ) := ∏ j ∈ Finset.univ.erase i, factor j s
  have hcompose : factor i * others = allPass a := by
    funext s
    exact Finset.mul_prod_erase Finset.univ (fun j => factor j s) (Finset.mem_univ i)
  have hden (j : ι) : a j + a i ≠ 0 := ne_of_gt (add_pos (apos j) (apos i))
  have hfactor : HasDerivAt (factor i) (-(2 * a i)⁻¹) (a i) := by
    have hd := ((hasDerivAt_const (a i) (a i)).sub (hasDerivAt_id (a i))).div
      ((hasDerivAt_const (a i) (a i)).add (hasDerivAt_id (a i))) (hden i)
    change HasDerivAt (factor i)
      (((0 - 1) * (a i + a i) - (a i - a i) * (0 + 1)) / (a i + a i) ^ 2) (a i) at hd
    convert hd using 1
    field_simp [(apos i).ne', hden i]; ring
  have hothers : DifferentiableAt ℝ others (a i) := by
    apply DifferentiableAt.fun_finsetProd
    intro j _
    exact ((differentiableAt_const (c := a j)).sub differentiableAt_id).div
      ((differentiableAt_const (c := a j)).add differentiableAt_id) (hden j)
  have hrinv : (residue a i)⁻¹ = (2 * a i)⁻¹ * others (a i) := by
    rw [residue, mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [factor, div_eq_mul_inv, add_comm]
  have h := hfactor.mul hothers.hasDerivAt
  rw [hcompose] at h
  simpa [factor, hrinv, neg_mul] using h

private theorem partial_fraction_derivative_at_rate (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (i : ι) :
    HasDerivAt (allPass a) (-(∑ j, residue a j / (a i + a j) ^ 2)) (a i) := by
  let d : ℝ := (-1) ^ Fintype.card ι
  have hfrac (j : ι) : HasDerivAt (fun s => residue a j / (s + a j))
      (-(residue a j / (a i + a j) ^ 2)) (a i) := by
    have h := (hasDerivAt_const (a i) (residue a j)).div
      ((hasDerivAt_id (a i)).add_const (a j)) (ne_of_gt (add_pos (apos i) (apos j)))
    change HasDerivAt (fun s => residue a j / (s + a j))
      ((0 * (a i + a j) - residue a j * 1) / (a i + a j) ^ 2) (a i) at h
    simpa [neg_div] using h
  have hsum := (hasDerivAt_const (a i) d).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hfrac j))
  have hmatch : allPass a =ᶠ[𝓝 (a i)] (fun s => d + ∑ j, residue a j / (s + a j)) := by
    filter_upwards [Ioi_mem_nhds (apos i)] with s hs
    exact allPass_partial_fraction a ha s (fun j => ne_of_gt (add_pos (apos j) hs))
  have h' := hsum.congr_of_eventuallyEq hmatch
  simpa [Finset.sum_neg_distrib] using h'

theorem cauchy_diagonal_residues (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) :
    gram a * Matrix.diagonal (residue a) * gram a =
      Matrix.diagonal (fun i => (residue a i)⁻¹) := by
  apply cauchy_diagonal_identity a (residue a) apos ha
  · intro i k
    have hi := allPass_partial_fraction a ha (a i)
      (fun j => ne_of_gt (add_pos (apos j) (apos i)))
    have hk := allPass_partial_fraction a ha (a k)
      (fun j => ne_of_gt (add_pos (apos j) (apos k)))
    rw [allPass_at_rate] at hi hk
    linarith
  · intro i
    have h := (partial_fraction_derivative_at_rate a apos ha i).unique
      (allPass_derivative_at_rate a apos i)
    linarith

theorem residue_hankel_zero_involution (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) : (hankel a (residue a) 0) ^ 2 = 1 :=
  hankel_zero_involution a (residue a) (residue_ne_zero a apos ha)
    (cauchy_diagonal_residues a apos ha)

theorem residue_hankel_square_conjugacy (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (t : ℝ) :
    (hankel a (residue a) t) ^ 2 =
      hankel a (residue a) 0 * concentration a (residue a) t * hankel a (residue a) 0 :=
  hankel_square_conjugacy a (residue a) t (residue_ne_zero a apos ha)
    (cauchy_diagonal_residues a apos ha)

end OMA.AllPassGram
