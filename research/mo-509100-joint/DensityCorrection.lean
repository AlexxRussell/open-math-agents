import Mathlib

/-!
# Positive density correction from a mean-zero contraction

The fixed point is sought in the closed kernel of the mass functional. A
contraction on that subspace and a small defect at the constant density
give a positive, mass-one solution of the symmetrization equation.
-/

namespace OMA.DensityCorrection

open Function
open scoped NNReal

/-- A contraction of the mean-zero subspace gives an exact positive
solution to (p+Lp=2) when the loss at the unit density is small. -/
theorem exists_positive_symmetrizer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (mass : E →L[ℝ] ℝ) (eval : ι → E →ₗ[ℝ] ℝ) (one : E)
    (L : E →ₗ[ℝ] E) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (mass_one : mass one = 1) (eval_one : ∀ i, eval i one = 1)
    (mass_preserved : ∀ f, mass (L f) = mass f)
    (norm_contracts : ∀ f, mass f = 0 → ‖L f‖ ≤ q*‖f‖)
    (eval_bound : ∀ i f, mass f = 0 → |eval i f| ≤ ‖f‖)
    (small_defect : ‖one-L one‖ < 1-q) :
    ∃ p : E, mass p = 1 ∧ p+L p = (2 : ℝ) • one ∧
      ‖p-one‖ ≤ ‖one-L one‖/(1-q) ∧ ∀ i, 0 < eval i p := by
  let err := one-L one
  have herr : mass err = 0 := by simp [err,mass_preserved]
  let : CompleteSpace mass.ker := mass.isClosed_ker.completeSpace_coe
  let F : mass.ker → mass.ker := fun f =>
    ⟨err-L (f : E), by
      have hf : mass (f : E) = 0 := f.property
      change mass (err-L (f : E)) = 0
      rw [map_sub,herr,mass_preserved,hf,sub_zero]⟩
  let K : ℝ≥0 := ⟨q,hq0⟩
  have hF : ContractingWith K F := by
    refine ⟨by exact hq1, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    have hf : mass (f : E) = 0 := f.property
    have hg : mass (g : E) = 0 := g.property
    have hfg : mass ((f : E)-(g : E)) = 0 := by rw [map_sub,hf,hg,sub_zero]
    change dist (err-L (f : E)) (err-L (g : E)) ≤ q*dist (f : E) (g : E)
    rw [dist_eq_norm,dist_eq_norm,
      show err-L (f : E)-(err-L (g : E)) = -(L ((f : E)-(g : E))) by rw [map_sub]; abel,
      norm_neg]
    exact norm_contracts _ hfg
  let u := hF.fixedPoint
  have hu : IsFixedPt F u := hF.fixedPoint_isFixedPt
  have huEq : err-L (u : E) = (u : E) := congrArg Subtype.val hu
  have hu0 : mass (u : E) = 0 := u.property
  have huBound : ‖(u : E)‖ ≤ ‖err‖/(1-q) := by
    have h := hF.dist_fixedPoint_le (0 : mass.ker)
    change dist (0 : E) (u : E) ≤ dist (0 : E) (err-L 0)/(1-q) at h
    simpa [dist_eq_norm] using h
  have hsmall : ‖err‖/(1-q) < 1 := (div_lt_iff₀ (by linarith)).2 (by simpa [err] using small_defect)
  have huSum : (u : E)+L (u : E) = err := by
    calc
      (u : E)+L (u : E) = (err-L (u : E))+L (u : E) := by rw [huEq]
      _ = err := sub_add_cancel _ _
  refine ⟨one+(u : E), ?_, ?_, ?_, ?_⟩
  · rw [map_add,mass_one,hu0,add_zero]
  · rw [map_add,two_smul]
    calc
      _ = one+L one+((u : E)+L (u : E)) := by abel
      _ = _ := by rw [huSum]; unfold err; abel
  · simpa only [add_comm one (u : E), add_sub_cancel_right] using huBound
  · intro i
    rw [map_add,eval_one]
    have hEval := (eval_bound i (u : E) hu0).trans_lt (huBound.trans_lt hsmall)
    linarith [(abs_lt.mp hEval).1]

/-- Finite correction steps preserve mass and positivity. Their error in the
symmetrization equation decreases geometrically, without a completeness
assumption on the density space. -/
theorem exists_positive_approximate_symmetrizer
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (mass : E →ₗ[ℝ] ℝ) (eval : ι → E →ₗ[ℝ] ℝ) (one : E)
    (L : E →ₗ[ℝ] E) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (mass_one : mass one = 1) (eval_one : ∀ i, eval i one = 1)
    (mass_preserved : ∀ f, mass (L f) = mass f)
    (norm_contracts : ∀ f, mass f = 0 → ‖L f‖ ≤ q*‖f‖)
    (eval_bound : ∀ i f, mass f = 0 → |eval i f| ≤ ‖f‖)
    (small_defect : ‖one-L one‖ < 1-q) (n : ℕ) :
    ∃ p : E, mass p = 1 ∧ ‖p+L p-(2 : ℝ) • one‖ ≤ q^n*‖one-L one‖ ∧
      ‖p-one‖ ≤ ‖one-L one‖/(1-q) ∧ ∀ i, 0 < eval i p := by
  let err := one-L one
  let radius := ‖err‖/(1-q)
  have hpos : 0 < 1-q := by linarith
  have hrad : radius*(1-q) = ‖err‖ := by
    dsimp [radius]
    exact div_mul_cancel₀ _ hpos.ne'
  have hrad0 : 0 ≤ radius := div_nonneg (norm_nonneg _) hpos.le
  have hrad1 : radius < 1 := (div_lt_iff₀ hpos).2 (by simpa [err] using small_defect)
  have herr : mass err = 0 := by simp [err,mass_preserved]
  let u : ℕ → E := Nat.rec 0 (fun _ e => err-L e)
  have u0 : u 0 = 0 := rfl
  have us (j : ℕ) : u (j+1) = err-L (u j) := rfl
  have hu0 (j : ℕ) : mass (u j) = 0 := by
    induction j with
    | zero => rw [u0,map_zero]
    | succ j ih => rw [us,map_sub,herr,mass_preserved,ih,sub_zero]
  have huBound (j : ℕ) : ‖u j‖ ≤ radius := by
    induction j with
    | zero => simpa [u0] using hrad0
    | succ j ih =>
      rw [us]
      calc
        _ ≤ ‖err‖+‖L (u j)‖ := norm_sub_le _ _
        _ ≤ ‖err‖+q*‖u j‖ := add_le_add le_rfl (norm_contracts _ (hu0 j))
        _ ≤ ‖err‖+q*radius := add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hq0)
        _ = radius := by linarith only [hrad]
  let residual := fun j => u j+L (u j)-err
  have residual_mean (j : ℕ) : mass (residual j) = 0 := by
    simp [residual,mass_preserved,hu0,herr]
  have residual_step (j : ℕ) : residual (j+1) = -L (residual j) := by
    dsimp only [residual]
    simp only [us,map_sub,map_add]
    abel
  have residual_bound (j : ℕ) : ‖residual j‖ ≤ q^j*‖err‖ := by
    induction j with
    | zero => simp [residual,u0]
    | succ j ih =>
      rw [residual_step,norm_neg,pow_succ']
      exact (norm_contracts _ (residual_mean j)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hq0)
  refine ⟨one+u n, ?_, ?_, ?_, ?_⟩
  · rw [map_add,mass_one,hu0,add_zero]
  · rw [map_add,two_smul,show one+u n+(L one+L (u n))-(one+one) = residual n by
      dsimp [residual,err]; abel]
    exact residual_bound n
  · simpa only [add_comm one (u n), add_sub_cancel_right] using huBound n
  · intro i
    rw [map_add,eval_one]
    have hEval := (eval_bound i (u n) (hu0 n)).trans_lt ((huBound n).trans_lt hrad1)
    linarith [(abs_lt.mp hEval).1]

end OMA.DensityCorrection

#print axioms OMA.DensityCorrection.exists_positive_symmetrizer
#print axioms OMA.DensityCorrection.exists_positive_approximate_symmetrizer
