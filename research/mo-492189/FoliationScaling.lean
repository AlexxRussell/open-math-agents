import Mathlib

/-!
The metric lower bound and the analytic effect of time reparametrization
for the counterexample to the proposed estimate in MathOverflow 492189.
The Riemannian identifications for the warped cylinder are in Foliation.md.
-/

namespace OMA.FoliationScaling

open Set Metric MeasureTheory
open scoped ENNReal

theorem diam_le_diam_add_twice_hausdorff {α : Type*} [MetricSpace α]
    {s t : Set α} (hs : IsCompact s) (ht : IsCompact t)
    (hsn : s.Nonempty) (htn : t.Nonempty) :
    diam s ≤ diam t + 2 * hausdorffDist s t := by
  have hfin : hausdorffEDist s t ≠ ∞ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hsn htn hs.isBounded ht.isBounded
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hnear : hausdorffDist s t < hausdorffDist s t + ε / 2 := by linarith
  apply diam_le_of_forall_dist_le
  · linarith [diam_nonneg (s := t), hausdorffDist_nonneg (s := s) (t := t)]
  intro x hx y hy
  obtain ⟨x', hx', hd₁⟩ := exists_dist_lt_of_hausdorffDist_lt hx hnear hfin
  obtain ⟨y', hy', hd₂⟩ := exists_dist_lt_of_hausdorffDist_lt hy hnear hfin
  have hmiddle := dist_le_diam_of_mem ht.isBounded hx' hy'
  have htri₁ := dist_triangle x x' y
  have htri₂ := dist_triangle x' y' y
  rw [dist_comm y' y] at htri₂
  linarith

theorem gh_distance_ge_half_diameter_gap (X : Type*) (Y : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    (diam (univ : Set X) - diam (univ : Set Y)) / 2 ≤ GromovHausdorff.ghDist X Y := by
  obtain ⟨f, g, hf, hg, hdist⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  have h := diam_le_diam_add_twice_hausdorff (isCompact_range hf.continuous)
    (isCompact_range hg.continuous) (range_nonempty f) (range_nonempty g)
  rw [hf.diam_range, hg.diam_range, ← hdist] at h
  linarith

theorem deriv_time_dilation {a : ℝ → ℝ} (ha : Differentiable ℝ a) (T t : ℝ) :
    deriv (fun s => a (s / T)) t = T⁻¹ * deriv a (t / T) := by
  have h := (ha (t / T)).hasDerivAt.comp t ((hasDerivAt_id t).div_const T)
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h.deriv

noncomputable def timeDilation {α : Type*} [MeasurableSpace α] (T : ℝ) (hT : T ≠ 0) :
    (ℝ × α) ≃ᵐ (ℝ × α) :=
  (Homeomorph.mulRight₀ T hT).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl α)

theorem eLpNorm_time_dilation {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℝ × α)) (f : ℝ × α → ℝ) (p : ℝ≥0∞) {T : ℝ} (hT : 0 < T) :
    eLpNorm (T⁻¹ • (f ∘ (timeDilation T hT.ne').symm)) p
        (μ.map (timeDilation T hT.ne')) =
      ENNReal.ofReal T⁻¹ * eLpNorm f p μ := by
  rw [eLpNorm_const_smul, (timeDilation T hT.ne').measurableEmbedding.eLpNorm_map_measure]
  simp [Function.comp_def, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hT)]

theorem no_uniform_bound_for_dilations {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℝ × α)) (f : ℝ × α → ℝ) (p : ℝ≥0∞)
    (hfin : eLpNorm f p μ < ∞) {D : ℝ} (hD : 0 < D) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (hT : 0 < T),
      ENNReal.ofReal D ≤ ENNReal.ofReal C *
        eLpNorm (T⁻¹ • (f ∘ (timeDilation T hT.ne').symm)) p
          (μ.map (timeDilation T hT.ne')) := by
  rintro ⟨C, hC, h⟩
  let K := (eLpNorm f p μ).toReal
  let T := (C * K + 1) / D
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hT : 0 < T := div_pos (by positivity) hD
  specialize h T hT
  rw [eLpNorm_time_dilation μ f p hT] at h
  have hright : ENNReal.ofReal C * (ENNReal.ofReal T⁻¹ * eLpNorm f p μ) ≠ ∞ := by
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne
  have hr := ENNReal.toReal_mono hright h
  simp only [ENNReal.toReal_ofReal hD.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le)] at hr
  change D ≤ C * (T⁻¹ * K) at hr
  have ht : D * T ≤ C * K :=
    (le_div_iff₀ hT).1 (by simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hr)
  dsimp [T] at ht
  field_simp at ht
  nlinarith

end OMA.FoliationScaling
