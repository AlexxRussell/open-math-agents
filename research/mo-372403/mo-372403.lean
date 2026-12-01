import OMAStatements.S_mo_372403
import Mathlib

/-!
# Rigidity of two-well gradients on a disk

A Lipschitz surjection with two orientation-preserving, rank-one-connected
gradient values agrees with a rotation on the disk. In coordinates aligned
with the common derivative direction, vertical chords are affine segments.
Their transverse coordinates increase, so surjectivity matches entire chords.
Comparing their lengths and midpoints makes the normalized map the identity.

The original question and its discussion of the Ball–James representation are
at https://mathoverflow.net/questions/372403. The proof derives the chord
representation directly by Fubini and the fundamental theorem of calculus.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace DiskAnalytic

/-- The closed unit disk in Cartesian coordinates. -/
def disk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The open unit disk in Cartesian coordinates. -/
def openDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

lemma isClosed_disk : IsClosed disk :=
  isClosed_le (by fun_prop) continuous_const

lemma isOpen_openDisk : IsOpen openDisk :=
  isOpen_lt (by fun_prop) continuous_const

lemma openDisk_subset_disk : openDisk ⊆ disk := by
  intro p h
  exact show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from le_of_lt h

lemma closure_openDisk : closure openDisk = disk := by
  refine Subset.antisymm (closure_minimal openDisk_subset_disk isClosed_disk) ?_
  intro p hp
  let f : ℝ → ℝ × ℝ := fun a => a • p
  have hf : Continuous f := by fun_prop
  have h1 : (1 : ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo (by norm_num)]; simp
  have hmap : f '' Ioo 0 1 ⊆ openDisk := by
    rintro _ ⟨a, ha, rfl⟩
    change 0 < a ∧ a < 1 at ha
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
    change (a * p.1) ^ 2 + (a * p.2) ^ 2 < 1
    calc
      _ = a ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
      _ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (sq_nonneg a)
      _ < 1 := by nlinarith [sq_lt_sq' (by linarith : -1 < a) ha.2]
  have h := image_closure_subset_closure_image hf (mem_image_of_mem f h1)
  simpa [f] using closure_mono hmap h

private lemma abs_le_of_mem_uIcc_zero {x t : ℝ} (hx : x ∈ uIcc 0 t) : |x| ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [uIcc_of_le ht] at hx
    rw [abs_of_nonneg hx.1, abs_of_nonneg ht]
    exact hx.2
  · rw [uIcc_of_ge ht.le] at hx
    rw [abs_of_nonpos hx.2, abs_of_nonpos ht.le, neg_le_neg_iff]
    exact hx.1

private lemma abs_lt_of_mem_uIcc_zero {x t : ℝ} (hx : x ∈ uIcc 0 t) (hne : x ≠ t) :
    |x| < |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [uIcc_of_le ht] at hx
    rw [abs_of_nonneg hx.1, abs_of_nonneg ht]
    exact lt_of_le_of_ne hx.2 hne
  · rw [uIcc_of_ge ht.le] at hx
    rw [abs_of_nonpos hx.2, abs_of_nonpos ht.le, neg_lt_neg_iff]
    exact lt_of_le_of_ne hx.1 hne.symm

private lemma slice_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ × ℝ → E} {K : ℝ≥0}
    (hu : LipschitzOnWith K u disk) (b : E) (s : ℝ)
    (hderiv : ∀ᵐ x : ℝ ∂volume, s ^ 2 + x ^ 2 < 1 →
      HasDerivAt (fun y : ℝ => u (s, y)) b x)
    (t : ℝ) (hp : (s, t) ∈ disk) : u (s, t) = u (s, 0) + t • b := by
  change s ^ 2 + t ^ 2 ≤ 1 at hp
  have hmaps : MapsTo (fun x : ℝ => (s, x)) (uIcc 0 t) disk := by
    intro x hx
    change s ^ 2 + x ^ 2 ≤ 1
    have hsq : x ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (abs_nonneg t)).2 (abs_le_of_mem_uIcc_zero hx)
    linarith
  have hcoord : LipschitzWith 1 (fun x : ℝ => (s, x)) := LipschitzWith.prodMk_left s
  have hL := hu.comp hcoord.lipschitzOnWith hmaps
  have hAC : AbsolutelyContinuousOnInterval (fun x : ℝ => u (s, x) - x • b) 0 t :=
    hL.absolutelyContinuousOnInterval.sub
      (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop))
  have hzero : ∀ᵐ x : ℝ ∂volume, x ∈ uIcc 0 t →
      HasDerivAt (fun y : ℝ => u (s, y) - y • b) 0 x := by
    filter_upwards [hderiv, Measure.ae_ne volume t] with x hdx hxt hx
    have hsq : x ^ 2 < t ^ 2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg x) (abs_nonneg t)).2 (abs_lt_of_mem_uIcc_zero hx hxt)
    have hlin : HasDerivAt (fun y : ℝ => y • b) b x := by
      simpa using (hasDerivAt_id x).smul_const b
    change HasDerivAt ((fun y : ℝ => u (s, y)) - (fun y : ℝ => y • b)) 0 x
    simpa only [sub_self] using (hdx (by linarith)).sub hlin
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  have h0 : u (s, 0) = C := by simpa using hC 0 (left_mem_uIcc)
  exact sub_eq_iff_eq_add.mp ((hC t right_mem_uIcc).trans h0.symm)

/-- A constant almost-everywhere vertical derivative gives the same affine law on every chord. -/
theorem vertical_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℝ × ℝ → E} {K : ℝ≥0}
    (hu : LipschitzOnWith K u disk) (b : E)
    (hderiv : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 →
      HasDerivAt (fun t : ℝ => u (p.1, t)) b p.2)
    (s t : ℝ) (hp : (s, t) ∈ disk) : u (s, t) = u (s, 0) + t • b := by
  let v : ℝ × ℝ → E := fun p => u (p.1, 0) + p.2 • b
  have hproj : MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) disk disk := by
    intro p hp
    change p.1 ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
    linarith [sq_nonneg p.2]
  have hv : ContinuousOn v disk :=
    (hu.continuousOn.comp (by fun_prop) hproj).add (by fun_prop)
  have hc : IsClosed {p ∈ disk | u p = v p} :=
    isClosed_disk.isClosed_eq hu.continuousOn hv
  rw [Measure.volume_eq_prod ℝ ℝ] at hderiv
  have hgood : ∀ᵐ s : ℝ ∂volume, ∀ t : ℝ, (s,t) ∈ disk → u (s,t) = v (s,t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hderiv] with s hs
    exact fun t => slice_affine hu b s hs t
  have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ disk → u p = v p := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hm : MeasurableSet {p : ℝ × ℝ | p ∈ disk → u p = v p} := by
      have heq : {p : ℝ × ℝ | p ∈ disk → u p = v p} =
          diskᶜ ∪ {p ∈ disk | u p = v p} := by
        ext p
        by_cases hh : p ∈ disk <;> simp [hh]
      rw [heq]
      exact isClosed_disk.measurableSet.compl.union hc.measurableSet
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hgood] with s hs
    exact Eventually.of_forall (hs ·)
  have he : u =ᵐ[volume.restrict openDisk] v := by
    change ∀ᵐ p : ℝ × ℝ ∂(volume.restrict openDisk), u p = v p
    rw [ae_restrict_iff' isOpen_openDisk.measurableSet]
    exact hae.mono fun p h hmem => h (openDisk_subset_disk hmem)
  have ho : EqOn u v openDisk :=
    Measure.eqOn_open_of_ae_eq he isOpen_openDisk
      (hu.continuousOn.mono openDisk_subset_disk) (hv.mono openDisk_subset_disk)
  have hsubset : openDisk ⊆ {p ∈ disk | u p = v p} :=
    fun p h => ⟨openDisk_subset_disk h, ho h⟩
  have hclose := closure_minimal hsubset hc
  rw [closure_openDisk] at hclose
  exact (hclose hp).2

end DiskAnalytic

namespace OMA.DiskChords

/-- The closed unit disk in product coordinates. -/
def unitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

@[simp] theorem mem_unitDisk {p : ℝ × ℝ} :
    p ∈ unitDisk ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := Iff.rfl

private noncomputable def radius (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

theorem fst_mem_interval {p : ℝ × ℝ} (hp : p ∈ unitDisk) :
    p.1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp' := mem_unitDisk.mp hp
  have hsq : p.1 ^ 2 ≤ 1 := by linarith [sq_nonneg p.2]
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq)

private theorem radius_sq {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    radius s ^ 2 = 1 - s ^ 2 := by
  apply Real.sq_sqrt
  exact sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hs))

private theorem radius_nonneg (s : ℝ) : 0 ≤ radius s := Real.sqrt_nonneg _

private theorem radius_le_one (s : ℝ) : radius s ≤ 1 := by
  simpa [radius] using Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg s))

private theorem mem_chord {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s, t) ∈ unitDisk ↔ -radius s ≤ t ∧ t ≤ radius s := by
  change s ^ 2 + t ^ 2 ≤ 1 ↔ _
  have hsq : s ^ 2 + t ^ 2 ≤ 1 ↔ |t| ^ 2 ≤ radius s ^ 2 := by
    rw [sq_abs, radius_sq hs]
    constructor <;> intro hh <;> linarith
  rw [hsq, sq_le_sq₀ (abs_nonneg _) (radius_nonneg _), abs_le]

/-- A positive constant vertical stretch of the disk, with strictly increasing
horizontal component, preserves the disk only when both coordinates agree with
the identity on the disk. -/
theorem normalized_disk_chords {g h : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hg : StrictMonoOn g (Set.Icc (-1 : ℝ) 1))
    (himage : (fun p : ℝ × ℝ => (g p.1, h p.1 + lam * p.2)) '' unitDisk =
      unitDisk) :
    lam = 1 ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, g s = s ∧ h s = 0 := by
  let U : ℝ × ℝ → ℝ × ℝ := fun p => (g p.1, h p.1 + lam * p.2)
  change U '' unitDisk = unitDisk at himage
  have maps : Set.MapsTo U unitDisk unitDisk := by
    intro p hp
    rw [← himage]
    exact Set.mem_image_of_mem U hp
  have onto : Set.SurjOn U unitDisk unitDisk := by
    intro q hq
    rwa [himage]
  have g_mem {s} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : g s ∈ Set.Icc (-1 : ℝ) 1 := by
    have hp : (s, (0 : ℝ)) ∈ unitDisk :=
      (mem_chord hs).mpr ⟨by linarith [radius_nonneg s], radius_nonneg s⟩
    exact fst_mem_interval (maps hp)
  have chord_data {s} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      h s = 0 ∧ lam * radius s = radius (g s) := by
    have hgs := g_mem hs
    have lower : (s, -radius s) ∈ unitDisk :=
      (mem_chord hs).mpr ⟨le_rfl, by linarith [radius_nonneg s]⟩
    have upper : (s, radius s) ∈ unitDisk :=
      (mem_chord hs).mpr ⟨by linarith [radius_nonneg s], le_rfl⟩
    have lower' : -radius (g s) ≤ h s + lam * -radius s :=
      ((mem_chord hgs).mp (maps lower)).1
    have upper' : h s + lam * radius s ≤ radius (g s) :=
      ((mem_chord hgs).mp (maps upper)).2
    have preimage_bounds (t : ℝ) (ht : (g s, t) ∈ unitDisk) :
        h s - lam * radius s ≤ t ∧ t ≤ h s + lam * radius s := by
      obtain ⟨p, hp, hU⟩ := onto ht
      have hpx : p.1 = s :=
        hg.injOn (fst_mem_interval hp) hs (congrArg Prod.fst hU)
      have hpy : h s + lam * p.2 = t := by
        have hy := congrArg Prod.snd hU
        change h p.1 + lam * p.2 = t at hy
        rwa [hpx] at hy
      have hp' : (s, p.2) ∈ unitDisk := by
        rw [← hpx]
        exact hp
      obtain ⟨hleft, hright⟩ := (mem_chord hs).mp hp'
      constructor
      · linarith [mul_le_mul_of_nonneg_left hleft hlam.le]
      · linarith [mul_le_mul_of_nonneg_left hright hlam.le]
    have lowest : (g s, -radius (g s)) ∈ unitDisk :=
      (mem_chord hgs).mpr ⟨le_rfl, by linarith [radius_nonneg (g s)]⟩
    have highest : (g s, radius (g s)) ∈ unitDisk :=
      (mem_chord hgs).mpr ⟨by linarith [radius_nonneg (g s)], le_rfl⟩
    have hlow := (preimage_bounds _ lowest).1
    have hhigh := (preimage_bounds _ highest).2
    constructor <;> linarith
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have horigin : ((0 : ℝ), (0 : ℝ)) ∈ unitDisk := by norm_num
  obtain ⟨p, hp, hp0⟩ := onto horigin
  have hp1 : g p.1 = 0 := congrArg Prod.fst hp0
  have hr0 : radius 0 = 1 := by norm_num [radius]
  have hlam_le : lam ≤ 1 := by
    have he := (chord_data hzero).2
    rw [hr0, mul_one] at he
    rw [he]
    exact radius_le_one _
  have hlam_ge : 1 ≤ lam := by
    have he := (chord_data (fst_mem_interval hp)).2
    rw [hp1, hr0] at he
    rw [← he]
    simpa using mul_le_mul_of_nonneg_left (radius_le_one p.1) hlam.le
  have hlam_one : lam = 1 := le_antisymm hlam_le hlam_ge
  have sq_id {s} (hs : s ∈ Set.Icc (-1 : ℝ) 1) : g s ^ 2 = s ^ 2 := by
    have he := (chord_data hs).2
    rw [hlam_one, one_mul] at he
    have hsquares := congrArg (fun x : ℝ => x ^ 2) he
    change radius s ^ 2 = radius (g s) ^ 2 at hsquares
    rw [radius_sq hs, radius_sq (g_mem hs)] at hsquares
    linarith
  have g_zero : g 0 = 0 := by simpa using sq_id hzero
  refine ⟨hlam_one, fun s hs => ⟨?_, (chord_data hs).1⟩⟩
  have hprod : (g s - s) * (g s + s) = 0 := by nlinarith [sq_id hs]
  rcases mul_eq_zero.mp hprod with hd | hsum
  · exact sub_eq_zero.mp hd
  · rcases le_total s 0 with hsneg | hspos
    · have hgneg := hg.monotoneOn hs hzero hsneg
      linarith
    · have hgpos := hg.monotoneOn hzero hs hspos
      linarith

end OMA.DiskChords

namespace OMA.DiskAssembly
open Set MeasureTheory Filter
open scoped NNReal Interval

/-- A uniform a.e. lower derivative bound makes a Lipschitz function strictly increasing. -/
theorem strictMono_disk_axis {g : ℝ → ℝ} {K : ℝ≥0} {c : ℝ} (hc : 0 < c)
    (hlip : LipschitzOnWith K g (Icc (-1) 1))
    (hder : ∀ᵐ s : ℝ, s ∈ Ioo (-1 : ℝ) 1 → c ≤ deriv g s) :
    StrictMonoOn g (Icc (-1) 1) := by
  intro a ha b hb hab
  have hsub : uIcc a b ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hab.le]
    exact Icc_subset_Icc ha.1 hb.2
  have hAC := (hlip.mono hsub).absolutelyContinuousOnInterval
  have hbound : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Icc a b)] deriv g := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a) (b := b))]
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hder] with x hx hmem
    exact hx ⟨lt_of_le_of_lt ha.1 hmem.1, lt_of_lt_of_le hmem.2 hb.2⟩
  have hi := intervalIntegral.integral_mono_ae_restrict hab.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume a b)
    hAC.intervalIntegrable_deriv hbound
  rw [hAC.integral_deriv_eq_sub, intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  nlinarith [mul_pos (sub_pos.mpr hab) hc]

/-- An a.e. condition depending only on the horizontal coordinate descends from an open disk. -/
theorem disk_ae_axis {P : ℝ → Prop}
    (h : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 → P p.1) :
    ∀ᵐ s : ℝ, s ∈ Ioo (-1 : ℝ) 1 → P s := by
  rw [Measure.volume_eq_prod ℝ ℝ] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs hi
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hi.2) (sub_pos.mpr hi.1)]
  let t := Real.sqrt (1 - s ^ 2)
  have ht : 0 < t := Real.sqrt_pos.2 hpos
  have hmeas : volume (Ioo (0 : ℝ) t) ≠ 0 := by simp [Real.volume_Ioo, ht]
  obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeas (ae_restrict_of_ae hs)
  apply hz'
  have power : t ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  nlinarith [mul_pos (sub_pos.mpr hz.2) (add_pos ht hz.1)]
end OMA.DiskAssembly

namespace OMA.DiskCoords

open Matrix WithLp
open scoped Matrix

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def vec (s t : ℝ) : E := toLp 2 ![s,t]

@[simp] theorem vec_zero (s t : ℝ) : vec s t 0 = s := rfl
@[simp] theorem vec_one (s t : ℝ) : vec s t 1 = t := rfl

theorem vec_coordinates (x : E) : vec (x 0) (x 1) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem matrix_vec (M : Mat) (s t : ℝ) :
    M.toEuclideanLin (vec s t) =
      vec (M 0 0*s+M 0 1*t) (M 1 0*s+M 1 1*t) := by
  rw [Matrix.toLpLin_apply, Matrix.mulVec_fin_two]
  rfl

private theorem linear_det (M : Mat) : LinearMap.det M.toEuclideanLin = M.det := by
  change LinearMap.det (Matrix.toLpLin 2 2 M) = M.det
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

private def rotationMatrix (v : E) : Mat :=
  !![v 1, v 0; -v 0, v 1]

private theorem unit_sq {v : E} (hv : ‖v‖ = 1) : v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two, hv] at h
  linarith

private theorem rotation_det {v : E} (hv : ‖v‖ = 1) : (rotationMatrix v).det = 1 := by
  simp [Matrix.det_fin_two, rotationMatrix]
  nlinarith [unit_sq hv]

noncomputable def rotation (v : E) (hv : ‖v‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (rotationMatrix v).toEuclideanLin.equivOfDetNeZero (by
    rw [linear_det, rotation_det hv]
    norm_num)
  norm_map' x := by
    change ‖(rotationMatrix v).toEuclideanLin x‖ = ‖x‖
    have hn : ‖(rotationMatrix v).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      conv_lhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      conv_rhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [← vec_coordinates x, matrix_vec]
      simp [rotationMatrix]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * unit_sq hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with h | h
    · exact h
    · linarith [norm_nonneg ((rotationMatrix v).toEuclideanLin x), norm_nonneg x]

theorem rotation_apply_vec (v : E) (hv : ‖v‖ = 1) (s t : ℝ) :
    rotation v hv (vec s t) = vec (v 1*s+v 0*t) ((-v 0)*s+v 1*t) := by
  change (rotationMatrix v).toEuclideanLin (vec s t) = _
  simp [matrix_vec, rotationMatrix]

theorem rotation_positive_orientation (v : E) (hv : ‖v‖ = 1) :
    LinearMap.det (rotation v hv).toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det (rotationMatrix v).toEuclideanLin = 1
  rw [linear_det, rotation_det hv]

private theorem exists_common_axis (A B : Mat) (hr : (A - B).rank = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ A.toEuclideanLin w = B.toEuclideanLin w := by
  have hR : Module.finrank ℝ (LinearMap.range (A - B).toEuclideanLin) = 1 := by
    change Module.finrank ℝ (LinearMap.range (Matrix.toLpLin 2 2 (A - B))) = 1
    rw [Matrix.toLpLin_eq_toLin, ← Matrix.rank_eq_finrank_range_toLin, hr]
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  have he := (A - B).toEuclideanLin.finrank_range_add_finrank_ker
  rw [hR, hdim] at he
  have hker : LinearMap.ker (A - B).toEuclideanLin ≠ ⊥ := by
    intro e
    have h0 : Module.finrank ℝ (LinearMap.ker (A - B).toEuclideanLin) = 0 :=
      Submodule.finrank_eq_zero.mpr e
    omega
  obtain ⟨z, hz, hzn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hzn
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · have hz' : (A - B).toEuclideanLin z = 0 := LinearMap.mem_ker.mp hz
    have h : A.toEuclideanLin z = B.toEuclideanLin z := by
      rw [map_sub, LinearMap.sub_apply] at hz'
      exact sub_eq_zero.mp hz'
    simp only [map_smul, h]

private theorem normalized_unit {b : E} (hb : b ≠ 0) : ‖‖b‖⁻¹ • b‖ = 1 := by
  have h : 0 < ‖b‖ := norm_pos_iff.mpr hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

private theorem output_nonzero (A : Mat) (hA : 0 < A.det) {w : E} (hw : ‖w‖ = 1) :
    A.toEuclideanLin w ≠ 0 := by
  intro h
  have hk : A.toEuclideanLin.ker ≠ ⊥ := by
    intro e
    have hm : w ∈ A.toEuclideanLin.ker := LinearMap.mem_ker.mpr h
    rw [e, Submodule.mem_bot] at hm
    simp [hm] at hw
  have h0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk
  rw [linear_det] at h0
  exact hA.ne' h0

private theorem normalized_columns (M : Mat) {v b : E} (hv : ‖v‖ = 1) (hb : b ≠ 0)
    (hMv : M.toEuclideanLin v = b) :
    let I := rotation v hv
    let O := rotation (‖b‖⁻¹ • b) (normalized_unit hb)
    O.symm (M.toEuclideanLin (I (vec 0 1))) = vec 0 ‖b‖ ∧
    (O.symm (M.toEuclideanLin (I (vec 1 0)))) 0 = M.det / ‖b‖ := by
  dsimp only
  let I := rotation v hv
  let O := rotation (‖b‖⁻¹ • b) (normalized_unit hb)
  have hIv : I (vec 0 1) = v := by
    rw [show I = rotation v hv from rfl, rotation_apply_vec]
    simpa using vec_coordinates v
  have hOb : O (vec 0 ‖b‖) = b := by
    rw [show O = _ from rfl, rotation_apply_vec]
    have hp : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hc (x : ℝ) : (‖b‖⁻¹ * x) * ‖b‖ = x := by
      rw [mul_comm (‖b‖⁻¹) x, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    simpa [PiLp.smul_apply, hc] using vec_coordinates b
  have hy : O.symm (M.toEuclideanLin (I (vec 0 1))) = vec 0 ‖b‖ := by
    apply O.injective
    simp [hIv, hMv, hOb]
  refine ⟨hy, ?_⟩
  let N : E →ₗ[ℝ] E := O.symm.toLinearEquiv.toLinearMap.comp
      (M.toEuclideanLin.comp I.toLinearEquiv.toLinearMap)
  let Q : Mat := Matrix.toEuclideanLin.symm N
  have hQ : Q.toEuclideanLin = N := Matrix.toEuclideanLin.apply_symm_apply N
  have hc : O.toLinearEquiv.toLinearMap.comp N =
      M.toEuclideanLin.comp I.toLinearEquiv.toLinearMap := by
    ext x
    simp [N]
  have ho : LinearMap.det O.toLinearEquiv.toLinearMap = 1 :=
    rotation_positive_orientation _ _
  have hi : LinearMap.det I.toLinearEquiv.toLinearMap = 1 :=
    rotation_positive_orientation _ _
  have hd : Q.det = M.det := calc
    Q.det = LinearMap.det N := (linear_det Q).symm.trans (congrArg LinearMap.det hQ)
    _ = LinearMap.det O.toLinearEquiv.toLinearMap * LinearMap.det N := by rw [ho, one_mul]
    _ = LinearMap.det (O.toLinearEquiv.toLinearMap.comp N) :=
      (LinearMap.det_comp O.toLinearEquiv.toLinearMap N).symm
    _ = LinearMap.det (M.toEuclideanLin.comp I.toLinearEquiv.toLinearMap) :=
      congrArg LinearMap.det hc
    _ = M.det := by rw [LinearMap.det_comp, hi, linear_det, mul_one]
  have hsecond : Q.toEuclideanLin (vec 0 1) = vec 0 ‖b‖ := by
    simpa [hQ, N] using hy
  have h01 : Q 0 1 = 0 := by
    simpa [matrix_vec] using congrArg (fun x : E => x 0) hsecond
  have h11 : Q 1 1 = ‖b‖ := by
    simpa [matrix_vec] using congrArg (fun x : E => x 1) hsecond
  have hfirst : (O.symm (M.toEuclideanLin (I (vec 1 0)))) 0 = Q 0 0 := by
    have he : Q.toEuclideanLin (vec 1 0) = O.symm (M.toEuclideanLin (I (vec 1 0))) := by
      exact congrArg (fun f : E →ₗ[ℝ] E => f (vec 1 0)) hQ
    simpa [matrix_vec] using (congrArg (fun x : E => x 0) he).symm
  rw [hfirst, eq_div_iff (norm_ne_zero_iff.mpr hb)]
  simpa [Matrix.det_fin_two, h01, h11] using hd

/-- Positive oriented isometric input and output frames for the rank-one pair.
The second columns coincide, and both first columns have positive first entry. -/
theorem exists_normal_form (A B : Mat) (hA : 0 < A.det) (hB : 0 < B.det)
    (hr : (A - B).rank = 1) :
    ∃ (I O : E ≃ₗᵢ[ℝ] E) (lam : ℝ), 0 < lam ∧
      O.symm (A.toEuclideanLin (I (vec 0 1))) = vec 0 lam ∧
      O.symm (B.toEuclideanLin (I (vec 0 1))) = vec 0 lam ∧
      (O.symm (A.toEuclideanLin (I (vec 1 0)))) 0 = A.det / lam ∧
      (O.symm (B.toEuclideanLin (I (vec 1 0)))) 0 = B.det / lam ∧
      0 < A.det / lam ∧ 0 < B.det / lam := by
  obtain ⟨v, hv, h⟩ := exists_common_axis A B hr
  let b := A.toEuclideanLin v
  have hb := output_nonzero A hA hv
  have ha := normalized_columns A hv hb (rfl : A.toEuclideanLin v = b)
  have hb' := normalized_columns B hv hb (h.symm : B.toEuclideanLin v = b)
  have hp : 0 < ‖b‖ := norm_pos_iff.mpr hb
  exact ⟨rotation v hv, rotation (‖b‖⁻¹ • b) (normalized_unit hb), ‖b‖, hp,
    ha.1, hb'.1, ha.2, hb'.2, div_pos hA hp, div_pos hB hp⟩

end OMA.DiskCoords

namespace OMA.DiskTransfer

open Filter MeasureTheory Set
open scoped NNReal Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The closed unit disk in Cartesian coordinates. -/
def disk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The two Cartesian coordinates of a Euclidean vector. -/
noncomputable def pack : E ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem pack_apply (x : E) : pack x = (x 0, x 1) := rfl

@[simp] theorem pack_symm_apply (p : ℝ × ℝ) :
    pack.symm p = WithLp.toLp 2 ![p.1, p.2] := rfl

/-- A coordinate chart from the Cartesian plane into the chosen input axes. -/
noncomputable def inputChart (I : E ≃ₗᵢ[ℝ] E) : (ℝ × ℝ) ≃L[ℝ] E :=
  pack.symm.trans I.toContinuousLinearEquiv

/-- The inverse coordinate chart for the chosen output axes. -/
noncomputable def outputChart (O : E ≃ₗᵢ[ℝ] E) : E ≃L[ℝ] (ℝ × ℝ) :=
  (inputChart O).symm

@[simp] theorem inputChart_apply (I : E ≃ₗᵢ[ℝ] E) (p : ℝ × ℝ) :
    inputChart I p = I (WithLp.toLp 2 ![p.1, p.2]) := rfl

@[simp] theorem outputChart_apply (O : E ≃ₗᵢ[ℝ] E) (x : E) :
    outputChart O x = ((O.symm x) 0, (O.symm x) 1) := rfl

/-- The original map written in the selected input and output coordinates. -/
noncomputable def normalizedMap (I O : E ≃ₗᵢ[ℝ] E) (u : E → E) :
    ℝ × ℝ → ℝ × ℝ :=
  outputChart O ∘ u ∘ inputChart I

@[simp] theorem normalizedMap_apply (I O : E ≃ₗᵢ[ℝ] E) (u : E → E) (p : ℝ × ℝ) :
    normalizedMap I O u p = outputChart O (u (inputChart I p)) := rfl

/-- The change of coordinates of a derivative. -/
noncomputable def normalizedCLM (I O : E ≃ₗᵢ[ℝ] E) (M : E →L[ℝ] E) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (outputChart O).toContinuousLinearMap.comp
    (M.comp (inputChart I).toContinuousLinearMap)

@[simp] theorem normalizedCLM_apply (I O : E ≃ₗᵢ[ℝ] E) (M : E →L[ℝ] E) (p : ℝ × ℝ) :
    normalizedCLM I O M p = outputChart O (M (inputChart I p)) := rfl

private theorem norm_sq_inputChart (I : E ≃ₗᵢ[ℝ] E) (p : ℝ × ℝ) :
    ‖inputChart I p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [inputChart_apply, I.norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

theorem input_mem_closedBall_iff (I : E ≃ₗᵢ[ℝ] E) (p : ℝ × ℝ) :
    inputChart I p ∈ Metric.closedBall 0 1 ↔ p ∈ disk := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _),
    norm_sq_inputChart]
  rfl

theorem input_mem_ball_iff (I : E ≃ₗᵢ[ℝ] E) (p : ℝ × ℝ) :
    inputChart I p ∈ Metric.ball 0 1 ↔ p.1 ^ 2 + p.2 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  simpa only [one_pow, norm_sq_inputChart] using
    (sq_lt_sq₀ (norm_nonneg (inputChart I p)) zero_le_one).symm

theorem input_mapsTo_disk (I : E ≃ₗᵢ[ℝ] E) :
    MapsTo (inputChart I) disk (Metric.closedBall 0 1) :=
  fun p hp => (input_mem_closedBall_iff I p).2 hp

theorem input_image_disk (I : E ≃ₗᵢ[ℝ] E) :
    inputChart I '' disk = Metric.closedBall 0 1 := by
  have hpre : (inputChart I) ⁻¹' Metric.closedBall 0 1 = disk :=
    Set.ext fun p => input_mem_closedBall_iff I p
  rw [← hpre, Set.image_preimage_eq _ (inputChart I).surjective]

theorem output_image_closedBall (O : E ≃ₗᵢ[ℝ] E) :
    outputChart O '' Metric.closedBall 0 1 = disk := by
  rw [← input_image_disk O, Set.image_image]
  change (fun p => (inputChart O).symm (inputChart O p)) '' disk = disk
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp

theorem normalized_image_disk (I O : E ≃ₗᵢ[ℝ] E) {u : E → E}
    (hu : u '' Metric.closedBall 0 1 = Metric.closedBall 0 1) :
    normalizedMap I O u '' disk = disk := by
  rw [normalizedMap, Set.image_comp, Set.image_comp, input_image_disk, hu,
    output_image_closedBall]

theorem normalized_lipschitz (I O : E ≃ₗᵢ[ℝ] E) {u : E → E} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (Metric.closedBall 0 1)) :
    ∃ K' : ℝ≥0, LipschitzOnWith K' (normalizedMap I O u) disk := by
  exact ⟨_, (outputChart O).toContinuousLinearMap.lipschitz.comp_lipschitzOnWith
    (hu.comp (inputChart I).toContinuousLinearMap.lipschitz.lipschitzOnWith
      (input_mapsTo_disk I))⟩

theorem input_measurePreserving (I : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (inputChart I) volume volume := by
  exact I.measurePreserving.comp
    ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm)

/-- Transfer a derivative within the closed ball at an interior point. -/
theorem normalized_hasFDerivAt (I O : E ≃ₗᵢ[ℝ] E) {u : E → E} {M : E →L[ℝ] E}
    {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1)
    (hu : HasFDerivWithinAt u M (Metric.closedBall 0 1) (inputChart I p)) :
    HasFDerivAt (normalizedMap I O u) (normalizedCLM I O M) p := by
  have hball := (input_mem_ball_iff I p).2 hp
  have hn := mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
    Metric.ball_subset_closedBall
  exact (outputChart O).toContinuousLinearMap.hasFDerivAt.comp p
    ((hu.hasFDerivAt hn).comp p (inputChart I).toContinuousLinearMap.hasFDerivAt)

/-- The a.e. two-derivative condition in Cartesian coordinates on the open disk. -/
theorem ae_normalized_derivatives (I O : E ≃ₗᵢ[ℝ] E) {u : E → E} {A B : E →L[ℝ] E}
    (hu : ∀ᵐ x ∂(volume.restrict (Metric.closedBall 0 1)),
      HasFDerivWithinAt u A (Metric.closedBall 0 1) x ∨
      HasFDerivWithinAt u B (Metric.closedBall 0 1) x) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 →
      HasFDerivAt (normalizedMap I O u) (normalizedCLM I O A) p ∨
      HasFDerivAt (normalizedMap I O u) (normalizedCLM I O B) p := by
  have hu' := (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp hu
  filter_upwards [(input_measurePreserving I).quasiMeasurePreserving.ae hu'] with p hp hinside
  have hmem := Metric.ball_subset_closedBall ((input_mem_ball_iff I p).2 hinside)
  exact (hp hmem).imp (normalized_hasFDerivAt I O hinside)
    (normalized_hasFDerivAt I O hinside)

end OMA.DiskTransfer

namespace OMA.DiskAssembly

open Set Filter MeasureTheory
open scoped NNReal Topology

private theorem vertical_derivative {U : ℝ × ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {p : ℝ × ℝ} (h : HasFDerivAt U L p) :
    HasDerivAt (fun t : ℝ => U (p.1, t)) (L (0, 1)) p.2 := by
  have hv : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact h.comp_hasDerivAt p.2 hv

private theorem horizontal_derivative {U : ℝ × ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {p : ℝ × ℝ} (h : HasFDerivAt U L p) :
    HasDerivAt (fun s : ℝ => (U (s, p.2)).1) (L (1, 0)).1 p.1 := by
  have hv : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1
    (h.comp_hasDerivAt p.1 hv)

/-- A surjective two-well map of the disk is the identity in the normalized coordinates. -/
theorem normalized_identity {U : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    {LA LB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {lam : ℝ}
    (hL : LipschitzOnWith K U DiskAnalytic.disk)
    (hS : U '' DiskAnalytic.disk = DiskAnalytic.disk)
    (hder : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 →
      (HasFDerivAt U LA p ∨ HasFDerivAt U LB p))
    (hlam : 0 < lam) (hLA : LA (0, 1) = (0, lam)) (hLB : LB (0, 1) = (0, lam))
    (hLa : 0 < (LA (1, 0)).1) (hLb : 0 < (LB (1, 0)).1) :
    EqOn U id DiskAnalytic.disk := by
  let g : ℝ → ℝ := fun s => (U (s, 0)).1
  let h : ℝ → ℝ := fun s => (U (s, 0)).2
  have hvert : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 →
      HasDerivAt (fun t : ℝ => U (p.1, t)) ((0 : ℝ), lam) p.2 := by
    filter_upwards [hder] with p hp hi
    rcases hp hi with ha | hb
    · simpa only [hLA] using vertical_derivative ha
    · simpa only [hLB] using vertical_derivative hb
  have hAffine := DiskAnalytic.vertical_affine hL ((0 : ℝ), lam) hvert
  have hshape : EqOn (fun p : ℝ × ℝ => (g p.1, h p.1 + lam * p.2)) U
      DiskAnalytic.disk := by
    rintro ⟨s, t⟩ hp
    symm
    apply Prod.ext
    · simpa [g] using congrArg Prod.fst (hAffine s t hp)
    · simpa [h, smul_eq_mul, mul_comm] using congrArg Prod.snd (hAffine s t hp)
  have hmap : MapsTo (fun s : ℝ => (s, (0 : ℝ))) (Icc (-1) 1) DiskAnalytic.disk := by
    intro s hs
    change s ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  have hGlip : LipschitzOnWith K g (Icc (-1) 1) := by
    simpa [g, Function.comp_def] using LipschitzWith.prod_fst.comp_lipschitzOnWith
      (hL.comp (LipschitzWith.prodMk_right (0 : ℝ)).lipschitzOnWith hmap)
  let c := min (LA (1, 0)).1 (LB (1, 0)).1
  have hc : 0 < c := lt_min hLa hLb
  have hderAxis : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ^ 2 + p.2 ^ 2 < 1 → c ≤ deriv g p.1 := by
    filter_upwards [hder] with p hp hi
    have hmem : ∀ᶠ s : ℝ in 𝓝 p.1, (s, p.2) ∈ DiskAnalytic.openDisk := by
      have hopen : IsOpen ((fun s : ℝ => (s, p.2)) ⁻¹' DiskAnalytic.openDisk) :=
        DiskAnalytic.isOpen_openDisk.preimage (by fun_prop)
      exact hopen.mem_nhds hi
    have heq : (fun s : ℝ => (U (s, p.2)).1) =ᶠ[𝓝 p.1] g := by
      filter_upwards [hmem] with s hs
      exact (congrArg Prod.fst (hshape (DiskAnalytic.openDisk_subset_disk hs))).symm
    rcases hp hi with ha | hb
    · rw [(heq.hasDerivAt_iff.mp (horizontal_derivative ha)).deriv]
      exact min_le_left _ _
    · rw [(heq.hasDerivAt_iff.mp (horizontal_derivative hb)).deriv]
      exact min_le_right _ _
  have hMono : StrictMonoOn g (Icc (-1) 1) :=
    strictMono_disk_axis hc hGlip (disk_ae_axis hderAxis)
  have hImage : (fun p : ℝ × ℝ => (g p.1, h p.1 + lam * p.2)) '' DiskChords.unitDisk =
      DiskChords.unitDisk := hshape.image_eq.trans hS
  obtain ⟨hLamOne, hfixed⟩ := DiskChords.normalized_disk_chords hlam hMono hImage
  intro p hp
  obtain ⟨hg, hh⟩ := hfixed p.1 (DiskChords.fst_mem_interval hp)
  change U p = p
  rw [← hshape hp]
  change (g p.1, h p.1 + lam * p.2) = p
  simp [hg, hh, hLamOne]

end OMA.DiskAssembly

namespace OMA.DiskAssembly
open Set MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev closedD : Set Plane := Metric.closedBall 0 1

theorem agrees_on_ball_determines_derivative {u : Plane → Plane} (L M : Plane →L[ℝ] Plane)
    (hL : EqOn u L closedD)
    (hM : volume {x ∈ closedD | HasFDerivWithinAt u M closedD x} ≠ 0) : M = L := by
  obtain ⟨x, hx, hMx⟩ := nonempty_of_measure_ne_zero hM
  have hInt : (interior closedD).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    exact Metric.closedBall_mem_nhds _ (by norm_num)
  have hUnique : UniqueDiffOn ℝ closedD := uniqueDiffOn_convex (convex_closedBall _ _) hInt
  exact hUnique.eq hx hMx (L.hasFDerivAt.hasFDerivWithinAt.congr' hL hx)

theorem matrix_of_derivative_coverage {A B : Matrix (Fin 2) (Fin 2) ℝ} {u : Plane → Plane}
    (L : Plane →L[ℝ] Plane) (hL : EqOn u L closedD)
    (hA : volume {x ∈ closedD | HasFDerivWithinAt u A.toEuclideanLin.toContinuousLinearMap closedD x} ≠ 0)
    (hB : volume {x ∈ closedD | HasFDerivWithinAt u B.toEuclideanLin.toContinuousLinearMap closedD x} ≠ 0) :
    A = B := by
  have h := (agrees_on_ball_determines_derivative L _ hL hA).trans (agrees_on_ball_determines_derivative L _ hL hB).symm
  apply Matrix.toEuclideanLin.injective
  exact congrArg ContinuousLinearMap.toLinearMap h
end OMA.DiskAssembly

open OMA.DiskTransfer OMA.DiskAssembly

/-- A genuinely switching, orientation-preserving two-well gradient cannot map the disk onto itself. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372403.main) := by
  rintro ⟨A, B, hA, hB, hr, u, ⟨⟨K, hLip⟩, hImage, hDer, _⟩, hAm, hBm⟩
  obtain ⟨I, O, lam, hlam, hA2, hB2, hA1, hB1, ha, hb⟩ :=
    OMA.DiskCoords.exists_normal_form A B hA hB hr
  let LA := normalizedCLM I O A.toEuclideanLin.toContinuousLinearMap
  let LB := normalizedCLM I O B.toEuclideanLin.toContinuousLinearMap
  have hverA : LA (0, 1) = (0, lam) := congrArg pack hA2
  have hverB : LB (0, 1) = (0, lam) := congrArg pack hB2
  have hhorA : 0 < (LA (1, 0)).1 := lt_of_lt_of_eq ha hA1.symm
  have hhorB : 0 < (LB (1, 0)).1 := lt_of_lt_of_eq hb hB1.symm
  obtain ⟨K', hK'⟩ := normalized_lipschitz I O hLip
  have hn := normalized_identity hK' (normalized_image_disk I O hImage)
    (ae_normalized_derivatives I O hDer) hlam hverA hverB hhorA hhorB
  let L := (inputChart O).toContinuousLinearMap.comp (inputChart I).symm.toContinuousLinearMap
  have hL : Set.EqOn u L closedD := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := (input_image_disk I).superset hx
    have hei := hn hp
    change (inputChart O).symm (u (inputChart I p)) = p at hei
    change u (inputChart I p) = inputChart O ((inputChart I).symm (inputChart I p))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrArg (inputChart O) hei
  have hAB := matrix_of_derivative_coverage L hL hAm hBm
  subst B
  simp at hr
