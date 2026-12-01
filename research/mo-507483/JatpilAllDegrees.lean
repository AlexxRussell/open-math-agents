import OMAStatements.S_mo_507483
import Mathlib

/-!
The reciprocal-exponent sum is a real-pole all-pass step response.
The reciprocal-rate residue identity follows from a vanishing forward
difference. At positive times the Hankel eigenvalues have distinct
magnitudes below one and alternating signs. The trace gives the bound.
The formal statement and definitions are due to zarnab222-dev.
-/

namespace OMA.AllPassGram

open Polynomial Filter Set
open scoped Topology BigOperators

/-- The signs alternate, starting with a positive value, in descending
order of absolute magnitude. -/
def Alternates {n : ℕ} (e : Fin n → ℝ) : Prop :=
  ∃ s : Equiv.Perm (Fin n), StrictAnti (fun i => |e (s i)|) ∧
    ∀ i, Even i.val ↔ 0 < e (s i)

private theorem alternates_permute {n : ℕ} (e : Fin n → ℝ) (s : Equiv.Perm (Fin n)) :
    Alternates (e ∘ s) ↔ Alternates e := by
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨p.trans s, hp, hq⟩
  · rintro ⟨p,hp,hq⟩
    refine ⟨p.trans s.symm, ?_, ?_⟩
    · simpa [Function.comp_def] using hp
    · simpa [Function.comp_def] using hq

private theorem continuous_eval_root_near {P : ℝ → ℝ[X]} {c root : ℝ}
    (hc : ∀ x, Continuous (fun t => (P t).eval x))
    (hP : P c ≠ 0) (hr : (P c).rootMultiplicity root = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 c, ∃ r : ℝ, |r - root| < ε ∧ (P t).eval r = 0 := by
  obtain ⟨q, hq, hq_nondiv⟩ := (P c).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP root
  rw [hr, pow_one] at hq
  have hq_ne : q.eval root ≠ 0 := fun e => hq_nondiv (dvd_iff_isRoot.mpr e)
  have hb : Continuous (fun x : ℝ => q.eval x * q.eval root) := q.continuous.mul continuous_const
  have hb0 : 0 < q.eval root * q.eval root := mul_self_pos.mpr hq_ne
  have hbEvt : ∀ᶠ x in 𝓝 root, 0 < q.eval x * q.eval root :=
    hb.continuousAt.eventually (Ioi_mem_nhds hb0)
  rcases Metric.eventually_nhds_iff.mp hbEvt with ⟨δ,hδ,hclose⟩
  let η := min δ ε / 2
  have hη : 0 < η := div_pos (lt_min hδ hε) (by norm_num)
  have hηd : η < δ := by dsimp [η]; linarith [min_le_left δ ε]
  have hηe : η < ε := by dsimp [η]; linarith [min_le_right δ ε]
  let l := root - η
  let u := root + η
  have hl : 0 < q.eval l * q.eval root := hclose (by
    rw [Real.dist_eq, show l-root = -η by dsimp [l]; ring, abs_neg, abs_of_pos hη]; exact hηd)
  have hu : 0 < q.eval u * q.eval root := hclose (by
    rw [Real.dist_eq, show u-root = η by dsimp [u]; ring, abs_of_pos hη]; exact hηd)
  have hsame : 0 < q.eval l * q.eval u := by
    rcases mul_pos_iff.mp hl with h | h <;> rcases mul_pos_iff.mp hu with k | k
    · exact mul_pos h.1 k.1
    · exact (lt_asymm h.2 k.2).elim
    · exact (lt_asymm h.2 k.2).elim
    · exact mul_pos_of_neg_of_neg h.1 k.1
  have heq : (P c).eval l * (P c).eval u = (-(η^2)) * (q.eval l * q.eval u) := by
    simp only [hq, eval_mul, eval_sub, eval_C, eval_X, l, u]
    ring
  have hsign : (P c).eval l * (P c).eval u < 0 := by
    rw [heq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hη)) hsame
  have hcont : Continuous (fun t => (P t).eval l * (P t).eval u) := (hc l).mul (hc u)
  have hevt : ∀ᶠ t in 𝓝 c, (P t).eval l * (P t).eval u < 0 :=
    hcont.continuousAt.eventually (Iio_mem_nhds hsign)
  filter_upwards [hevt] with t ht
  have hlu : l ≤ u := by dsimp [l,u]; linarith
  have hab : ∃ r ∈ Icc l u, (P t).eval r = 0 := by
    rcases mul_neg_iff.mp ht with h | h
    · exact intermediate_value_Icc' hlu (P t).continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hlu (P t).continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨r, hr, hv⟩ := hab
  refine ⟨r, abs_lt.mpr ⟨?_,?_⟩, hv⟩
  · have h := hr.1
    dsimp [l] at h
    linarith
  · have h := hr.2
    dsimp [u] at h
    linarith

private theorem stable_sign_order {n : ℕ} (e : Fin n → ℝ) (he : ∀ i, e i ≠ 0)
    (ha : Function.Injective (fun i => |e i|)) :
    ∃ ε > 0, ∀ z : Fin n → ℝ, (∀ i, |z i - e i| < ε) →
      (∀ i, (0 < e i ↔ 0 < z i)) ∧
      (∀ i j, (|e i| < |e j| ↔ |z i| < |z j|)) := by
  classical
  let pair := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let values := insert (1:ℝ) ((Finset.univ.image (fun i => |e i|)) ∪
    (pair.image (fun p => |(|e p.1| - |e p.2|)|)))
  let δ := values.min' (Finset.insert_nonempty _ _)
  have hδ : 0 < δ := by
    suffices hall : ∀ x ∈ values, 0 < x by exact hall δ (Finset.min'_mem _ _)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (he i)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hp).2 (ha h)))
  have hδE (i : Fin n) : δ ≤ |e i| := Finset.min'_le _ _ <|
    Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hδP (i j : Fin n) (h : i ≠ j) : δ ≤ |(|e i| - |e j|)| := Finset.min'_le _ _ <|
    Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  refine ⟨δ/3, by positivity, ?_⟩
  intro z hz
  have hs (i : Fin n) : 0 < e i ↔ 0 < z i := by
    have hd := abs_lt.mp (hz i)
    have hl := hδE i
    rcases lt_or_gt_of_ne (he i) with hi | hi
    · rw [abs_of_neg hi] at hl
      exact ⟨fun hh => (lt_asymm hh hi).elim, fun hh => by linarith⟩
    · rw [abs_of_pos hi] at hl
      exact ⟨fun _ => by linarith, fun _ => hi⟩
  have hmono (i j : Fin n) (h : |e i| < |e j|) : |z i| < |z j| := by
    have hi := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub (z i) (e i)).trans_lt (hz i))
    have hj := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub (z j) (e j)).trans_lt (hz j))
    have hd := hδP i j (fun h' => (lt_irrefl _ (h' ▸ h)))
    rw [abs_of_neg (sub_neg.mpr h)] at hd
    linarith
  refine ⟨hs, fun i j => ⟨hmono i j, ?_⟩⟩
  intro h
  by_contra! hi
  rcases eq_or_lt_of_le hi with heq | hf
  · have hij := ha heq.symm
    subst j
    exact lt_irrefl _ h
  · exact lt_asymm (hmono j i hf) h

/-- Alternation propagates along any continuous one-parameter family of real
polynomials whose roots are simple, nonzero, and have distinct magnitudes. -/
theorem alternates_of_continuous_simple_roots {n : ℕ} (P : ℝ → ℝ[X]) (e : ℝ → Fin n → ℝ)
    (hcont : ∀ x, Continuous (fun t => (P t).eval x))
    (hnz : ∀ t > 0, P t ≠ 0)
    (hroot : ∀ t > 0, ∀ r, (P t).eval r = 0 ↔ ∃ i, e t i = r)
    (hsimple : ∀ t > 0, ∀ i, (P t).rootMultiplicity (e t i) = 1)
    (he : ∀ t > 0, ∀ i, e t i ≠ 0)
    (hinj : ∀ t > 0, Function.Injective (fun i => |e t i|))
    {s : ℝ} (hs : 0 < s) (hstarts : Alternates (e s)) :
    ∀ t > 0, Alternates (e t) := by
  classical
  have localStable (c : ℝ) (hc : 0 < c) :
      ∀ᶠ t in 𝓝[Ioi (0:ℝ)] c, Alternates (e t) ↔ Alternates (e c) := by
    obtain ⟨ε,hε,hstab⟩ := stable_sign_order (e c) (he c hc) (hinj c hc)
    have hnear (i : Fin n) : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] c,
        ∃ r : ℝ, |r - e c i| < ε ∧ (P t).eval r = 0 :=
      (continuous_eval_root_near hcont (hnz c hc) (hsimple c hc i) hε).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_all.mpr hnear, self_mem_nhdsWithin] with t ht htp
    choose r hrε hrP using ht
    have hri (i : Fin n) : ∃ j, e t j = r i := (hroot t htp (r i)).mp (hrP i)
    choose k hk using hri
    obtain ⟨hsgn,hcmp⟩ := hstab r hrε
    have hk_inj : Function.Injective k := by
      intro i j hij
      apply hinj c hc
      have hre : r i = r j := (hk i).symm.trans (hij ▸ hk j)
      rcases lt_trichotomy |e c i| |e c j| with h | h | h
      · exact (lt_irrefl _ (hre ▸ (hcmp i j).mp h)).elim
      · exact h
      · exact (lt_irrefl _ (hre ▸ (hcmp j i).mp h)).elim
    let p : Equiv.Perm (Fin n) := Equiv.ofBijective k ⟨hk_inj, Finite.injective_iff_surjective.mp hk_inj⟩
    have heq : e t ∘ p = r := funext hk
    rw [← alternates_permute (e t) p, heq]
    constructor <;> rintro ⟨q,hq,hqsgn⟩
    · refine ⟨q, fun i j hij => ?_, fun i => (hqsgn i).trans (hsgn _).symm⟩
      exact (hcmp (q j) (q i)).mpr (hq hij)
    · refine ⟨q, fun i j hij => ?_, fun i => (hqsgn i).trans (hsgn _)⟩
      exact (hcmp (q j) (q i)).mp (hq hij)
  let F : ℝ → ℝ := fun t => if Alternates (e t) then 1 else 0
  have hF : ContinuousOn F (Ioi 0) := by
    intro c hc
    have heq : F =ᶠ[𝓝[Ioi (0:ℝ)] c] (fun _ => F c) := by
      filter_upwards [localStable c hc] with t h
      simp only [F, h]
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
  intro t ht
  by_contra hb
  have hFt : F t = 0 := if_neg hb
  have hFs : F s = 1 := if_pos hstarts
  obtain ⟨c,hc,hFc⟩ := isPreconnected_Ioi.intermediate_value ht hs hF
    (show (1/2:ℝ) ∈ Icc (F t) (F s) by rw [hFt,hFs]; norm_num)
  change (if Alternates (e c) then (1:ℝ) else 0) = 1/2 at hFc
  split at hFc <;> norm_num at hFc

end OMA.AllPassGram

namespace OMA.AllPassGram

open scoped BigOperators

/-- A sequence with alternating signs and strictly decreasing positive
magnitudes has positive sum bounded by its first term. -/
theorem ordered_alternating_sum_bounds {n : ℕ} (u : Fin (n+1) → ℝ)
    (ha : StrictAnti (fun i => |u i|)) (hne : ∀ i, u i ≠ 0)
    (hs : ∀ i, Even i.val ↔ 0 < u i) :
    0 < (∑ i, u i) ∧ (∑ i, u i) ≤ u 0 := by
  induction n with
  | zero =>
    simpa using (hs 0).mp (by simp)
  | succ n ih =>
    let v : Fin (n+1) → ℝ := fun i => -u i.succ
    have hvanti : StrictAnti (fun i => |v i|) := by
      intro i j hij
      simpa [v] using ha (Fin.succ_lt_succ_iff.mpr hij)
    have hvne (i : Fin (n+1)) : v i ≠ 0 := neg_ne_zero.mpr (hne i.succ)
    have hvsign (i : Fin (n+1)) : Even i.val ↔ 0 < v i := by
      change Even i.val ↔ 0 < -u i.succ
      rw [neg_pos, lt_iff_not_ge, le_iff_lt_or_eq, or_iff_left (hne i.succ).symm, ← hs i.succ]
      simp [Fin.val_succ, Nat.even_add_one, Nat.not_odd_iff_even]
    have hv := ih v hvanti hvne hvsign
    have hu0 : 0 < u 0 := (hs 0).mp (by simp)
    have hv0 : 0 < v 0 := (hvsign 0).mp (by simp)
    have hu01 : (0:Fin (n+1+1)) < ((0 : Fin (n+1)).succ) := by
      change (0 : ℕ) < 0+1
      omega
    have h01 : |u ((0 : Fin (n+1)).succ)| < |u 0| := ha hu01
    have h0v : v 0 < u 0 := by
      change 0 < -u ((0 : Fin (n+1)).succ) at hv0
      rw [abs_of_neg (neg_pos.mp hv0), abs_of_pos hu0] at h01
      exact h01
    have hsum : (∑ i, u i) = u 0 - ∑ i, v i := by
      rw [Fin.sum_univ_succ]
      simp [v, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hsum]
    constructor <;> linarith [hv.1,hv.2]

theorem alternating_sum_lt_one {n : ℕ} (e : Fin (n+1) → ℝ)
    (h : Alternates e) (ha : ∀ i, 0 < |e i| ∧ |e i| < 1) :
    0 < (∑ i, e i) ∧ (∑ i, e i) < 1 := by
  obtain ⟨p,hs,hp⟩ := h
  have hb := ordered_alternating_sum_bounds (e ∘ p) hs (fun i => abs_pos.mp (ha (p i)).1) hp
  change 0 < (∑ i, e (p i)) ∧ (∑ i, e (p i)) ≤ e (p 0) at hb
  rw [Equiv.sum_comp p e] at hb
  exact ⟨hb.1, (hb.2.trans (le_abs_self _)).trans_lt (ha (p 0)).2⟩

end OMA.AllPassGram

namespace OMA.AllPassGram

open Matrix Filter
open scoped BigOperators Topology

private theorem det_add_single_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : IsUnit G.det) (k : ι) (z : ℝ) :
    (G + diagonal (Pi.single k z)).det = G.det * (1 + z * G⁻¹ k k) := by
  let U := replicateCol Unit (Pi.single k z)
  let V := replicateRow Unit (Pi.single k (1:ℝ))
  have hUV : U * V = diagonal (Pi.single k z) := by
    ext i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i j; simp [U,V,Matrix.mul_apply]
    · subst i; simp [U,V,Matrix.mul_apply, hj, Ne.symm hj]
    · subst j; simp [U,V,Matrix.mul_apply, hi]
    · simp [U,V,Matrix.mul_apply, diagonal_apply, hi,hj]
  rw [← hUV, Matrix.det_add_mul U V hG]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, U,V,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.single_apply,
    ite_mul, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_mul, one_mul, mul_zero]
  ring

variable {n : ℕ}

private noncomputable def rawMatrix (G : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (t x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun _ => x) - diagonal (fun i => b i * Real.exp (-a i * t)) * G

private noncomputable def scaleCoeff (b : Fin n → ℝ) (k i : Fin n) : ℝ :=
  if i ≤ k then -(b i)⁻¹ else 1

private noncomputable def rowScaled (G : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) (k : Fin n) (t z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => scaleCoeff b k i * Real.exp (min (a i) (a k) * t)) *
    rawMatrix G a b t (z * Real.exp (-a k * t))

private noncomputable def limitMatrix (G : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (k : Fin n) (z : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if i ≤ k then G i j - (if i = k ∧ j = k then z / b k else 0)
    else if i = j then z else 0

private theorem rowScaled_entry (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (k i j : Fin n) (t z : ℝ) :
    rowScaled G a b k t z i j = scaleCoeff b k i *
      ((if i=j then z else 0) * Real.exp ((min (a i) (a k) - a k) * t) -
        (b i * G i j) * Real.exp ((min (a i) (a k) - a i) * t)) := by
  simp only [rowScaled, rawMatrix, diagonal_mul, Matrix.sub_apply, diagonal_apply]
  have hk : (min (a i) (a k) - a k)*t = min (a i) (a k)*t + (-a k*t) := by ring
  have hi : (min (a i) (a k) - a i)*t = min (a i) (a k)*t + (-a i*t) := by ring
  rw [hk, hi, Real.exp_add, Real.exp_add]
  split <;> ring

private theorem tendsto_exp_scaled_nonpos (q : ℝ) (hq : q ≤ 0) :
    Tendsto (fun t : ℝ => Real.exp (q*t)) atTop (𝓝 (if q=0 then 1 else 0)) := by
  rcases eq_or_lt_of_le hq with rfl | h
  · simp
  · rw [if_neg h.ne]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)

private theorem tendsto_rowScaled (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ)
    (ha : StrictMono a) (hb : ∀ i, b i ≠ 0) (k : Fin n) (z : ℝ) :
    Tendsto (fun t : ℝ => rowScaled G a b k t z) atTop (𝓝 (limitMatrix G b k z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp_rw [rowScaled_entry]
  have h1 := tendsto_exp_scaled_nonpos (min (a i) (a k) - a k)
    (sub_nonpos.mpr (min_le_right _ _))
  have h2 := tendsto_exp_scaled_nonpos (min (a i) (a k) - a i)
    (sub_nonpos.mpr (min_le_left _ _))
  have h := ((h1.const_mul (if i = j then z else 0)).sub (h2.const_mul (b i * G i j))).const_mul
    (scaleCoeff b k i)
  convert h using 2
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hne : i ≠ k := hik.ne
    simp [limitMatrix, scaleCoeff, hik.le, hne, min_eq_left (ha.monotone hik.le),
      sub_ne_zero.mpr (ha hik).ne, hb i]
  · by_cases he : i = j
    · subst j
      simp [limitMatrix, scaleCoeff, div_eq_mul_inv]
      field_simp [hb i]
      ring
    · have hne : j ≠ i := Ne.symm he
      simp [limitMatrix, scaleCoeff, he, hne, hb i]
  · have hle : ¬i ≤ k := not_le_of_gt hki
    simp [limitMatrix, scaleCoeff, hle, min_eq_right (ha.monotone hki.le),
      sub_ne_zero.mpr (ha hki).ne]

private theorem limitMatrix_det (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (b : Fin n → ℝ) (k : Fin n) (z : ℝ) :
    let G₀ := toSquareBlockProp G (· ≤ k)
    let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
    (limitMatrix G b k z).det = G₀.det * (1 - (z / b k) * G₀⁻¹ k₀ k₀) *
      z ^ Fintype.card {i : Fin n // ¬i ≤ k} := by
  classical
  let G₀ := toSquareBlockProp G (· ≤ k)
  let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
  have hG₀ : G₀.PosDef := hG.submatrix Subtype.val_injective
  rw [(limitMatrix G b k z).twoBlockTriangular_det (· ≤ k)]
  · have hleft : toSquareBlockProp (limitMatrix G b k z) (· ≤ k) =
        G₀ + diagonal (Pi.single k₀ (-(z / b k))) := by
      ext i j
      by_cases hi : i = k₀ <;> by_cases hj : j = k₀
      · subst i j
        simp [toSquareBlockProp_def, limitMatrix, G₀, k₀]
        ring
      · subst i
        have hval : j.val ≠ k := fun h => hj (Subtype.ext h)
        simp [toSquareBlockProp_def, limitMatrix, G₀, k₀, hval, Ne.symm hj]
      · subst j
        have hval : i.val ≠ k := fun h => hi (Subtype.ext h)
        simp [toSquareBlockProp_def, limitMatrix, G₀, k₀, hval, hi, i.property]
      · have hval : i.val ≠ k := fun h => hi (Subtype.ext h)
        by_cases he : i = j
        · subst j
          simp [toSquareBlockProp_def, limitMatrix, G₀, hval, hi, i.property]
        · simp [toSquareBlockProp_def, limitMatrix, G₀, hval, he, i.property]
    have hright : toSquareBlockProp (limitMatrix G b k z) (fun i => ¬i ≤ k) =
        diagonal (fun _ => z) := by
      ext i j
      simp [toSquareBlockProp_def, limitMatrix, i.property, diagonal_apply, Subtype.ext_iff]
    rw [hleft, hright, det_add_single_diagonal G₀ ((Matrix.isUnit_iff_isUnit_det _).mp hG₀.isUnit),
      det_diagonal, Finset.prod_const, Finset.card_univ]
    ring
  · intro i hi j hj
    simp [limitMatrix, hi, show i ≠ j from fun h => hi (h.symm ▸ hj)]


private theorem continuous_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι ℝ => A.det) := by
  simp only [det_apply']
  apply continuous_finsetSum
  intro s _
  refine continuous_const.mul ?_
  apply continuous_finsetProd
  intro i _
  exact (continuous_apply i).comp (continuous_apply (s i))

private noncomputable def rootScale (G : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (k : Fin n) : ℝ :=
  let G₀ := toSquareBlockProp G (· ≤ k)
  let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
  b k / G₀⁻¹ k₀ k₀

private theorem rootScale_positive_iff (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (b : Fin n → ℝ) (k : Fin n) : 0 < rootScale G b k ↔ 0 < b k := by
  let G₀ := toSquareBlockProp G (· ≤ k)
  let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
  have hG₀ : G₀.PosDef := hG.submatrix Subtype.val_injective
  exact div_pos_iff_of_pos_right (hG₀.inv.diag_pos (i:=k₀))

private theorem rootScale_ne_zero (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (b : Fin n → ℝ) (k : Fin n) (hb : b k ≠ 0) : rootScale G b k ≠ 0 := by
  let G₀ := toSquareBlockProp G (· ≤ k)
  let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
  have hG₀ : G₀.PosDef := hG.submatrix Subtype.val_injective
  exact div_ne_zero hb (hG₀.inv.diag_pos (i:=k₀)).ne'

private theorem eventually_scaled_root (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (a b : Fin n → ℝ) (ha : StrictMono a) (hb : ∀ i, b i ≠ 0) (k : Fin n) :
    ∀ᶠ t : ℝ in atTop, ∃ x : ℝ, (rawMatrix G a b t x).det = 0 ∧
      (0 < x ↔ 0 < b k) ∧
      (|rootScale G b k|/2) * Real.exp (-a k*t) ≤ |x| ∧
      |x| ≤ (3*|rootScale G b k|/2) * Real.exp (-a k*t) := by
  classical
  let ζ := rootScale G b k
  have hζ : ζ ≠ 0 := rootScale_ne_zero G hG b k (hb k)
  let G₀ := toSquareBlockProp G (· ≤ k)
  let k₀ : {i : Fin n // i ≤ k} := ⟨k, le_rfl⟩
  have hG₀ : G₀.PosDef := hG.submatrix Subtype.val_injective
  have hβ : 0 < G₀⁻¹ k₀ k₀ := hG₀.inv.diag_pos
  let y := ζ/2
  let z := 3*ζ/2
  let m := Fintype.card {i : Fin n // ¬i ≤ k}
  have hy : (limitMatrix G b k y).det = (1/2:ℝ) * G₀.det * y^m := by
    rw [limitMatrix_det G hG b k y]
    change G₀.det * (1 - (y / b k)*G₀⁻¹ k₀ k₀) * y^m = _
    have he : (y / b k)*G₀⁻¹ k₀ k₀ = (1/2:ℝ) := by
      change (((b k / G₀⁻¹ k₀ k₀) / 2) / b k)*G₀⁻¹ k₀ k₀ = _
      field_simp [hβ.ne', hb k]
    rw [he]
    ring
  have hz : (limitMatrix G b k z).det = (-1/2:ℝ) * G₀.det * z^m := by
    rw [limitMatrix_det G hG b k z]
    change G₀.det * (1 - (z / b k)*G₀⁻¹ k₀ k₀) * z^m = _
    have he : (z / b k)*G₀⁻¹ k₀ k₀ = (3/2:ℝ) := by
      change ((3 * (b k / G₀⁻¹ k₀ k₀) / 2) / b k)*G₀⁻¹ k₀ k₀ = _
      field_simp [hβ.ne', hb k]
    rw [he]
    ring
  have hprod : (limitMatrix G b k y).det * (limitMatrix G b k z).det < 0 := by
    rw [hy,hz]
    have hd : 0 < G₀.det := hG₀.det_pos
    have hzmul : 0 < y*z := by
      have he : y*z = (3/4:ℝ)*ζ^2 := by dsimp [y,z]; ring
      rw [he]; positivity
    have hv : (1/2:ℝ) * G₀.det * y^m * ((-1/2:ℝ) * G₀.det * z^m) =
        -((1/4:ℝ) * G₀.det^2 * (y*z)^m) := by rw [mul_pow]; ring
    rw [hv]
    exact neg_lt_zero.mpr (by positivity)
  have hdlim (w : ℝ) : Tendsto (fun t : ℝ => (rowScaled G a b k t w).det) atTop
      (𝓝 (limitMatrix G b k w).det) :=
    (continuous_matrix_det.continuousAt).tendsto.comp (tendsto_rowScaled G a b ha hb k w)
  have hevt : ∀ᶠ t : ℝ in atTop, (rowScaled G a b k t y).det * (rowScaled G a b k t z).det < 0 :=
    ((hdlim y).mul (hdlim z)).eventually (Iio_mem_nhds hprod)
  filter_upwards [hevt] with t ht
  have hc : Continuous (fun w : ℝ => (rowScaled G a b k t w).det) := by
    refine continuous_matrix_det.comp ?_
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp_rw [rowScaled_entry]
    by_cases hij : i = j <;> simp only [hij, if_true, if_false] <;> fun_prop
  have hzexists : ∃ w : ℝ, min y z ≤ w ∧ w ≤ max y z ∧ (rowScaled G a b k t w).det = 0 := by
    rcases le_total y z with hyz | hzy
    · rw [min_eq_left hyz,max_eq_right hyz]
      rcases mul_neg_iff.mp ht with h | h
      · obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hyz hc.continuousOn ⟨h.2.le,h.1.le⟩
        exact ⟨w,hw.1,hw.2,he⟩
      · obtain ⟨w,hw,he⟩ := intermediate_value_Icc hyz hc.continuousOn ⟨h.1.le,h.2.le⟩
        exact ⟨w,hw.1,hw.2,he⟩
    · rw [min_eq_right hzy,max_eq_left hzy]
      rcases mul_neg_iff.mp ht with h | h
      · obtain ⟨w,hw,he⟩ := intermediate_value_Icc hzy hc.continuousOn ⟨h.2.le,h.1.le⟩
        exact ⟨w,hw.1,hw.2,he⟩
      · obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hzy hc.continuousOn ⟨h.1.le,h.2.le⟩
        exact ⟨w,hw.1,hw.2,he⟩
  obtain ⟨w,hwl,hwu,hw⟩ := hzexists
  let e := Real.exp (-a k*t)
  have he : 0 < e := Real.exp_pos _
  have hsign : 0 < w ↔ 0 < b k := by
    rw [← rootScale_positive_iff G hG b k]
    change 0 < w ↔ 0 < ζ
    rcases lt_or_gt_of_ne hζ with hneg | hpos
    · have hz_y : z ≤ y := by dsimp [y,z]; linarith
      rw [max_eq_left hz_y] at hwu
      exact ⟨fun h => by dsimp [y] at hwu; linarith, fun h => (lt_asymm h hneg).elim⟩
    · have hy_z : y ≤ z := by dsimp [y,z]; linarith
      rw [min_eq_left hy_z] at hwl
      exact ⟨fun _ => hpos, fun _ => by dsimp [y] at hwl; linarith⟩
  have habs : |ζ|/2 ≤ |w| ∧ |w| ≤ 3*|ζ|/2 := by
    rcases lt_or_gt_of_ne hζ with hneg | hpos
    · have hz_y : z ≤ y := by dsimp [y,z]; linarith
      rw [min_eq_right hz_y] at hwl
      rw [max_eq_left hz_y] at hwu
      dsimp [y,z] at hwl hwu
      have hwn : w < 0 := by linarith
      rw [abs_of_neg hneg, abs_of_neg hwn]
      constructor <;> linarith
    · have hy_z : y ≤ z := by dsimp [y,z]; linarith
      rw [min_eq_left hy_z] at hwl
      rw [max_eq_right hy_z] at hwu
      dsimp [y,z] at hwl hwu
      have hwp : 0 < w := by linarith
      rw [abs_of_pos hpos, abs_of_pos hwp]
      exact ⟨hwl,hwu⟩
  refine ⟨w*e, ?_, ?_, ?_, ?_⟩
  · unfold rowScaled at hw
    rw [det_mul] at hw
    have hscale : (diagonal (fun i => scaleCoeff b k i * Real.exp (min (a i) (a k) * t))).det ≠ 0 := by
      rw [det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      refine mul_ne_zero ?_ (Real.exp_pos _).ne'
      by_cases h : i≤k <;> simp [scaleCoeff,h,hb i]
    exact (mul_eq_zero.mp hw).resolve_left hscale
  · exact (mul_pos_iff_of_pos_right he).trans hsign
  · rw [abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right habs.1 he.le
  · rw [abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_right habs.2 he.le

/-- Ordered exponential rates give one eigenvalue on each separate scale at
large time. The sign on that scale is the sign of its residue. -/
theorem alternates_at_large_time (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (a b : Fin n → ℝ) (ha : StrictMono a) (hb : ∀ i, b i ≠ 0)
    (hb_sign : ∀ i, Even i.val ↔ 0 < b i)
    (e : ℝ → Fin n → ℝ)
    (hroot : ∀ t > 0, ∀ x,
      (diagonal (fun _ => x) - diagonal (fun i => b i * Real.exp (-a i*t)) * G).det = 0 ↔
        ∃ i, e t i = x) :
    ∃ t > 0, Alternates (e t) := by
  classical
  let ζ := rootScale G b
  let low : Fin n → ℝ := fun i => |ζ i|/2
  let high : Fin n → ℝ := fun i => 3*|ζ i|/2
  have hlo (i : Fin n) : 0 < low i := div_pos (abs_pos.mpr (rootScale_ne_zero G hG b i (hb i))) (by norm_num)
  have hsep (i j : Fin n) (h : i < j) :
      ∀ᶠ t : ℝ in atTop, high j * Real.exp (-a j*t) < low i * Real.exp (-a i*t) := by
    have hsub : a i - a j < 0 := sub_neg.mpr (ha h)
    have ht : Tendsto (fun t : ℝ => Real.exp ((a i-a j)*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hsub)
    have hh : Tendsto (fun t : ℝ => high j * Real.exp ((a i-a j)*t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (high j)
    filter_upwards [hh.eventually (Iio_mem_nhds (hlo i))] with t ht'
    have hmul := mul_lt_mul_of_pos_right ht' (Real.exp_pos (-a i*t))
    have he : Real.exp ((a i-a j)*t) * Real.exp (-a i*t) = Real.exp (-a j*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [mul_assoc,he] at hmul
  have hseps : ∀ᶠ t : ℝ in atTop, ∀ i j, i<j →
      high j * Real.exp (-a j*t) < low i * Real.exp (-a i*t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases h : i<j
      · exact (hsep i j h).mono fun _ ht _ => ht
      · exact Eventually.of_forall fun _ h' => (h h').elim
  have hroots := eventually_all.mpr fun i => eventually_scaled_root G hG a b ha hb i
  obtain ⟨t, ht, hsep, htroot⟩ := ((eventually_gt_atTop (0:ℝ)).and (hseps.and hroots)).exists
  choose x hx hsig hlow hhigh using htroot
  have hlabel (i : Fin n) : ∃ j, e t j = x i := (hroot t ht (x i)).mp (hx i)
  choose p hp using hlabel
  have hmono : StrictAnti (fun i => |x i|) := fun i j hij =>
    (hhigh j).trans_lt ((hsep i j hij).trans_le (hlow i))
  have hpi : Function.Injective p := by
    intro i j he
    apply hmono.injective
    exact congrArg abs ((hp i).symm.trans (he ▸ hp j))
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective p ⟨hpi, Finite.injective_iff_surjective.mp hpi⟩
  have hperm (i : Fin n) : e t (perm i) = x i := hp i
  exact ⟨t,ht,perm, by simpa only [hperm] using hmono,
    fun i => (hb_sign i).trans (hperm i ▸ (hsig i).symm)⟩

end OMA.AllPassGram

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

namespace OMA.AllPassGram

open Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def expSum (a v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, v i * Real.exp (-a i * x)

noncomputable def tailGram (a : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => Real.exp (-a i * t)) * gram a *
    diagonal (fun i => Real.exp (-a i * t))

private theorem integrable_exp_pair (a b c t : ℝ) (hab : 0 < a + b) :
    IntegrableOn (fun x : ℝ => c * Real.exp (-a * x) * Real.exp (-b * x)) (Ioi t) := by
  have harg (x : ℝ) : -a * x + -b * x = -(a + b) * x := by ring
  simp_rw [mul_assoc, ← Real.exp_add, harg]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hab) _).const_mul c

omit [DecidableEq ι] in
private theorem expSum_sq_integrable (a v : ι → ℝ) (apos : ∀ i, 0 < a i) (t : ℝ) :
    IntegrableOn (fun x : ℝ => expSum a v x ^ 2) (Ioi t) := by
  have h (x : ℝ) : expSum a v x ^ 2 = ∑ i, ∑ j,
      (v i * v j) * Real.exp (-a i * x) * Real.exp (-a j * x) := by
    simp only [expSum, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_exp_pair _ _ _ _ (add_pos (apos i) (apos j))

theorem tailGram_mulVec_eq (a v : ι → ℝ) (apos : ∀ i, 0 < a i) (t : ℝ) (i : ι) :
    (tailGram a t *ᵥ v) i = ∫ x in Ioi t, Real.exp (-a i * x) * expSum a v x := by
  simp only [expSum, Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [tailGram, tail_gram_entries a apos t i j, ← integral_mul_const]
    congr 1
    funext x
    ring
  · intro j _
    simpa only [IntegrableOn, mul_assoc, mul_comm, mul_left_comm] using
      integrable_exp_pair (a i) (a j) (v j) t (add_pos (apos i) (apos j))

omit [DecidableEq ι] in
theorem exp_mul_expSum_integrable (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (t : ℝ) (i : ι) :
    IntegrableOn (fun x => Real.exp (-a i * x) * expSum a v x) (Ioi t) := by
  simp only [expSum, Finset.mul_sum]
  apply integrable_finsetSum
  intro j _
  simpa only [IntegrableOn, mul_assoc, mul_comm, mul_left_comm] using
    integrable_exp_pair (a i) (a j) (v j) t (add_pos (apos i) (apos j))

theorem tailGram_quadratic (a v : ι → ℝ) (apos : ∀ i, 0 < a i) (t : ℝ) :
    v ⬝ᵥ (tailGram a t *ᵥ v) = ∫ x in Ioi t, expSum a v x ^ 2 := by
  simp only [dotProduct, tailGram_mulVec_eq a v apos t, ← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    funext x
    simp only [← Finset.sum_mul, ← mul_assoc, expSum, pow_two]
  · intro i _
    simp only [expSum, Finset.mul_sum]
    apply integrable_finsetSum
    intro j _
    simpa only [IntegrableOn, mul_assoc, mul_comm, mul_left_comm] using
      integrable_exp_pair (a i) (a j) (v i * v j) t (add_pos (apos i) (apos j))

private theorem expSum_nonzero_on_open (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) (U : Set ℝ) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, expSum a v x ≠ 0 := by
  by_contra! hz
  obtain ⟨z, hzU⟩ := hn
  have analyt : AnalyticOnNhd ℝ (expSum a v) univ := by
    unfold expSum
    apply Finset.analyticOnNhd_fun_sum
    intro i _ x _
    fun_prop
  have localZero : expSum a v =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU.mem_nhds hzU] with x hx using hz x hx
  have globalZero : ∀ x, expSum a v x = 0 := fun x =>
    analyt.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
      localZero (mem_univ x)
  have hker : gram a *ᵥ v = 0 := by
    funext i
    have h := tailGram_mulVec_eq a v apos 0 i
    simpa [tailGram, globalZero] using h
  let b := residue a
  have hG := cauchy_diagonal_residues a apos ha
  have hker' : diagonal (fun i => (b i)⁻¹) *ᵥ v = 0 := by
    rw [← hG, ← mulVec_mulVec, hker, mulVec_zero]
  apply hv
  funext i
  have h := congrFun hker' i
  simpa [mulVec_diagonal, b, residue_ne_zero a apos ha i] using h

private theorem expSum_sq_setIntegral_pos (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) (U : Set ℝ) (hU : IsOpen U)
    (hn : U.Nonempty) (hint : IntegrableOn (fun x : ℝ => expSum a v x ^ 2) U) :
    0 < ∫ x in U, expSum a v x ^ 2 := by
  obtain ⟨x, hx, hne⟩ := expSum_nonzero_on_open a v apos ha hv U hU hn
  refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x => sq_nonneg (expSum a v x)) hint).mpr ?_
  have hc : Continuous (fun x : ℝ => expSum a v x ^ 2) := by unfold expSum; fun_prop
  exact (hc.isOpen_support.inter hU).measure_pos volume ⟨x, pow_ne_zero 2 hne, hx⟩

/-- Strict Rayleigh inequalities for the time-tail Gram form. -/
theorem tailGram_strict_bounds (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < v ⬝ᵥ (tailGram a t *ᵥ v) ∧
      v ⬝ᵥ (tailGram a t *ᵥ v) < v ⬝ᵥ (gram a *ᵥ v) := by
  rw [tailGram_quadratic a v apos t]
  refine ⟨expSum_sq_setIntegral_pos a v apos ha hv (Ioi t) isOpen_Ioi nonempty_Ioi
      (expSum_sq_integrable a v apos t), ?_⟩
  have head_pos := expSum_sq_setIntegral_pos a v apos ha hv (Ioo 0 t) isOpen_Ioo
    (nonempty_Ioo.mpr ht) ((expSum_sq_integrable a v apos 0).mono_set Ioo_subset_Ioi_self)
  have head_pos' : 0 < ∫ x in Ioc 0 t, expSum a v x ^ 2 := by
    rwa [integral_Ioc_eq_integral_Ioo]
  have disj : Disjoint (Ioc 0 t) (Ioi t) := Set.disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge hx.2) hy
  have cover : Ioc (0:ℝ) t ∪ Ioi t = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact ht.trans h
    · intro h
      exact (le_or_gt x t).elim (fun hxt => Or.inl ⟨h, hxt⟩) Or.inr
  have split := setIntegral_union disj measurableSet_Ioi
    ((expSum_sq_integrable a v apos 0).mono_set Ioc_subset_Ioi_self)
    (expSum_sq_integrable a v apos t)
  rw [cover] at split
  have hG := tailGram_quadratic a v apos 0
  simp [tailGram] at hG
  rw [hG, split]
  exact lt_add_of_pos_left _ head_pos'


/-- A real eigenvalue of the concentration operator is strictly between zero and one. -/
theorem concentration_eigenvalue_bounds (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) {t μ : ℝ} (ht : 0 < t)
    (he : concentration a (residue a) t *ᵥ v = μ • v) : 0 < μ ∧ μ < 1 := by
  have hb := tailGram_strict_bounds a v apos ha hv ht
  have hg := congrArg (fun w => gram a *ᵥ w) he
  change gram a *ᵥ (concentration a (residue a) t *ᵥ v) = gram a *ᵥ (μ • v) at hg
  rw [mulVec_mulVec, gram_mul_concentration a (residue a) t (residue_ne_zero a apos ha)
    (cauchy_diagonal_residues a apos ha), mulVec_smul] at hg
  change tailGram a t *ᵥ v = μ • (gram a *ᵥ v) at hg
  have hq := congrArg (fun w => v ⬝ᵥ w) hg
  change v ⬝ᵥ (tailGram a t *ᵥ v) = v ⬝ᵥ (μ • (gram a *ᵥ v)) at hq
  rw [dotProduct_smul, smul_eq_mul] at hq
  rcases hb with ⟨hlow, hhigh⟩
  have hn := hlow.trans hhigh
  rw [hq] at hlow hhigh
  exact ⟨(mul_pos_iff_of_pos_right hn).mp hlow, (mul_lt_iff_lt_one_left hn).mp hhigh⟩

/-- The zero-time involution takes a Hankel eigenvector to a concentration
eigenvector with the squared eigenvalue. -/
theorem hankel_eigenvector_to_concentration (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) {t lam : ℝ}
    (he : hankel a (residue a) t *ᵥ v = lam • v) :
    let w := hankel a (residue a) 0 *ᵥ v
    w ≠ 0 ∧ concentration a (residue a) t *ᵥ w = lam^2 • w := by
  let H := hankel a (residue a) t
  let J := hankel a (residue a) 0
  let Q := concentration a (residue a) t
  have hJ : J * J = 1 := by
    simpa [J, pow_two] using residue_hankel_zero_involution a apos ha
  have hH : H ^ 2 = J * Q * J := residue_hankel_square_conjugacy a apos ha t
  let w := J *ᵥ v
  have hw : w ≠ 0 := by
    intro h
    apply hv
    calc
      v = (J * J) *ᵥ v := by rw [hJ, one_mulVec]
      _ = J *ᵥ w := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, mulVec_zero]
  have he2 : H ^ 2 *ᵥ v = lam ^ 2 • v := by
    change H *ᵥ v = lam • v at he
    rw [pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, pow_two]
  have hQ : Q = J * H ^ 2 * J := by
    rw [hH]
    calc
      Q = (J * J) * Q * (J * J) := by rw [hJ, one_mul, mul_one]
      _ = J * (J * Q * J) * J := by noncomm_ring
  have hQv : Q *ᵥ w = lam ^ 2 • w := by
    have hwv : J *ᵥ w = v := by
      change J *ᵥ (J *ᵥ v) = v
      rw [mulVec_mulVec, hJ, one_mulVec]
    rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec, hwv, he2, mulVec_smul]
  exact ⟨hw,hQv⟩

/-- Nonzero time shifts have every real Hankel eigenvalue strictly inside the unit disk. -/
theorem hankel_eigenvalue_bounds (a v : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hv : v ≠ 0) {t lam : ℝ} (ht : 0 < t)
    (he : hankel a (residue a) t *ᵥ v = lam • v) : 0 < |lam| ∧ |lam| < 1 := by
  obtain ⟨hw, hQv⟩ := hankel_eigenvector_to_concentration a v apos ha hv he
  rcases concentration_eigenvalue_bounds a _ apos ha hw ht hQv with ⟨hlow, hhigh⟩
  constructor
  · exact abs_pos.mpr (pow_ne_zero_iff two_ne_zero |>.mp hlow.ne')
  · rw [abs_lt]
    constructor <;> nlinarith

end OMA.AllPassGram

namespace OMA.Jatpil

open Polynomial

/-- A polynomial with `k` nonzero coefficients has at most `k - 1` positive roots,
counting multiplicity. -/
theorem sparse_positive_roots (p : ℝ[X]) :
    p.roots.countP (0 < ·) ≤ p.support.card - 1 := by
  refine (roots_countP_pos_le_signVariations p).trans ?_
  have bound (n : ℕ) (q : ℝ[X]) (hq : q.support.card ≤ n) :
      q.signVariations ≤ q.support.card - 1 := by
    induction n generalizing q with
    | zero =>
      have hq0 : q = 0 := card_support_eq_zero.mp (by omega)
      simp [hq0]
    | succ n ih =>
      by_cases hq0 : q = 0
      · simp [hq0]
      have hh := card_support_eraseLead_add_one hq0
      by_cases he : q.eraseLead = 0
      · have hsign : SignType.sign q.leadingCoeff ≠ 0 := by
          simp [leadingCoeff_ne_zero.mpr hq0]
        rw [signVariations_eq_eraseLead_add_ite hq0, he]
        simp [hsign]
      · have hpos : 0 < q.eraseLead.support.card := Nat.pos_of_ne_zero (mt card_support_eq_zero.mp he)
        have h := (signVariations_le_eraseLead_succ (P := q)).trans
          (Nat.add_le_add_right (ih q.eraseLead (by omega)) 1)
        omega
  exact bound p.support.card p le_rfl

/-- If a sparse polynomial derivative has room for only one positive root in each
Rolle gap, every gap has exactly one and these are all simple. -/
theorem sparse_rolle_interlacing (p : ℝ[X]) {n : ℕ} (r : Fin (n + 1) → ℝ)
    (hr : StrictMono r) (r_pos : ∀ i, 0 < r i) (r_root : ∀ i, p.eval (r i) = 0)
    (hp : p.derivative ≠ 0) (hs : p.derivative.support.card ≤ n + 1) :
    ∃ c : Fin n → ℝ, StrictMono c ∧
      (∀ i, r i.castSucc < c i ∧ c i < r i.succ ∧ p.derivative.eval (c i) = 0) ∧
      (∀ x : ℝ, 0 < x → p.derivative.eval x = 0 → ∃! i, c i = x) ∧
      (p.derivative.roots.filter (0 < ·)).Nodup := by
  classical
  have between (i : Fin n) :
      ∃ x, r i.castSucc < x ∧ x < r i.succ ∧ p.derivative.eval x = 0 := by
    obtain ⟨x, hx, hz⟩ := exists_deriv_eq_zero (hr (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
      p.continuousOn ((r_root i.castSucc).trans (r_root i.succ).symm)
    exact ⟨x, hx.1, hx.2, by simpa only [p.deriv] using hz⟩
  choose c hc using between
  have hmono : StrictMono c := by
    intro i j hij
    exact (hc i).2.1.trans_le ((hr.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
      (hc j).1.le)
  let roots := p.derivative.roots.filter (0 < ·)
  have roots_card : roots.card ≤ n := by
    have hv : roots.card ≤ p.derivative.support.card - 1 := by
      rw [← Multiset.countP_eq_card_filter]
      exact sparse_positive_roots _
    omega
  let selected := (Finset.univ : Finset (Fin n)).image c
  have hselected : selected.card = n := by
    simp [selected, Finset.card_image_of_injective _ hmono.injective]
  have hsub : selected ⊆ roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hp).mpr (hc i).2.2, (r_pos i.castSucc).trans (hc i).1⟩)
  have hs' := Finset.card_le_card hsub
  have hupper := Multiset.toFinset_card_le roots
  have heq : selected = roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨c, hmono, hc, ?_, ?_⟩
  · intro x hx hroot
    have hm : x ∈ roots.toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(mem_roots hp).mpr hroot, hx⟩)
    rw [← heq] at hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi, fun j hj => hmono.injective (hj.trans hi.symm)⟩
  · change roots.Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)

end OMA.Jatpil

namespace OMA.Jatpil

open Polynomial Matrix
open scoped BigOperators

/-- A finite sum of monomials is supported on the image of its exponents. -/
theorem support_monomial_sum_subset {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (v : ι → ℝ) :
    (∑ i ∈ s, monomial (d i) (v i)).support ⊆ s.image d := by
  intro e he
  by_contra! hnot
  apply (Polynomial.mem_support_iff.mp he)
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  exact coeff_monomial_of_ne _ (fun h => hnot (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))

/-- Given `m` positive interpolation points and `m+1` allowable exponents, there
is a nonzero sparse polynomial with exactly those simple positive roots. -/
theorem exists_sparse_root_witness {m : ℕ} (d : Fin (m + 1) → ℕ) (hd : Function.Injective d)
    (r : Fin m → ℝ) (hr : Function.Injective r) (hrpos : ∀ i, 0 < r i) :
    ∃ v : Fin (m + 1) → ℝ,
      let q : ℝ[X] := ∑ i, monomial (d i) (v i)
      q ≠ 0 ∧ (q.roots.filter (0 < ·)).Nodup ∧
        (∀ x, 0 < x → (q.eval x = 0 ↔ ∃ i, r i = x)) := by
  classical
  let A : Matrix (Fin m) (Fin (m + 1)) ℝ := fun i j => r i ^ d j
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv' : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let q : ℝ[X] := ∑ i, monomial (d i) (v i)
  have hcoeff (i : Fin (m+1)) : q.coeff (d i) = v i := by
    change ((∑ j, monomial (d j) (v j)) : ℝ[X]).coeff (d i) = v i
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact coeff_monomial_same _ _
    · intro j _ hji
      exact coeff_monomial_of_ne _ (fun h => hji (hd h.symm))
    · simp
  have hq : q ≠ 0 := by
    intro h
    apply hv0
    funext i
    rw [← hcoeff i, h, coeff_zero, Pi.zero_apply]
  have hroot (i : Fin m) : q.eval (r i) = 0 := by
    have h := congrFun hv' i
    simpa only [q, eval_finsetSum, eval_monomial, Matrix.mulVec, dotProduct,
      A, mul_comm, Pi.zero_apply] using h
  have hcard : q.support.card ≤ m + 1 := by
    have h₁ := Finset.card_le_card
      (support_monomial_sum_subset (Finset.univ : Finset (Fin (m+1))) d v)
    have h₂ : ((Finset.univ : Finset (Fin (m+1))).image d).card ≤ m+1 := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := d))
    exact h₁.trans h₂
  let roots := q.roots.filter (0 < ·)
  have hrbound : roots.card ≤ m := by
    have h := sparse_positive_roots q
    rw [Multiset.countP_eq_card_filter] at h
    change roots.card ≤ q.support.card - 1 at h
    omega
  let selected := (Finset.univ : Finset (Fin m)).image r
  have hselected : selected.card = m := by
    simp [selected, Finset.card_image_of_injective _ hr]
  have hsub : selected ⊆ roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hq).mpr (hroot i), hrpos i⟩)
  have hs' := Finset.card_le_card hsub
  have hupper := Multiset.toFinset_card_le roots
  have heq : selected = roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨v, hq, ?_, ?_⟩
  · change roots.Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  · intro x hx
    constructor
    · intro h
      have hm : x ∈ roots.toFinset := Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨(mem_roots hq).mpr h, hx⟩)
      rw [← heq] at hm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact hroot i

end OMA.Jatpil

namespace OMA.Jatpil

open Polynomial Set

/-- A real polynomial whose roots in an open interval all have even multiplicity
has one weak sign throughout that interval. -/
theorem even_roots_weak_sign (p : ℝ[X]) (hp : p ≠ 0) {l u : ℝ} (hlu : l < u)
    (h : ∀ x ∈ Ioo l u, Even (p.rootMultiplicity x)) :
    (∀ x ∈ Ioo l u, 0 ≤ p.eval x) ∨ (∀ x ∈ Ioo l u, p.eval x ≤ 0) := by
  classical
  let roots := p.roots.filter (· ∈ Ioo l u)
  let f : ℝ[X] := (roots.map fun x => X - C x).prod
  have hf_dvd : f ∣ p := (roots.prod_X_sub_C_dvd_iff_le_roots hp).mpr (Multiset.filter_le _ _)
  obtain ⟨q, hq⟩ := hf_dvd
  have hq0 : q ≠ 0 := by intro hz; apply hp; simp [hq, hz]
  have hf_roots : f.roots = roots := roots_multiset_prod_X_sub_C _
  have htotal : p.roots = roots + q.roots := by rw [hq, roots_mul (hq.symm ▸ hp), hf_roots]
  have hfree (x : ℝ) (hx : x ∈ Ioo l u) : q.eval x ≠ 0 := by
    have hcount : p.roots.count x = roots.count x + q.roots.count x := by
      rw [← Multiset.count_add, ← htotal]
    have hsame : roots.count x = p.roots.count x := Multiset.count_filter_of_pos hx
    have hz : q.roots.count x = 0 := by omega
    exact fun h => (Multiset.count_pos.mpr ((mem_roots hq0).mpr h)).ne' hz
  have hnonneg (x : ℝ) : 0 ≤ f.eval x := by
    change 0 ≤ ((roots.map fun x => X - C x).prod : ℝ[X]).eval x
    rw [Finset.prod_multiset_map_count, eval_prod]
    refine Finset.prod_nonneg fun y hy => ?_
    have hm := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hy)
    have evenCount : Even (roots.count y) := by
      rw [show roots.count y = p.roots.count y from Multiset.count_filter_of_pos hm.2, count_roots]
      exact h y hm.2
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact evenCount.pow_nonneg _
  obtain ⟨z, hz⟩ := nonempty_Ioo.mpr hlu
  have hsameSign (a b : ℝ) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
      (haq : q.eval a < 0) (hbq : 0 < q.eval b) : False := by
    rcases le_total a b with hab | hba
    · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hab q.continuousOn
        (show (0:ℝ) ∈ Icc (q.eval a) (q.eval b) from ⟨haq.le, hbq.le⟩)
      exact hfree c ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩ hcz
    · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hba q.continuousOn
        (show (0:ℝ) ∈ Icc (q.eval a) (q.eval b) from ⟨haq.le, hbq.le⟩)
      exact hfree c ⟨hb.1.trans_le hc.1, hc.2.trans_lt ha.2⟩ hcz
  rcases lt_or_gt_of_ne (hfree z hz) with hzn | hzp
  · right
    intro x hx
    have hxq : q.eval x ≤ 0 := le_of_not_gt (hsameSign z x hz hx hzn)
    rw [hq, eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hnonneg x) hxq
  · left
    intro x hx
    have hxq : 0 ≤ q.eval x := le_of_not_gt (fun hxn => hsameSign x z hx hz hxn hzp)
    rw [hq, eval_mul]
    exact mul_nonneg (hnonneg x) hxq

end OMA.Jatpil

namespace OMA.Jatpil

open Polynomial MeasureTheory Set
open scoped BigOperators

noncomputable def oddRoots (p : ℝ[X]) : Finset ℝ := by
  classical
  exact p.roots.toFinset.filter fun x => x ∈ Ioo (0:ℝ) 1 ∧ Odd (p.rootMultiplicity x)

theorem mem_oddRoots {p : ℝ[X]} {x : ℝ} :
    x ∈ oddRoots p ↔ x ∈ Ioo (0:ℝ) 1 ∧ Odd (p.rootMultiplicity x) := by
  classical
  simp only [oddRoots, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨Multiset.count_pos.mp ?_, h⟩
    rw [count_roots]
    obtain ⟨k, hk⟩ := h.2
    omega

/-- A function with the signs of a polynomial and orthogonal to `n` distinct
monomials must have at least `n` odd-multiplicity roots. The variable `u` permits
using a continuous parametrization of the unit interval, such as `exp (-t)`. -/
theorem sparse_moments_force_odd_roots (p : ℝ[X]) (hp : p ≠ 0) (u g : ℝ → ℝ)
    (hu : Continuous u) (hu_in : MapsTo u (Ioi 0) (Ioo 0 1))
    (hu_on : SurjOn u (Ioi 0) (Ioo 0 1))
    (hsgn : ∀ t > 0, ∃ C : ℝ, 0 < C ∧ g t = C * p.eval (u t))
    {n : ℕ} (d : Fin n → ℕ) (hd : Function.Injective d)
    (hint : ∀ i, IntegrableOn (fun t => g t * (u t) ^ d i) (Ioi 0))
    (hmom : ∀ i, ∫ t in Ioi (0:ℝ), g t * (u t) ^ d i = 0) :
    n ≤ (oddRoots p).card := by
  classical
  by_contra! hsmall
  let m := (oddRoots p).card
  let emb : Fin (m+1) → Fin n := Fin.castLE (show m+1 ≤ n by omega)
  let re := (oddRoots p).equivFin.symm
  let r : Fin m → ℝ := fun i => (re i : ℝ)
  have hr : Function.Injective r := Subtype.val_injective.comp re.injective
  have hrpos (i : Fin m) : 0 < r i := (mem_oddRoots.mp (re i).property).1.1
  obtain ⟨v, hne, hnodup, hroots⟩ := exists_sparse_root_witness (d ∘ emb)
    (hd.comp (Fin.castLE_injective _)) r hr hrpos
  let q : ℝ[X] := ∑ j, monomial (d (emb j)) (v j)
  change q ≠ 0 at hne
  change (q.roots.filter (0 < ·)).Nodup at hnodup
  change ∀ x, 0 < x → (q.eval x = 0 ↔ ∃ i, r i = x) at hroots
  have hxiff {x : ℝ} (hx : 0 < x) : q.eval x = 0 ↔ x ∈ oddRoots p := by
    rw [hroots x hx]
    constructor
    · rintro ⟨i, rfl⟩
      exact (re i).property
    · intro h
      refine ⟨re.symm ⟨x,h⟩, ?_⟩
      exact congrArg Subtype.val (re.apply_symm_apply ⟨x,h⟩)
  have hprod : p * q ≠ 0 := mul_ne_zero hp hne
  have heven (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : Even ((p*q).rootMultiplicity x) := by
    rw [rootMultiplicity_mul hprod]
    by_cases ho : x ∈ oddRoots p
    · have hqr : x ∈ q.roots.filter (0 < ·) := Multiset.mem_filter.mpr
        ⟨(mem_roots hne).mpr ((hxiff hx.1).mpr ho), hx.1⟩
      have hc := Multiset.count_eq_one_of_mem hnodup hqr
      rw [Multiset.count_filter_of_pos hx.1, count_roots] at hc
      rw [hc]
      exact (mem_oddRoots.mp ho).2.add_odd odd_one
    · have hq0 : q.rootMultiplicity x = 0 :=
        rootMultiplicity_eq_zero (mt (hxiff hx.1).mp ho)
      rw [hq0, add_zero, ← Nat.not_odd_iff_even]
      exact fun h => ho (mem_oddRoots.mpr ⟨hx, h⟩)
  let w : ℝ → ℝ := fun t => g t * q.eval (u t)
  have w_exp (t : ℝ) : w t = ∑ j, v j * (g t * u t ^ d (emb j)) := by
    simp only [w, q, eval_finsetSum, eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have w_int : IntegrableOn w (Ioi 0) := by
    rw [show w = (fun t => ∑ j, v j * (g t * u t ^ d (emb j))) from funext w_exp]
    exact integrable_finsetSum _ fun j _ => (hint (emb j)).const_mul (v j)
  have w_zero : ∫ t in Ioi (0:ℝ), w t = 0 := by
    simp_rw [w_exp]
    rw [integral_finsetSum _ (fun j _ => (hint (emb j)).const_mul (v j))]
    simp [integral_const_mul, hmom]
  have hrel (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ∃ C : ℝ, 0 < C ∧ w t = C * (p*q).eval (u t) := by
    obtain ⟨C, hC, hg⟩ := hsgn t ht
    exact ⟨C, hC, by simp only [w, eval_mul, hg, mul_assoc]⟩
  have hpt : ∃ x ∈ Ioo (0:ℝ) 1, (p*q).eval x ≠ 0 := by
    by_contra! hzero
    apply hprod
    refine (p*q).eq_zero_of_infinite_isRoot ((Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono ?_)
    exact hzero
  obtain ⟨x, hx, hx_ne⟩ := hpt
  obtain ⟨t, ht, ht_eq⟩ := hu_on hx
  let W : Set ℝ := Function.support (fun t => (p*q).eval (u t)) ∩ Ioi 0
  have hWopen : IsOpen W := by
    have hcont : Continuous (fun t => (p*q).eval (u t)) := (p*q).continuous.comp hu
    exact hcont.isOpen_support.inter isOpen_Ioi
  have hWpos : 0 < volume W :=
    hWopen.measure_pos volume ⟨t, by simpa [ht_eq] using hx_ne, ht⟩
  have hW : Function.support w ∩ Ioi 0 = W := by
    ext y
    simp only [W, mem_inter_iff, Function.mem_support]
    by_cases hy : y ∈ Ioi (0:ℝ)
    · obtain ⟨C, Cpos, hC⟩ := hrel y hy
      simp [hy, hC, Cpos.ne']
    · simp [hy]
  have positiveIntegral (z : ℝ → ℝ) (hz_int : IntegrableOn z (Ioi 0))
      (hz_nonneg : ∀ t ∈ Ioi (0:ℝ), 0 ≤ z t)
      (hz_W : Function.support z ∩ Ioi 0 = W) : 0 < ∫ t in Ioi (0:ℝ), z t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hz_nonneg)) hz_int).mpr ?_
    rwa [hz_W]
  rcases even_roots_weak_sign (p*q) hprod (show (0:ℝ) < 1 by norm_num) heven with hn | hn
  · have wpos := positiveIntegral w w_int (fun y hy => by
      obtain ⟨C, Cpos, hC⟩ := hrel y hy
      rw [hC]
      exact mul_nonneg Cpos.le (hn _ (hu_in hy))) hW
    linarith
  · have wpos := positiveIntegral (-w) w_int.neg (fun y hy => by
      obtain ⟨C, Cpos, hC⟩ := hrel y hy
      rw [Pi.neg_apply, hC, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos Cpos.le (hn _ (hu_in hy))) (by simpa using hW)
    simp [integral_neg, w_zero] at wpos

end OMA.Jatpil

namespace OMA.AllPassGram

open Matrix Polynomial MeasureTheory Set
open scoped BigOperators

noncomputable def scaledExp (L t : ℝ) : ℝ := Real.exp (-t/L)

theorem scaledExp_strictAnti {L : ℝ} (hL : 0 < L) : StrictAnti (scaledExp L) := by
  intro a b hab
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hab) hL)

theorem scaledExp_mapsTo {L : ℝ} (hL : 0 < L) : MapsTo (scaledExp L) (Ioi 0) (Ioo 0 1) := by
  intro t ht
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hL)⟩

theorem scaledExp_surjOn {L : ℝ} (hL : 0 < L) : SurjOn (scaledExp L) (Ioi 0) (Ioo 0 1) := by
  intro x hx
  refine ⟨-(L*Real.log x), neg_pos.mpr (mul_neg_of_pos_of_neg hL (Real.log_neg hx.1 hx.2)), ?_⟩
  have h : -(-(L*Real.log x))/L = Real.log x := by field_simp [hL.ne']
  rw [scaledExp, h, Real.exp_log hx.1]

theorem scaledExp_pow (L t : ℝ) (d : ℕ) :
    (scaledExp L t)^d = Real.exp (-((d : ℝ)/L)*t) := by
  unfold scaledExp
  rw [← Real.exp_nat_mul]
  congr 1
  ring

noncomputable def expPoly {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℝ) : ℝ[X] :=
  ∑ i, monomial (d i) (v i)

theorem expPoly_eval {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℝ) (L t : ℝ) :
    (expPoly d v).eval (scaledExp L t) = expSum (fun i => (d i : ℝ)/L) v t := by
  simp [expPoly, eval_finsetSum, eval_monomial, scaledExp_pow, expSum]

theorem expPoly_ne_zero {n : ℕ} (d : Fin n → ℕ) (hd : Function.Injective d)
    (v : Fin n → ℝ) (hv : v ≠ 0) : expPoly d v ≠ 0 := by
  intro h
  apply hv
  funext i
  have hc := congrArg (fun p : ℝ[X] => p.coeff (d i)) h
  simp only [expPoly, finsetSum_coeff, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hij
    exact coeff_monomial_of_ne _ (fun he => hij (hd he.symm))
  · simp

theorem expPoly_support_card {n : ℕ} (d : Fin n → ℕ) (v : Fin n → ℝ) :
    (expPoly d v).support.card ≤ n := by
  refine (Finset.card_le_card (Jatpil.support_monomial_sum_subset Finset.univ d v)).trans ?_
  simpa using (Finset.card_image_le (s := Finset.univ) (f := d))

/-- For rates with a common denominator, a nonzero concentration eigenvector
cannot have value zero at the cut. This implies one-dimensional eigenspaces. -/
theorem concentration_eigenvector_at_cut_ne_zero {n : ℕ} (a : Fin n → ℝ)
    (apos : ∀ i, 0 < a i) {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ)
    (hd : Function.Injective d) (ha : ∀ i, a i = (d i : ℝ)/L)
    (v : Fin n → ℝ) (hv : v ≠ 0) {t μ : ℝ} (ht : 0 < t)
    (he : concentration a (residue a) t *ᵥ v = μ • v) : expSum a v t ≠ 0 := by
  have hs : Function.Injective a := by
    intro i j h
    apply hd
    have hh : (d i : ℝ) / L = (d j : ℝ) / L := by simpa only [ha] using h
    field_simp [hL.ne'] at hh
    exact_mod_cast hh
  have ham : a = fun i => (d i : ℝ)/L := funext ha
  have hμ := concentration_eigenvalue_bounds a v apos hs hv ht he
  let u : ℝ → ℝ := scaledExp L
  let p := expPoly d v
  have hp : p ≠ 0 := expPoly_ne_zero d hd v hv
  have hp_at (s : ℝ) : p.eval (u s) = expSum a v s := by
    rw [ham]
    exact expPoly_eval d v L s
  let R : ℝ[X] := (C (u t) - X) * p
  have hR : R ≠ 0 := mul_ne_zero (sub_ne_zero.mpr fun h => by
    have h' := congrArg (fun q : ℝ[X] => q.coeff 1) h
    simp at h') hp
  intro hzero
  have hp_cut : p.eval (u t) = 0 := (hp_at t).trans hzero
  let g : ℝ → ℝ := fun s => ((if t < s then 1 else 0) - μ) * expSum a v s
  have hu_cont : Continuous u := by
    change Continuous (fun s : ℝ => Real.exp (-s/L))
    fun_prop
  have hg_sgn (s : ℝ) (_hs : 0 < s) : ∃ w : ℝ, 0 < w ∧ g s = w * R.eval (u s) := by
    have hR_at : R.eval (u s) = (u t - u s) * expSum a v s := by
      simp only [R, eval_mul, eval_sub, eval_C, eval_X, hp_at]
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hden : u t - u s < 0 := sub_neg.mpr (scaledExp_strictAnti hL hst)
      refine ⟨(0-μ)/(u t-u s), div_pos_of_neg_of_neg (by linarith [hμ.1]) hden, ?_⟩
      change ((if t < s then 1 else 0) - μ) * expSum a v s = _
      rw [if_neg hst.not_gt, hR_at, ← mul_assoc, div_mul_cancel₀ _ hden.ne]
    · refine ⟨1, one_pos, ?_⟩
      simp [g, hR_at, hzero]
    · have hden : 0 < u t - u s := sub_pos.mpr (scaledExp_strictAnti hL hts)
      refine ⟨(1-μ)/(u t-u s), div_pos (by linarith [hμ.2]) hden, ?_⟩
      change ((if t < s then 1 else 0) - μ) * expSum a v s = _
      rw [if_pos hts, hR_at, ← mul_assoc, div_mul_cancel₀ _ hden.ne']
  have hmul := congrArg (fun w => gram a *ᵥ w) he
  change gram a *ᵥ (concentration a (residue a) t *ᵥ v) = gram a *ᵥ (μ • v) at hmul
  rw [mulVec_mulVec, gram_mul_concentration a (residue a) t (residue_ne_zero a apos hs)
    (cauchy_diagonal_residues a apos hs), mulVec_smul] at hmul
  change tailGram a t *ᵥ v = μ • (gram a *ᵥ v) at hmul
  have htail0 : tailGram a 0 = gram a := by simp [tailGram]
  have hterms (i : Fin n) (s : ℝ) : g s * u s ^ d i =
      (Ioi t).indicator (fun s => Real.exp (-a i * s) * expSum a v s) s -
        μ * (Real.exp (-a i * s) * expSum a v s) := by
    have hpow : u s ^ d i = Real.exp (-a i*s) := by rw [ha i]; exact scaledExp_pow L s (d i)
    simp only [g, hpow, indicator, mem_Ioi]
    split <;> ring
  have hWeightedMono (i : Fin n) :
      IntegrableOn (fun s => g s * u s ^ d i) (Ioi 0) := by
    simp_rw [hterms i]
    exact ((exp_mul_expSum_integrable a v apos 0 i).indicator measurableSet_Ioi).sub
      ((exp_mul_expSum_integrable a v apos 0 i).const_mul μ)
  have hWeightedZero (i : Fin n) : ∫ s in Ioi (0:ℝ), g s * u s ^ d i = 0 := by
    simp_rw [hterms i]
    rw [integral_sub ((exp_mul_expSum_integrable a v apos 0 i).indicator measurableSet_Ioi)
      ((exp_mul_expSum_integrable a v apos 0 i).const_mul μ),
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (show Ioi t ⊆ Ioi (0:ℝ) from fun _ hz => ht.trans hz),
      integral_const_mul, ← tailGram_mulVec_eq a v apos t i,
      ← tailGram_mulVec_eq a v apos 0 i, htail0]
    have hh := congrFun hmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hh
    linarith
  have big := Jatpil.sparse_moments_force_odd_roots R hR u g hu_cont
    (scaledExp_mapsTo hL) (scaledExp_surjOn hL) hg_sgn d hd hWeightedMono hWeightedZero
  let pr := p.roots.filter (0 < ·)
  have hsub : Jatpil.oddRoots R ⊆ pr.toFinset := by
    intro x hx
    rcases Jatpil.mem_oddRoots.mp hx with ⟨hin, odd⟩
    have hroot : R.IsRoot x := (rootMultiplicity_pos hR).mp (by obtain ⟨k,hk⟩ := odd; omega)
    change R.eval x = 0 at hroot
    simp only [R, eval_mul, eval_sub, eval_C, eval_X] at hroot
    have hxp : p.eval x = 0 := by
      rcases mul_eq_zero.mp hroot with h | h
      · rwa [← sub_eq_zero.mp h]
      · exact h
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(mem_roots hp).mpr hxp, hin.1⟩)
  have hc := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le pr)
  have hl := Jatpil.sparse_positive_roots p
  rw [Multiset.countP_eq_card_filter] at hl
  change pr.card ≤ p.support.card - 1 at hl
  have hp_card : p.support.card ≤ n := expPoly_support_card d v
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    exact hv (Subsingleton.elim _ _)
  omega

/-- A concentration eigenspace has dimension one when it is nonzero. -/
theorem concentration_eigenvectors_proportional {n : ℕ} (a : Fin n → ℝ)
    (apos : ∀ i, 0 < a i) {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ)
    (hd : Function.Injective d) (ha : ∀ i, a i = (d i : ℝ)/L)
    (v w : Fin n → ℝ) (hv : v ≠ 0) {t μ : ℝ} (ht : 0 < t)
    (hev : concentration a (residue a) t *ᵥ v = μ • v)
    (hew : concentration a (residue a) t *ᵥ w = μ • w) :
    ∃ c : ℝ, w = c • v := by
  have hv_at := concentration_eigenvector_at_cut_ne_zero a apos hL d hd ha v hv ht hev
  let c := expSum a w t / expSum a v t
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hne
  have hz : concentration a (residue a) t *ᵥ (w - c • v) = μ • (w - c • v) := by
    rw [mulVec_sub, mulVec_smul, hew, hev, smul_sub, smul_comm c μ]
  apply concentration_eigenvector_at_cut_ne_zero a apos hL d hd ha _ hne ht hz
  have hsum : expSum a (w - c • v) t = expSum a w t - c * expSum a v t := by
    simp only [expSum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
  rw [hsum, show c = _ from rfl, div_mul_cancel₀ _ hv_at, sub_self]

/-- No independent Hankel eigenvectors share an absolute eigenvalue. -/
theorem hankel_eigenvectors_squared_proportional {n : ℕ} (a : Fin n → ℝ)
    (apos : ∀ i, 0 < a i) (ha_injective : Function.Injective a)
    {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ)
    (hd : Function.Injective d) (ha : ∀ i, a i = (d i : ℝ)/L)
    (v w : Fin n → ℝ) (hv : v ≠ 0) {t lam mu : ℝ} (ht : 0 < t)
    (hev : hankel a (residue a) t *ᵥ v = lam • v)
    (hew : hankel a (residue a) t *ᵥ w = mu • w) (hsq : lam^2 = mu^2) :
    ∃ c : ℝ, w = c • v := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  obtain ⟨hv0,hev0⟩ := hankel_eigenvector_to_concentration a v apos ha_injective hv hev
  obtain ⟨_,hew0⟩ := hankel_eigenvector_to_concentration a w apos ha_injective hw hew
  simp only [← hsq] at hew0
  obtain ⟨c,hc⟩ := concentration_eigenvectors_proportional a apos hL d hd ha _ _ hv0 ht hev0 hew0
  refine ⟨c, ?_⟩
  let J := hankel a (residue a) 0
  have hJ : J*J = 1 := by simpa [J, pow_two] using residue_hankel_zero_involution a apos ha_injective
  change J *ᵥ w = c • (J *ᵥ v) at hc
  have hh := congrArg (fun x => J *ᵥ x) hc
  change J *ᵥ (J *ᵥ w) = J *ᵥ (c • (J *ᵥ v)) at hh
  simpa only [mulVec_mulVec, mulVec_smul, hJ, one_mulVec] using hh

end OMA.AllPassGram

namespace OMA.AllPassGram

open Matrix
open scoped BigOperators MatrixOrder ComplexConjugate InnerProductSpace

variable {n : ℕ}

theorem gram_posDef (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) : (gram a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · exact isHermitian_iff_isSymm.mpr (gram_transpose a)
  · have hb := tailGram_strict_bounds a v apos ha hv (show (0:ℝ) < 1 by norm_num)
    simpa only [star_trivial] using hb.1.trans hb.2

noncomputable def gramSqrt (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (gram a)

private theorem gramSqrt_mul_self (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) : gramSqrt a * gramSqrt a = gram a :=
  CFC.sqrt_mul_sqrt_self (gram a) (gram_posDef a apos ha).posSemidef.nonneg

theorem gramSqrt_det_unit (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) : IsUnit (gramSqrt a).det := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (gram_posDef a apos ha).isUnit
  exact isUnit_of_mul_isUnit_left (by simpa only [← det_mul, gramSqrt_mul_self a apos ha] using hg :
    IsUnit ((gramSqrt a).det * (gramSqrt a).det))

noncomputable def symmetricHankel (a : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gramSqrt a * diagonal (fun i => residue a i * Real.exp (-a i * t)) * gramSqrt a

theorem symmetricHankel_isHermitian (a : Fin n → ℝ) (t : ℝ) :
    (symmetricHankel a t).IsHermitian := by
  have hs : (gramSqrt a).IsHermitian := (CFC.sqrt_nonneg (gram a)).posSemidef.isHermitian
  let D := diagonal (fun i => residue a i * Real.exp (-a i * t))
  have hd : D.IsHermitian := isHermitian_diagonal _
  change ((gramSqrt a * D) * gramSqrt a)ᴴ = (gramSqrt a * D) * gramSqrt a
  simp only [conjTranspose_mul, hs.eq, hd.eq, Matrix.mul_assoc]

theorem symmetricHankel_trace (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (t : ℝ) : (symmetricHankel a t).trace = (hankel a (residue a) t).trace := by
  unfold symmetricHankel hankel
  rw [trace_mul_comm, ← Matrix.mul_assoc, gramSqrt_mul_self a apos ha, trace_mul_comm]

theorem symmetricHankel_intertwine (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (t : ℝ) :
    symmetricHankel a t * gramSqrt a = gramSqrt a * hankel a (residue a) t := by
  unfold symmetricHankel hankel
  rw [mul_assoc _ (gramSqrt a), gramSqrt_mul_self a apos ha, Matrix.mul_assoc]

private theorem hankel_eigenvector_of_symmetric (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) {t lam : ℝ} {u : Fin n → ℝ} (hu : u ≠ 0)
    (he : symmetricHankel a t *ᵥ u = lam • u) :
    let v := (gramSqrt a)⁻¹ *ᵥ u
    v ≠ 0 ∧ gramSqrt a *ᵥ v = u ∧ hankel a (residue a) t *ᵥ v = lam • v := by
  let S := gramSqrt a
  let v := S⁻¹ *ᵥ u
  have hd := gramSqrt_det_unit a apos ha
  have hS : S * S⁻¹ = 1 := mul_nonsing_inv S hd
  have hSr : S⁻¹ * S = 1 := nonsing_inv_mul S hd
  have hp : S *ᵥ v = u := by
    change S *ᵥ (S⁻¹ *ᵥ u) = u
    rw [mulVec_mulVec, hS, one_mulVec]
  have hv : v ≠ 0 := by
    intro z
    apply hu
    rw [← hp, z, mulVec_zero]
  have hm : S *ᵥ (hankel a (residue a) t *ᵥ v) = S *ᵥ (lam • v) := by
    rw [mulVec_mulVec, ← symmetricHankel_intertwine a apos ha, ← mulVec_mulVec, hp,
      he, mulVec_smul, hp]
  have hm' := congrArg (fun x => S⁻¹ *ᵥ x) hm
  change S⁻¹ *ᵥ (S *ᵥ (hankel a (residue a) t *ᵥ v)) = S⁻¹ *ᵥ (S *ᵥ (lam • v)) at hm'
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hSr, one_mul, one_mulVec] at hm'
  exact ⟨hv,hp,hm'⟩

/-- The rational-rate Hankel has a real spectrum with distinct squared magnitudes. -/
theorem symmetricHankel_eigenvalues (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha_inj : Function.Injective a) {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ)
    (hd : Function.Injective d) (ha : ∀ i, a i = (d i : ℝ)/L)
    {t : ℝ} (ht : 0 < t) :
    let H := symmetricHankel_isHermitian a t
    (∀ i, 0 < |H.eigenvalues i| ∧ |H.eigenvalues i| < 1) ∧
      Function.Injective (fun i => (H.eigenvalues i)^2) := by
  let H := symmetricHankel_isHermitian a t
  have hvec (i : Fin n) : (⇑(H.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (H.eigenvectorBasis.orthonormal.ne_zero i)
  constructor
  · intro i
    obtain ⟨hv,_,he⟩ := hankel_eigenvector_of_symmetric a apos ha_inj (hvec i)
      (H.mulVec_eigenvectorBasis i)
    exact hankel_eigenvalue_bounds a _ apos ha_inj hv ht he
  · intro i j hij
    by_contra hi
    obtain ⟨hv,hVi,he⟩ := hankel_eigenvector_of_symmetric a apos ha_inj (hvec i)
      (H.mulVec_eigenvectorBasis i)
    obtain ⟨_,hWj,hf⟩ := hankel_eigenvector_of_symmetric a apos ha_inj (hvec j)
      (H.mulVec_eigenvectorBasis j)
    change (H.eigenvalues i)^2 = (H.eigenvalues j)^2 at hij
    obtain ⟨c,hprop⟩ := hankel_eigenvectors_squared_proportional a apos ha_inj hL d hd ha _ _
      hv ht he hf hij
    have hre := congrArg (fun x => gramSqrt a *ᵥ x) hprop
    change gramSqrt a *ᵥ ((gramSqrt a)⁻¹ *ᵥ ⇑(H.eigenvectorBasis j)) =
      gramSqrt a *ᵥ (c • ((gramSqrt a)⁻¹ *ᵥ ⇑(H.eigenvectorBasis i))) at hre
    rw [mulVec_smul, hWj, hVi] at hre
    have hpro : H.eigenvectorBasis j = c • H.eigenvectorBasis i := by
      ext k
      exact congrFun hre k
    have hz := H.eigenvectorBasis.orthonormal.2 hi
    change ⟪H.eigenvectorBasis i,H.eigenvectorBasis j⟫_ℝ = 0 at hz
    rw [hpro, real_inner_smul_right, real_inner_self_eq_norm_sq,
      H.eigenvectorBasis.orthonormal.1 i] at hz
    simp only [one_pow, mul_one] at hz
    exact H.eigenvectorBasis.orthonormal.ne_zero j (by simp [hpro, hz])

end OMA.AllPassGram

namespace OMA.AllPassGram

open MeasureTheory Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of the all-pass partial fractions at zero gives the signed
zero-time value of the step response. -/
theorem residue_stepResponse_zero (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) :
    stepResponse a (residue a) 0 = (-1 : ℝ) ^ Fintype.card ι := by
  have hrat := allPass_partial_fraction a ha 0 (fun i => by simpa using (apos i).ne')
  have hb : allPass a 0 = 1 := by
    unfold allPass
    simp [fun i => (apos i).ne']
  rw [hb] at hrat
  simp only [zero_add] at hrat
  simp only [stepResponse, mul_zero, Real.exp_zero, mul_one]
  linarith

private theorem weighted_terms_integrable (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 < s) (i : ι) :
    IntegrableOn (fun t : ℝ => residue a i / a i *
      (Real.exp (-a i * t) * Real.exp (-s * t))) (Ioi 0) := by
  have h (t : ℝ) : -a i * t + -s * t = -(a i+s)*t := by ring
  simp_rw [← Real.exp_add, h]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (apos i) hs)) _).const_mul _

theorem weighted_stepResponse_integrable (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => stepResponse a (residue a) t * Real.exp (-s * t)) (Ioi 0) := by
  simp only [stepResponse, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) _).sub
    (integrable_finsetSum _ (fun i _ => weighted_terms_integrable a apos hs i))

/-- The Laplace transform of the real-pole step response. -/
theorem stepResponse_transform (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), stepResponse a (residue a) t * Real.exp (-s * t)) =
      allPass a s / s := by
  have hb0 := residue_stepResponse_zero a apos ha
  simp only [stepResponse, mul_zero, Real.exp_zero, mul_one] at hb0
  have hfirst : (∫ t in Ioi (0:ℝ), Real.exp (-s * t)) = 1/s := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
    simp
  have hi (i : ι) : (∫ t in Ioi (0:ℝ), residue a i / a i *
      (Real.exp (-a i * t) * Real.exp (-s * t))) = residue a i / a i / (s+a i) := by
    rw [integral_const_mul, exp_product_integral _ _ (add_pos (apos i) hs)]
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul, div_eq_mul_inv, add_comm (s:ℝ)]
  simp only [stepResponse, sub_mul, one_mul, Finset.sum_mul, mul_assoc]
  rw [integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) _)
      (integrable_finsetSum _ (fun i _ => weighted_terms_integrable a apos hs i)),
    integral_finsetSum _ (fun i _ => weighted_terms_integrable a apos hs i), hfirst]
  simp_rw [hi]
  rw [allPass_partial_fraction a ha s (fun i => (add_pos (apos i) hs).ne'), ← hb0,
    sub_add_eq_add_sub, sub_div, add_div, Finset.sum_div, Finset.sum_div, add_sub_assoc,
    ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hs.ne', (apos i).ne', (add_pos (apos i) hs).ne', (add_pos hs (apos i)).ne']
  ring

theorem stepResponse_moment_zero (a : ι → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (i : ι) :
    (∫ t in Ioi (0:ℝ), stepResponse a (residue a) t * Real.exp (-a i * t)) = 0 := by
  rw [stepResponse_transform a apos ha (apos i), allPass_at_rate, zero_div]

end OMA.AllPassGram

/-!
# Reciprocal integer rates in Jatpil’s sum

For each rate, its match with the canonical residues follows from a vanishing
nth forward difference of a polynomial of degree n−1. The Cauchy identity
then shows that the residues are uniquely determined by those moments.
-/

namespace OMA.JatpilResidue

open Polynomial Matrix OMA.S_mo_507483 OMA.AllPassGram
open scoped BigOperators

private theorem product_rising (n j : ℕ) :
    (∏ l ∈ Finset.Icc 1 n, ((j : ℝ) + (l : ℝ))) = (n.factorial : ℝ) * ((n+j).choose n : ℝ) := by
  have hI : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext l; simp
  rw [hI, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  have aux : (∏ k ∈ Finset.range n, ((j : ℝ) + ((1+k : ℕ) : ℝ))) =
      ((∏ k ∈ Finset.range n, (j+1+k) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro k _
    push_cast
    ring
  rw [aux, ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose']
  push_cast
  rw [show j + 1 + n - 1 = n + j by omega]

private theorem eval_rising_polynomial (n i j : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    ((i : ℝ) + (j : ℝ)) *
      (∏ l ∈ (Finset.Icc 1 n).erase i, (X + C (l:ℝ)) : ℝ[X]).eval (j : ℝ) =
        (n.factorial : ℝ) * ((n+j).choose n : ℝ) := by
  simp only [eval_prod, eval_add, eval_X, eval_C]
  rw [add_comm (i:ℝ),
    Finset.mul_prod_erase _ (fun l : ℕ => (j : ℝ) + (l : ℝ)) hi, product_rising]

/-- The exact Mellin cancellation at each reciprocal integer rate. -/
theorem binomial_moment_zero (n i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    ∑ j ∈ Finset.range (n+1), (k n j : ℝ) / ((i : ℝ) + (j : ℝ)) = 0 := by
  let P : ℝ[X] := ∏ l ∈ (Finset.Icc 1 n).erase i, (X + C (l : ℝ))
  have hP : P.natDegree < n := by
    dsimp only [P]
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hi, Nat.card_Icc]
    simp only [Nat.cast_id]
    have hp := (Finset.mem_Icc.mp hi).1
    have hle := (Finset.mem_Icc.mp hi).2
    omega
  have hΔ := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) (0 : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hΔ
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Pi.zero_apply] at hΔ
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ j ∈ Finset.range (n+1),
      (-1 / (n.factorial : ℝ)) * ((-1:ℝ) ^ (n-j) * (n.choose j : ℝ) * P.eval (j : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hip : 0 < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      have hden : (i : ℝ) + (j : ℝ) ≠ 0 := by positivity
      have hprod : ((i : ℝ) + (j : ℝ)) * P.eval (j : ℝ) =
          (n.factorial : ℝ) * ((n+j).choose n : ℝ) := eval_rising_polynomial n i j hi
      have hsg : (-1:ℝ) ^ (n+j+1) = -((-1:ℝ) ^ (n-j)) := by
        rw [show n+j+1=(n-j)+2*j+1 by omega, pow_succ, pow_add, pow_mul]
        norm_num
      have hsym : (n+j).choose j = (n+j).choose n := by
        have h := Nat.choose_symm (show j ≤ n+j by omega)
        simpa only [Nat.add_sub_cancel] using h.symm
      simp only [k, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hsg, hsym]
      field_simp
      linear_combination (n.choose j : ℝ) * hprod
    _ = 0 := by rw [← Finset.mul_sum, hΔ, mul_zero]

noncomputable def rates (n : ℕ) (i : Fin n) : ℝ := 1 / ((i.val : ℝ) + 1)

theorem rates_pos (n : ℕ) (i : Fin n) : 0 < rates n i := by
  unfold rates
  positivity

theorem rates_injective (n : ℕ) : Function.Injective (rates n) := by
  intro i j h
  unfold rates at h
  have hi : ((i.val:ℝ)+1) ≠ 0 := by positivity
  have hj : ((j.val:ℝ)+1) ≠ 0 := by positivity
  field_simp at h
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ)=(j.val:ℝ) by linarith)

private theorem sum_fin_succ (n : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin n, g (i.val+1)) = ∑ j ∈ Finset.Icc 1 n, g j := by
  refine Finset.sum_bij (fun i _ => i.val+1) (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  exact ⟨⟨j-1, by omega⟩, Finset.mem_univ _, by simp; omega⟩

private theorem tail_moment (n i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    (i:ℝ) * (∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) / ((i : ℝ) + (j : ℝ))) = (-1 : ℝ)^n := by
  have hip : (i:ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hi).1; omega : i ≠ 0)
  have h := binomial_moment_zero n i hi
  have he : Finset.Icc 1 n = (Finset.range (n+1)).erase 0 := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [he, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))]
  rw [h]
  simp only [Nat.cast_zero, add_zero, zero_sub, k, add_zero, Nat.choose_zero_right, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_one, mul_one, pow_succ]
  field_simp

private noncomputable def coefficients (n : ℕ) (i : Fin n) : ℝ :=
  -(k n (i.val+1) : ℝ) * rates n i

private theorem coefficient_moment (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, coefficients n j / (rates n i + rates n j) = -(-1:ℝ)^n := by
  have ha (j : Fin n) : coefficients n j / (rates n i + rates n j) =
        -(((i.val+1 : ℕ) : ℝ) * ((k n (j.val+1) : ℝ) /
          (((i.val+1 : ℕ) : ℝ) + ((j.val+1 : ℕ) : ℝ)))) := by
    unfold coefficients rates
    push_cast
    have h1 : ((i.val:ℝ)+1) ≠ 0 := by positivity
    have h2 : ((j.val:ℝ)+1) ≠ 0 := by positivity
    have h3 : (1:ℝ)/((i.val:ℝ)+1) + 1/((j.val:ℝ)+1) ≠ 0 := by positivity
    have h4 : ((i.val:ℝ)+1) + ((j.val:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [ha]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [sum_fin_succ n (fun j =>
    (k n j : ℝ) / (((i.val+1 : ℕ) : ℝ) + (j : ℝ)))]
  rw [tail_moment n (i.val+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- The binomial coefficients give exactly the canonical residues at rates 1/i. -/
theorem coefficients_eq_residue (n : ℕ) : coefficients n = residue (rates n) := by
  let a := rates n
  let b := residue a
  let c := coefficients n
  have hm (i : Fin n) : ∑ j : Fin n, c j / (a i + a j) = ∑ j : Fin n, b j / (a i + a j) := by
    have h := allPass_partial_fraction a (rates_injective n) (a i)
      (fun j => (add_pos (rates_pos n j) (rates_pos n i)).ne')
    rw [allPass_at_rate] at h
    simp only [Fintype.card_fin] at h
    rw [coefficient_moment]
    linarith
  have hz : gram a *ᵥ (c-b) = 0 := by
    rw [mulVec_sub]
    apply sub_eq_zero.mpr
    funext i
    simp only [mulVec, dotProduct, gram_apply]
    simpa only [div_eq_mul_inv, one_mul, mul_comm _ ((a i + a _)⁻¹)] using hm i
  have hinv := cauchy_diagonal_residues a (rates_pos n) (rates_injective n)
  have hz' : diagonal (fun i => (b i)⁻¹) *ᵥ (c-b) = 0 := by
    rw [← hinv, ← mulVec_mulVec, hz, mulVec_zero]
  have hcb : c-b = 0 := by
    funext i
    have h := congrFun hz' i
    simpa [mulVec_diagonal, b, residue_ne_zero a (rates_pos n) (rates_injective n) i] using h
  exact sub_eq_zero.mp hcb

/-- Jatpil’s original function is the canonical step response under x=exp(-t). -/
theorem jatpil_eq_stepResponse (n : ℕ) {x : ℝ} (hx : 0 < x) :
    f n x = stepResponse (rates n) (residue (rates n)) (-Real.log x) := by
  unfold f stepResponse
  rw [← sum_fin_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← coefficients_eq_residue, ← neg_mul]
  have hi : rates n i ≠ 0 := (rates_pos n i).ne'
  have hn : -(coefficients n i / rates n i) = (k n (i.val+1):ℝ) := by
    unfold coefficients
    rw [mul_div_cancel_right₀ _ hi, neg_neg]
  rw [hn, Real.rpow_def_of_pos hx]
  congr 2
  unfold rates
  push_cast
  ring

end OMA.JatpilResidue

/-!
# Jatpil's common denominator and transfer to the original bound
-/

namespace OMA.JatpilResidue

open OMA.AllPassGram OMA.S_mo_507483

/-- The reciprocal integer rates have a common denominator (n!). -/
def factorialNumerator (n : ℕ) (i : Fin n) : ℕ := n.factorial / (i.val + 1)

theorem common_denominator (n : ℕ) (i : Fin n) :
    rates n i = (factorialNumerator n i : ℝ) / (n.factorial : ℝ) := by
  have hd := Nat.dvd_factorial (Nat.succ_pos i.val) (Nat.succ_le_of_lt i.isLt)
  have hp : (factorialNumerator n i : ℝ) * ((i.val : ℝ) + 1) = (n.factorial : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hd :
      factorialNumerator n i * (i.val + 1) = n.factorial)
  unfold rates
  have hleft : (i.val : ℝ) + 1 ≠ 0 := by positivity
  have hright : (n.factorial : ℝ) ≠ 0 := by positivity
  exact (div_eq_div_iff hleft hright).mpr (by rw [one_mul, hp])

theorem factorialNumerator_injective (n : ℕ) : Function.Injective (factorialNumerator n) := by
  intro i j h
  apply rates_injective n
  rw [common_denominator n i, common_denominator n j, h]

/-- Specializing the bound for rational-rate all-pass responses proves Jatpil's
original inequality, with the endpoint (x=0) supplied directly. -/
theorem transfer_rational_rate_bound
    (h : ∀ {n : ℕ} (a : Fin n → ℝ), (∀ i, 0 < a i) → Function.Injective a →
      ∀ {L : ℝ}, 0 < L → ∀ d : Fin n → ℕ, Function.Injective d →
      (∀ i, a i = (d i : ℝ) / L) →
      ∀ t : ℝ, 0 ≤ t → |stepResponse a (residue a) t| ≤ 1) :
    type_of% @OMA.S_mo_507483.main := by
  intro n x hx hx1
  rcases eq_or_lt_of_le hx with h0 | h0
  · subst x
    have hz : f n 0 = 1 := by
      unfold f
      rw [Finset.sum_eq_zero, add_zero]
      intro j hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [Real.zero_rpow (by positivity : (1 : ℝ) / (j : ℝ) ≠ 0), mul_zero]
    rw [hz, abs_one]
  rw [jatpil_eq_stepResponse n h0]
  exact h (rates n) (rates_pos n) (rates_injective n) (by positivity)
    (factorialNumerator n) (factorialNumerator_injective n) (common_denominator n)
    (-Real.log x) (neg_nonneg.mpr (Real.log_nonpos hx hx1))

end OMA.JatpilResidue

namespace OMA.AllPassGram

open scoped BigOperators

/-- For increasing positive real rates, residues alternate in sign, starting
with a positive residue. -/
theorem residue_sign_of_strictMono {n : ℕ} (a : Fin n → ℝ)
    (apos : ∀ i, 0 < a i) (ha : StrictMono a) (i : Fin n) :
    Even i.val ↔ 0 < residue a i := by
  classical
  let s := (Finset.univ : Finset (Fin n)).erase i
  let f : Fin n → ℝ := fun j => (a i + a j)/(a j-a i)
  have hsign (j : Fin n) (hj : j ∈ s) :
      f j = (if j < i then -1 else 1) * |f j| := by
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with hji | hij
    · have hn : f j < 0 := div_neg_of_pos_of_neg (add_pos (apos i) (apos j))
        (sub_neg.mpr (ha hji))
      rw [if_pos hji, abs_of_neg hn]
      ring
    · have hp : 0 < f j := div_pos (add_pos (apos i) (apos j)) (sub_pos.mpr (ha hij))
      rw [if_neg (not_lt_of_ge hij.le), abs_of_pos hp, one_mul]
  have heq : s.filter (· < i) = Finset.Iio i := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨And.right, fun h => ⟨h.ne,h⟩⟩
  have hpow : (∏ j ∈ s, if j < i then (-1:ℝ) else 1) = (-1:ℝ)^i.val := by
    rw [← Finset.prod_filter, Finset.prod_const, heq, Fin.card_Iio]
  have hF : (∏ j ∈ s, f j) = (-1:ℝ)^i.val * (∏ j ∈ s, |f j|) := by
    calc
      _ = ∏ j ∈ s, (if j < i then (-1:ℝ) else 1) * |f j| := Finset.prod_congr rfl hsign
      _ = _ := by rw [Finset.prod_mul_distrib, hpow]
  have habs : 0 < ∏ j ∈ s, |f j| := by
    apply Finset.prod_pos
    intro j hj
    exact abs_pos.mpr (div_ne_zero (add_pos (apos i) (apos j)).ne'
      (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (ha.injective h)))
  unfold residue
  change Even i.val ↔ 0 < 2 * a i * (∏ j ∈ s, f j)
  rw [hF, mul_pos_iff_of_pos_left (mul_pos two_pos (apos i)), mul_pos_iff_of_pos_right habs]
  by_cases h : Even i.val
  · simp [h, h.neg_one_pow]
  · have h' : Odd i.val := Nat.not_even_iff_odd.mp h
    simp [h, h'.neg_one_pow]

end OMA.AllPassGram

namespace OMA.AllPassGram

open Matrix Polynomial
open scoped BigOperators

variable {n : ℕ}

private theorem residue_reindex (a : Fin n → ℝ) (s : Equiv.Perm (Fin n)) (i : Fin n) :
    residue (a ∘ s) i = residue a (s i) := by
  unfold residue
  congr 1
  refine Finset.prod_bij (fun j _ => s j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simpa [Function.Injective.ne_iff s.injective] using hj
  · intro j _ l _ hjl
    exact s.injective hjl
  · intro j hj
    refine ⟨s.symm j, ?_, s.apply_symm_apply j⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    intro h
    exact hj ((s.apply_symm_apply j).symm.trans (congrArg s h))

private theorem stepResponse_reindex (a : Fin n → ℝ) (s : Equiv.Perm (Fin n)) (t : ℝ) :
    stepResponse (a ∘ s) (residue (a ∘ s)) t = stepResponse a (residue a) t := by
  simp only [stepResponse, residue_reindex, Function.comp_apply]
  rw [show (∑ i, residue a (s i) / a (s i) * Real.exp (-a (s i) * t)) =
      ∑ i, residue a i / a i * Real.exp (-a i * t) from
    Equiv.sum_comp s (fun i => residue a i / a i * Real.exp (-a i * t))]

private theorem symmetricHankel_eval_charpoly (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (t x : ℝ) :
    (symmetricHankel a t).charpoly.eval x =
      (diagonal (fun _ : Fin n => x) - hankel a (residue a) t).det := by
  have hcomm (M : Matrix (Fin n) (Fin n) ℝ) :
      diagonal (fun _ => x) * M = M * diagonal (fun _ => x) := by
    ext i j
    simp [diagonal_mul, mul_diagonal, mul_comm]
  have hcommute :
      (diagonal (fun _ : Fin n => x) - symmetricHankel a t) * gramSqrt a =
        gramSqrt a * (diagonal (fun _ : Fin n => x) - hankel a (residue a) t) := by
    rw [sub_mul, mul_sub, hcomm, symmetricHankel_intertwine a apos ha]
  have hdet := congrArg Matrix.det hcommute
  simp only [det_mul] at hdet
  rw [mul_comm ((gramSqrt a).det)] at hdet
  rw [Matrix.eval_charpoly]
  change (diagonal (fun _ : Fin n => x) - symmetricHankel a t).det = _
  exact mul_right_cancel₀ (gramSqrt_det_unit a apos ha).ne_zero hdet

private theorem ordered_rational_rate_bound
    (a : Fin (n+1) → ℝ) (apos : ∀ i, 0 < a i) (haMono : StrictMono a)
    {L : ℝ} (hL : 0 < L) (d : Fin (n+1) → ℕ) (hd : Function.Injective d)
    (ha : ∀ i, a i = (d i : ℝ)/L) (hsgn : ∀ i, Even i.val ↔ 0 < residue a i)
    (t : ℝ) (ht : 0 < t) :
    |stepResponse a (residue a) t| < 1 := by
  classical
  let e (s : ℝ) := (symmetricHankel_isHermitian a s).eigenvalues
  let P (s : ℝ) := (symmetricHankel a s).charpoly
  have hspectral (s : ℝ) (hs : 0 < s) := symmetricHankel_eigenvalues a apos haMono.injective
    hL d hd ha hs
  have he_nonzero (s : ℝ) (hs : 0 < s) (i : Fin (n+1)) : e s i ≠ 0 :=
    abs_pos.mp ((hspectral s hs).1 i).1
  have he_inj (s : ℝ) (hs : 0 < s) : Function.Injective (fun i => |e s i|) := by
    intro i j heq
    apply (hspectral s hs).2
    change (e s i)^2 = (e s j)^2
    simpa only [sq_abs] using congrArg (· ^ (2:ℕ)) heq
  have hP (s : ℝ) : P s ≠ 0 := Matrix.charpoly_monic _ |>.ne_zero
  have hroots (s : ℝ) :
      (P s).roots = Finset.univ.val.map (e s) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      (symmetricHankel_isHermitian a s).roots_charpoly_eq_eigenvalues
  have hroots_eval (s : ℝ) (x : ℝ) :
      (P s).eval x = 0 ↔ ∃ i, e s i = x := by
    change (P s).IsRoot x ↔ _
    rw [← Polynomial.mem_roots (hP s), hroots]
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hx
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact Multiset.mem_map.mpr ⟨i, by simp, hi⟩
  have hsimple (s : ℝ) (hs : 0 < s) (i : Fin (n+1)) :
      (P s).rootMultiplicity (e s i) = 1 := by
    rw [← Polynomial.count_roots, hroots]
    exact Multiset.count_eq_one_of_mem (Finset.univ.nodup.map (fun j k h =>
      he_inj s hs (congrArg abs h))) (Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
  have hcont (x : ℝ) : Continuous (fun s => (P s).eval x) := by
    simp only [P, symmetricHankel_eval_charpoly a apos haMono.injective, hankel]
    fun_prop
  obtain ⟨s, hs, hinit⟩ := alternates_at_large_time (gram a)
    (gram_posDef a apos haMono.injective) a (residue a) haMono
    (residue_ne_zero a apos haMono.injective) hsgn e (fun s _ x => by
      rw [← show (P s).eval x =
        (diagonal (fun _ : Fin (n+1) => x) -
          diagonal (fun i => residue a i * Real.exp (-a i*s)) * gram a).det from
        symmetricHankel_eval_charpoly a apos haMono.injective s x]
      exact hroots_eval s x)
  have halt := alternates_of_continuous_simple_roots P e hcont (fun s _ => hP s)
    (fun s _ => hroots_eval s) hsimple he_nonzero he_inj hs hinit t ht
  have hsum := alternating_sum_lt_one (e t) halt (hspectral t ht).1
  have htrace := twice_trace_hankel a (residue a) apos t
  rw [← symmetricHankel_trace a apos haMono.injective,
    (symmetricHankel_isHermitian a t).trace_eq_sum_eigenvalues] at htrace
  change 2 * (∑ i, e t i) = 1 - stepResponse a (residue a) t at htrace
  exact abs_lt.mpr ⟨by linarith [hsum.2], by linarith [hsum.1]⟩

theorem rational_rate_bound_of_residue_sign
    (hsign : ∀ {n : ℕ} (a : Fin n → ℝ), (∀ i, 0 < a i) → StrictMono a →
      ∀ i, Even i.val ↔ 0 < residue a i)
    (a : Fin n → ℝ) (apos : ∀ i, 0 < a i) (hinj : Function.Injective a)
    {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ) (hd : Function.Injective d)
    (ha : ∀ i, a i = (d i : ℝ) / L) (t : ℝ) (ht : 0 ≤ t) :
    |stepResponse a (residue a) t| ≤ 1 := by
  rcases eq_or_lt_of_le ht with h | ht
  · subst t
    rw [residue_stepResponse_zero a apos hinj, abs_pow]
    simp
  cases n with
  | zero => simp [stepResponse]
  | succ n =>
    let s := Tuple.sort a
    have hmono : StrictMono (a ∘ s) :=
      (Tuple.monotone_sort a).strictMono_of_injective (hinj.comp s.injective)
    rw [← stepResponse_reindex a s t]
    exact (ordered_rational_rate_bound (a ∘ s) (fun i => apos (s i)) hmono hL (d ∘ s)
      (hd.comp s.injective) (fun i => ha (s i)) (hsign _ (fun i => apos (s i)) hmono) t ht).le

end OMA.AllPassGram

theorem OMA.solution : type_of% @OMA.S_mo_507483.main :=
  OMA.JatpilResidue.transfer_rational_rate_bound
    (fun {_} => OMA.AllPassGram.rational_rate_bound_of_residue_sign
      OMA.AllPassGram.residue_sign_of_strictMono)
