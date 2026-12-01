import Mathlib

/-!
# Deterministic blocks for joint ratio equidistribution

For the joint ratio condition in John C's question, see
https://mathoverflow.net/questions/509100.

Given finite pair samples at every target product, alternate each pair for a
block. The proof counts lower-left rectangles and controls every prefix of
the resulting sequence.
-/

namespace OMA.JointBlocks


noncomputable def gridPoint (m j : ℕ) : ℝ := ((j : ℝ) + 1) / ((m : ℝ) + 1)

theorem grid_pos_lt_one {m j : ℕ} (hj : j < m) :
    0 < gridPoint m j ∧ gridPoint m j < 1 := by
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have hcast : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
  unfold gridPoint
  exact ⟨by positivity, (div_lt_iff₀ hden).2 (by linarith)⟩

theorem left_count_close {m : ℕ} {b : ℝ} (_hm : 0 < m) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(((Finset.range m).filter fun j => gridPoint m j < b).card : ℝ) - (m : ℝ) * b| ≤ 1 := by
  let s := (Finset.range m).filter fun j => gridPoint m j < b
  let n := s.card
  let t : ℝ := ((m : ℝ) + 1) * b
  have hden : 0 < (m : ℝ) + 1 := by positivity
  have ht0 : 0 ≤ t := mul_nonneg hden.le hb0
  have ht1 : t ≤ (m : ℝ) + 1 := by
    simpa [t] using mul_le_mul_of_nonneg_left hb1 hden.le
  have hscaled (j : ℕ) : gridPoint m j < b ↔ (j : ℝ) + 1 < t := by
    rw [gridPoint, div_lt_iff₀ hden, mul_comm b]
  have hnm : n ≤ m := by
    have hsubset : s ⊆ Finset.range m := fun _ hj => (Finset.mem_filter.mp hj).1
    simpa [n] using Finset.card_le_card hsubset
  have hlow : (n : ℝ) ≤ t := by
    by_contra! ht
    have hn0 : 0 < n := by
      by_contra! hn
      have hz : n = 0 := by omega
      simp [hz] at ht
      linarith
    have hsubset : s ⊆ Finset.range (n - 1) := by
      intro j hj
      have hjt := (hscaled j).mp (Finset.mem_filter.mp hj).2
      have hjn : j + 1 < n := by
        exact_mod_cast (lt_trans hjt ht)
      exact Finset.mem_range.mpr (by omega)
    have hc : n ≤ n - 1 := by simpa [n] using Finset.card_le_card hsubset
    omega
  have hhigh : t ≤ (n : ℝ) + 1 := by
    by_contra! ht
    have hnm' : n < m := by
      by_contra! hn
      have heq : n = m := by omega
      simp [heq] at ht
      linarith
    have hsubset : Finset.range (n + 1) ⊆ s := by
      intro j hj
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      have hjm : j < m := by omega
      have hjcast : (j : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show j ≤ n by omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hjm, (hscaled j).2 (by linarith)⟩
    have hc : n + 1 ≤ n := by simpa [n] using Finset.card_le_card hsubset
    omega
  change |(n : ℝ) - (m : ℝ) * b| ≤ 1
  rw [abs_le]
  dsimp [t] at hlow hhigh
  constructor <;> linarith

open Filter Finset
open scoped Topology

/-- The number of terms before the stage with `m + 1` grid points. -/
def stageStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageStart m + 2 * (m + 1)^3

theorem stageStart_succ (m : ℕ) : stageStart (m + 1) = stageStart m + 2 * (m + 1)^3 := rfl

private theorem stageStart_strict : StrictMono stageStart := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [stageStart_succ]
  have : 0 < 2 * (m + 1)^3 := by positivity
  omega

private theorem stageStart_ge (m : ℕ) : m ≤ stageStart m := by
  induction m with
  | zero => simp [stageStart]
  | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt (stageStart_strict (Nat.lt_succ_self m)))

private theorem hasStage (n : ℕ) : ∃ m, n < stageStart (m + 1) :=
  ⟨n, lt_of_le_of_lt (stageStart_ge n) (stageStart_strict (Nat.lt_succ_self n))⟩

noncomputable def stage (n : ℕ) : ℕ := by
  classical
  exact Nat.find (hasStage n)

theorem stage_upper (n : ℕ) : n < stageStart (stage n + 1) := by
  classical
  exact Nat.find_spec (hasStage n)

theorem stage_lower (n : ℕ) : stageStart (stage n) ≤ n := by
  classical
  cases h : stage n with
  | zero => simp [stageStart]
  | succ m =>
    have hm : m < stage n := by omega
    have hn : ¬ n < stageStart (m + 1) := Nat.find_min (hasStage n) hm
    simpa [h] using le_of_not_gt hn

theorem stage_eq (n m : ℕ) (hlo : stageStart m ≤ n) (hhi : n < stageStart (m + 1)) :
    stage n = m := by
  have hm : stage n ≤ m := by
    classical
    exact Nat.find_min' (hasStage n) hhi
  by_contra he
  have hlt : stage n + 1 ≤ m := by omega
  exact (not_lt_of_ge ((stageStart_strict.monotone hlt).trans hlo)) (stage_upper n)

theorem sum_rectangle (m w : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (m*w), f i) = ∑ j ∈ range m, ∑ l ∈ range w, f (j*w+l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

theorem sum_parity (m : ℕ) (z₀ z₁ : ℝ) :
    (∑ l ∈ range (2*m), if l % 2 = 0 then z₀ else z₁) = (m : ℝ) * (z₀ + z₁) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    have h₀ : (2*m) % 2 = 0 := by omega
    have h₁ : (2*m+1) % 2 ≠ 0 := by omega
    simp only [h₀, h₁, if_true, if_false, Nat.cast_succ]
    ring

private theorem stageStart_growth (m : ℕ) : (m : ℝ)^4 ≤ 4 * (stageStart m : ℝ) := by
  induction m with
  | zero => simp [stageStart]
  | succ m ih =>
    rw [stageStart_succ]
    push_cast
    nlinarith [sq_nonneg (m : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3,
      Nat.cast_nonneg (α := ℝ) m]

private theorem completed_stages {f : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range (2*(m+1)^3), f (stageStart m+i)) - 2*((m : ℝ)+1)^3*a| ≤ C*((m : ℝ)+1)^2) :
    ∀ m : ℕ, |(∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a| ≤ C*(m : ℝ)^3 := by
  intro m
  induction m with
  | zero => simp [stageStart]
  | succ m ih =>
    rw [stageStart_succ, sum_range_add]
    push_cast
    have hsplit :
        (∑ i ∈ range (stageStart m), f i) + (∑ i ∈ range (2*(m+1)^3), f (stageStart m+i)) -
          ((stageStart m : ℝ) + 2*((m : ℝ)+1)^3)*a =
        ((∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a) +
          ((∑ i ∈ range (2*(m+1)^3), f (stageStart m+i)) - 2*((m : ℝ)+1)^3*a) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add ih (hblock m)).trans ?_)
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hg : (m : ℝ)^3 + ((m : ℝ)+1)^2 ≤ ((m : ℝ)+1)^3 := by nlinarith [sq_nonneg (m : ℝ)]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hg hC

/-- A quadratic count error on each cubic-length stage controls every prefix. -/
theorem prefix_converges {f : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range (2*(m+1)^3), f (stageStart m+i)) - 2*((m : ℝ)+1)^3*a| ≤ C*((m : ℝ)+1)^2) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f i) / (N : ℝ)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (4*(C+16) / ε + 1)
  refine ⟨stageStart M, ?_⟩
  intro N hN
  let m := stage N
  have hlo : stageStart m ≤ N := stage_lower N
  have hhi : N < stageStart (m+1) := stage_upper N
  have hMm : M ≤ m := by
    by_contra! h
    exact (not_lt_of_ge ((stageStart_strict.monotone (show m+1 ≤ M by omega)).trans hN)) hhi
  have hMc : (M : ℝ) ≤ m := by exact_mod_cast hMm
  have hlarge : 0 < 4*(C+16) / ε := by positivity
  have hm : (1 : ℝ) ≤ m := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by
    have hx : (m : ℝ) ≤ N := by exact_mod_cast (stageStart_ge m).trans hlo
    linarith
  have hNm : (m : ℝ)^4 ≤ 4 * (N : ℝ) := by
    have hc : (stageStart m : ℝ) ≤ N := by exact_mod_cast hlo
    linarith [stageStart_growth m]
  let q := N-stageStart m
  have hNsplit : stageStart m+q = N := Nat.add_sub_of_le hlo
  have hq : q ≤ 2*(m+1)^3 := by
    rw [stageStart_succ] at hhi
    omega
  have hqc : (q : ℝ) ≤ 2*((m : ℝ)+1)^3 := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) ≤ q := by positivity
  have hQ1 : (0 : ℝ) ≤ (∑ i ∈ range q, f (stageStart m+i)) := sum_nonneg fun i _ => (hf _).1
  have hQ2 : (∑ i ∈ range q, f (stageStart m+i)) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range q, (1 : ℝ) := sum_le_sum fun i _ => (hf _).2
      _ = (q : ℝ) := by simp
  have hQerr : |(∑ i ∈ range q, f (stageStart m+i)) - (q : ℝ)*a| ≤ (q : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hQ0 ha, mul_nonneg hQ0 (sub_nonneg.mpr ha')]
  have hfull : |(∑ i ∈ range N, f i) - (N : ℝ)*a| ≤ C*(m : ℝ)^3 + (q : ℝ) := by
    rw [← hNsplit, sum_range_add]
    push_cast
    rw [show (∑ i ∈ range (stageStart m), f i) + (∑ i ∈ range q, f (stageStart m+i)) -
        ((stageStart m : ℝ) + q)*a = ((∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a) +
          ((∑ i ∈ range q, f (stageStart m+i)) - (q : ℝ)*a) by ring]
    exact (abs_add_le _ _).trans (add_le_add (completed_stages hC hblock m) hQerr)
  have hsmall : C*(m : ℝ)^3 + (q : ℝ) ≤ (C+16)*(m : ℝ)^3 := by
    have hcube : ((m : ℝ)+1)^3 ≤ (2*(m : ℝ))^3 := by
      gcongr
      linarith
    nlinarith
  have hbound : (C+16)*(m : ℝ)^3 / (N : ℝ) ≤ (4*(C+16)) / (m : ℝ) := by
    apply (div_le_div_iff₀ hN0 hm0).2
    have := mul_le_mul_of_nonneg_left hNm (show 0 ≤ C+16 by positivity)
    nlinarith only [this]
  rw [Real.dist_eq, show (∑ i ∈ range N, f i) / (N : ℝ) - a =
    ((∑ i ∈ range N, f i) - (N : ℝ)*a) / (N : ℝ) by field_simp, abs_div, abs_of_pos hN0]
  calc
    _ ≤ (C+16)*(m : ℝ)^3 / (N : ℝ) := div_le_div_of_nonneg_right (hfull.trans hsmall) hN0.le
    _ ≤ 4*(C+16) / (m : ℝ) := hbound
    _ < ε := by
      apply (div_lt_iff₀ hm0).2
      have hlt : 4*(C+16) / ε < (m : ℝ) := by linarith
      have := (div_lt_iff₀ hε).1 hlt
      nlinarith

noncomputable def hit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem hit_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem hit_and (P Q : Prop) : hit (P ∧ Q) = hit P * hit Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hit, hP, hQ]

private theorem sum_hit (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ range m, hit (P j)) = ((range m).filter P).card := by
  rw [show (((range m).filter P).card : ℝ) = ∑ _ ∈ (range m).filter P, (1 : ℝ) by simp,
    sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : P j <;> simp [hit, h]

/-- Within each row of samples, the product is constant and the combined
fractional-part count of the two coordinates has bounded error. -/
structure PairSamples where
  x : ℕ → ℝ → ℕ → ℝ
  y : ℕ → ℝ → ℕ → ℝ
  error : ℝ
  error_nonneg : 0 ≤ error
  bounds : ∀ (m i : ℕ) (t : ℝ), i < m → 0 < t → t < 1 →
    (2 ≤ x m t i ∧ x m t i ≤ 51) ∧ (2 ≤ y m t i ∧ y m t i ≤ 51)
  product : ∀ (m i : ℕ) (t : ℝ), i < m → 0 < t → t < 1 → x m t i * y m t i = 100+t
  count : ∀ (m : ℕ) (t a : ℝ), 0 < m → 0 < t → t < 1 → 0 ≤ a → a ≤ 1 →
    |(∑ i ∈ range m, (hit (Int.fract (x m t i) < a) + hit (Int.fract (y m t i) < a))) -
      2*(m : ℝ)*a| ≤ error

/-- Empirical counts in rectangles anchored at the origin converge to their area. -/
def jointlyUniformModOne (x y : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ => (∑ i ∈ range N, hit (Int.fract (x i) < a ∧ Int.fract (y i) < b)) /
      (N : ℝ)) atTop (𝓝 (a*b))

private noncomputable def cellValue (s : PairSamples) (m c l : ℕ) : ℝ :=
  let t := gridPoint m (c/m)
  if l % 2 = 0 then s.x m t (c%m) else s.y m t (c%m)

private noncomputable def ratio (s : PairSamples) (n : ℕ) : ℝ :=
  let k := stage n
  let offset := n - stageStart k
  cellValue s (k+1) (offset/(2*(k+1))) offset

private theorem ratio_at_slot (s : PairSamples) (k c l : ℕ)
    (hc : c < (k+1)^2) (hl : l < 2*(k+1)) :
    ratio s (stageStart k+c*(2*(k+1))+l) = cellValue s (k+1) c l := by
  let w := 2*(k+1)
  have hw : 0 < w := by dsimp [w]; positivity
  have hdiff : c*w+l < 2*(k+1)^3 := calc
    c*w+l < c*w+w := Nat.add_lt_add_left hl _
    _ = (c+1)*w := by ring
    _ ≤ (k+1)^2*w := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc)
    _ = 2*(k+1)^3 := by dsimp [w]; ring
  have hstart : stage (stageStart k+c*w+l) = k := by
    apply stage_eq
    · omega
    · rw [stageStart_succ]; omega
  have hoff : stageStart k+c*w+l - stageStart k = c*w+l := by omega
  have hdiv : (c*w+l)/w = c := by
    rw [mul_comm c w, Nat.mul_add_div hw, Nat.div_eq_of_lt hl, add_zero]
  have hmod : (c*w+l)%2 = l%2 := by
    rw [show c*w+l = 2*(c*(k+1))+l by dsimp [w]; ring, Nat.mul_add_mod]
  change ratio s (stageStart k+c*w+l) = _
  unfold ratio
  rw [hstart]
  dsimp only
  rw [hoff, hdiv]
  unfold cellValue
  rw [hmod]

private theorem cell_grid_bound {m c : ℕ} (hm : 0 < m) (hc : c < m^2) :
    0 < gridPoint m (c/m) ∧ gridPoint m (c/m) < 1 := by
  apply grid_pos_lt_one
  exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [pow_two] using hc)

private theorem ratio_bounds (s : PairSamples) (n : ℕ) : 2 ≤ ratio s n ∧ ratio s n ≤ 51 := by
  let k := stage n
  let m := k+1
  let i := n - stageStart k
  let c := i/(2*m)
  let t := gridPoint m (c/m)
  have hlo : stageStart k ≤ n := stage_lower n
  have hi : n < stageStart (k+1) := stage_upper n
  rw [stageStart_succ] at hi
  have hm : 0 < m := by dsimp [m]; omega
  have hw : 0 < 2*m := by positivity
  have hc : c < m^2 := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    rw [show m^2*(2*m) = 2*m^3 by ring]
    dsimp [i,m]
    omega
  have ht := cell_grid_bound hm hc
  have h := s.bounds m (c%m) t (Nat.mod_lt c hm) ht.1 ht.2
  change 2 ≤ cellValue s m c i ∧ cellValue s m c i ≤ 51
  unfold cellValue
  by_cases hp : i % 2 = 0 <;> simp only [hp, if_true, if_false]
  · exact h.1
  · exact h.2

private theorem cell_product (s : PairSamples) {m c l : ℕ} (hm : 0 < m) (hc : c < m^2) :
    cellValue s m c l * cellValue s m c (l+1) = 100+gridPoint m (c/m) := by
  have ht := cell_grid_bound hm hc
  have hp := s.product m (c%m) (gridPoint m (c/m)) (Nat.mod_lt _ hm) ht.1 ht.2
  unfold cellValue
  dsimp only
  by_cases he : l % 2 = 0
  · have hodd : (l+1) % 2 ≠ 0 := by omega
    simpa only [he, hodd, if_true, if_false] using hp
  · have heven : (l+1) % 2 = 0 := by omega
    simpa only [he, heven, if_true, if_false, mul_comm] using hp

private theorem fract_product {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Int.fract (100+t) = t := by
  rw [Int.fract_ofNat_add 100 t]
  exact Int.fract_eq_self.2 ⟨ht0, ht1⟩

private noncomputable def rectangleHit (r : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  hit (Int.fract (r n) < a ∧ Int.fract (r n*r (n+1)) < b)

private noncomputable def idealSlot (s : PairSamples) (m c : ℕ) (a b : ℝ) (l : ℕ) : ℝ :=
  hit (Int.fract (cellValue s m c l) < a ∧ gridPoint m (c/m) < b)

private theorem ideal_slot_agrees (s : PairSamples) (k c l : ℕ) (a b : ℝ)
    (hc : c < (k+1)^2) (hl : l+1 < 2*(k+1)) :
    rectangleHit (ratio s) a b (stageStart k+c*(2*(k+1))+l) = idealSlot s (k+1) c a b l := by
  have hm : 0 < k+1 := by omega
  have ht := cell_grid_bound hm hc
  unfold rectangleHit idealSlot
  rw [add_assoc (stageStart k+c*(2*(k+1))) l 1,
    ratio_at_slot s k c l hc (by omega), ratio_at_slot s k c (l+1) hc hl,
    cell_product s hm hc, fract_product ht.1.le ht.2]

private theorem almost_same_sum {f g : ℕ → ℝ} {w : ℕ} (hw : 0 < w)
    (hf : 0 ≤ f (w-1) ∧ f (w-1) ≤ 1) (hg : 0 ≤ g (w-1) ∧ g (w-1) ≤ 1)
    (h : ∀ l < w-1, f l = g l) :
    |(∑ l ∈ range w, f l) - ∑ l ∈ range w, g l| ≤ 1 := by
  have heq : (∑ l ∈ range (w-1), f l) = ∑ l ∈ range (w-1), g l :=
    sum_congr rfl (fun l hl => h l (mem_range.mp hl))
  rw [show w = (w-1)+1 by omega, sum_range_succ, sum_range_succ, heq]
  have hsub : (∑ l ∈ range (w-1), g l) + f (w-1) -
      ((∑ l ∈ range (w-1), g l) + g (w-1)) = f (w-1)-g (w-1) := by ring
  rw [hsub, abs_le]
  exact ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩

private noncomputable def idealCell (s : PairSamples) (m c : ℕ) (a b : ℝ) : ℝ :=
  let t := gridPoint m (c/m)
  (m : ℝ)*hit (t < b)*(hit (Int.fract (s.x m t (c%m)) < a) +
    hit (Int.fract (s.y m t (c%m)) < a))

private theorem ideal_cell_count (s : PairSamples) (m c : ℕ) (a b : ℝ) :
    (∑ l ∈ range (2*m), idealSlot s m c a b l) = idealCell s m c a b := by
  let t := gridPoint m (c/m)
  let f₀ := hit (Int.fract (s.x m t (c%m)) < a)
  let f₁ := hit (Int.fract (s.y m t (c%m)) < a)
  calc
    _ = ∑ l ∈ range (2*m), if l%2=0 then f₀*hit (t < b) else f₁*hit (t < b) := by
      apply sum_congr rfl
      intro l _
      unfold idealSlot cellValue
      dsimp only
      rw [hit_and]
      split <;> rfl
    _ = _ := by
      rw [sum_parity]
      dsimp only [idealCell, f₀, f₁, t]
      ring

private theorem cell_error (s : PairSamples) (k c : ℕ) (a b : ℝ)
    (hc : c < (k+1)^2) :
    |(∑ l ∈ range (2*(k+1)), rectangleHit (ratio s) a b (stageStart k+c*(2*(k+1))+l)) -
      idealCell s (k+1) c a b| ≤ 1 := by
  rw [← ideal_cell_count]
  exact almost_same_sum (by positivity) (hit_bounds _) (hit_bounds _)
    (fun l hl => ideal_slot_agrees s k c l a b hc (by omega))

private noncomputable def rowCount (s : PairSamples) (m : ℕ) (t a : ℝ) : ℝ :=
  ∑ i ∈ range m, (hit (Int.fract (s.x m t i) < a) + hit (Int.fract (s.y m t i) < a))

private theorem ideal_row_sum (s : PairSamples) {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    (∑ c ∈ range (m^2), idealCell s m c a b) =
      ∑ j ∈ range m, (m : ℝ)*hit (gridPoint m j < b)*rowCount s m (gridPoint m j) a := by
  rw [pow_two, sum_rectangle]
  apply sum_congr rfl
  intro j _
  rw [rowCount, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hdiv : (j*m+i)/m = j := by
    rw [mul_comm j m, Nat.mul_add_div hm, Nat.div_eq_of_lt hi', add_zero]
  have hmod : (j*m+i)%m = i := by
    rw [mul_comm j m, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  simp only [idealCell, hdiv, hmod]

private theorem ideal_stage_error (s : PairSamples) {m : ℕ} (hm : 0 < m)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |(∑ c ∈ range (m^2), idealCell s m c a b) - 2*(m : ℝ)^3*(a*b)| ≤
      (s.error+2)*(m : ℝ)^2 := by
  let F := fun j => (m : ℝ)*hit (gridPoint m j < b)*rowCount s m (gridPoint m j) a
  let G := fun j => (m : ℝ)*hit (gridPoint m j < b)*(2*(m : ℝ)*a)
  let g := ∑ j ∈ range m, hit (gridPoint m j < b)
  have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hrow (j : ℕ) (hj : j < m) : |F j-G j| ≤ (m : ℝ)*s.error := by
    have ht := grid_pos_lt_one hj
    have hcount := s.count m (gridPoint m j) a hm ht.1 ht.2 ha ha'
    have hhit := hit_bounds (gridPoint m j < b)
    change |(m : ℝ)*hit (gridPoint m j < b)*rowCount s m (gridPoint m j) a -
      (m : ℝ)*hit (gridPoint m j < b)*(2*(m : ℝ)*a)| ≤ (m : ℝ)*s.error
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hmR hhit.1)]
    exact (mul_le_mul_of_nonneg_left hcount (mul_nonneg hmR hhit.1)).trans (by
      calc
        _ = ((m : ℝ)*s.error)*hit (gridPoint m j < b) := by ring
        _ ≤ ((m : ℝ)*s.error)*1 := mul_le_mul_of_nonneg_left hhit.2 (mul_nonneg hmR s.error_nonneg)
        _ = _ := mul_one _)
  have hdiff : |(∑ j ∈ range m, F j) - ∑ j ∈ range m, G j| ≤ s.error*(m : ℝ)^2 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ range m, |F j-G j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range m, (m : ℝ)*s.error := by
        apply sum_le_sum
        intro j hj
        exact hrow j (mem_range.mp hj)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hg : |g-(m : ℝ)*b| ≤ 1 := by
    dsimp [g]
    rw [sum_hit]
    exact left_count_close hm hb hb'
  have hG : (∑ j ∈ range m, G j) = (2*(m : ℝ)^2*a)*g := by
    dsimp [g]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [G]
    ring
  have hGerr : |(∑ j ∈ range m, G j) - 2*(m : ℝ)^3*(a*b)| ≤ 2*(m : ℝ)^2 := by
    rw [hG, show (2*(m : ℝ)^2*a)*g - 2*(m : ℝ)^3*(a*b) =
        (2*(m : ℝ)^2*a)*(g-(m : ℝ)*b) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(m : ℝ)^2*a)]
    calc
      _ ≤ (2*(m : ℝ)^2*a)*1 := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (2*(m : ℝ)^2)*1 := by
        rw [mul_one, ← mul_one (2*(m : ℝ)^2)]
        exact mul_le_mul_of_nonneg_left ha' (by positivity)
      _ = _ := mul_one _
  rw [ideal_row_sum s hm]
  change |(∑ j ∈ range m, F j) - 2*(m : ℝ)^3*(a*b)| ≤ (s.error+2)*(m : ℝ)^2
  rw [show (∑ j ∈ range m, F j) - 2*(m : ℝ)^3*(a*b) =
    ((∑ j ∈ range m, F j) - ∑ j ∈ range m, G j) +
      ((∑ j ∈ range m, G j) - 2*(m : ℝ)^3*(a*b)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hdiff hGerr).trans_eq (by ring))

private theorem rectangle_stage_error (s : PairSamples) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (k : ℕ) :
    |(∑ i ∈ range (2*(k+1)^3), rectangleHit (ratio s) a b (stageStart k+i)) -
      2*((k : ℝ)+1)^3*(a*b)| ≤ (s.error+3)*((k : ℝ)+1)^2 := by
  let m := k+1
  let F := fun c => ∑ l ∈ range (2*m),
    rectangleHit (ratio s) a b (stageStart k + c*(2*m)+l)
  let G := fun c => idealCell s m c a b
  have hm : 0 < m := by dsimp [m]; omega
  have hdiff : |(∑ c ∈ range (m^2), F c) - ∑ c ∈ range (m^2), G c| ≤ (m : ℝ)^2 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ c ∈ range (m^2), |F c-G c| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range (m^2), (1 : ℝ) := by
        apply sum_le_sum
        intro c hc
        have h := mem_range.mp hc
        exact cell_error s k c a b h
      _ = _ := by simp
  have hG := ideal_stage_error s hm ha ha' hb hb'
  rw [show 2*(k+1)^3 = m^2*(2*m) by dsimp [m]; ring, sum_rectangle]
  simp only [← add_assoc, ← Nat.cast_succ k]
  change |(∑ c ∈ range (m^2), F c) - 2*(m : ℝ)^3*(a*b)| ≤ (s.error+3)*(m : ℝ)^2
  rw [show (∑ c ∈ range (m^2), F c) - 2*(m : ℝ)^3*(a*b) =
    ((∑ c ∈ range (m^2), F c) - ∑ c ∈ range (m^2), G c) +
      ((∑ c ∈ range (m^2), G c) - 2*(m : ℝ)^3*(a*b)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hdiff hG).trans_eq (by ring))

/-- Finite conditional pair samples give deterministic bounded real ratios with
jointly uniform one-step and two-step fractional parts. -/
theorem exists_jointlyUniform (s : PairSamples) :
    ∃ r : ℕ → ℝ, (∀ n, 2 ≤ r n ∧ r n ≤ 51) ∧
      jointlyUniformModOne r (fun n => r n*r (n+1)) := by
  refine ⟨ratio s, ratio_bounds s, ?_⟩
  intro a b ha ha' hb hb'
  have hab : a*b ≤ 1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha' hb
      _ ≤ 1 := by simpa using hb'
  exact prefix_converges (by linarith [s.error_nonneg]) (fun _ => hit_bounds _)
    (mul_nonneg ha hb) hab (rectangle_stage_error s ha ha' hb hb')

end OMA.JointBlocks

#print axioms OMA.JointBlocks.exists_jointlyUniform
