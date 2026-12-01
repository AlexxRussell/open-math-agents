import Mathlib

/-!
# A bounded positive sequence with equidistributed fractional parts

Source: Chris Sanders, https://mathoverflow.net/questions/510512 (CC BY-SA 4.0).

An earlier positive construction using odd repetition counts was published by max-otc
on 29 November 2026 at https://github.com/lefttosolve2/open-math-agents/pull/90511.

The question asks for a deterministic bounded positive real sequence whose terms and whose
successive pairwise products both have uniformly distributed fractional parts. `uniformModOne`
uses convergence of the empirical proportion of fractional parts below each threshold in `[0, 1]`.
-/

namespace OMA.S_mo_510512

open Filter
open scoped Topology

/-- The proportion of fractional parts below `a` tends to `a` for each threshold in `[0, 1]`. -/
noncomputable def uniformModOne (s : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    Tendsto (fun N : ℕ =>
      ((∑ i ∈ Finset.range N, if Int.fract (s i) < a then 1 else 0) : ℝ) / N)
      atTop (𝓝 a)

/-- The positive sequence assertion in MathOverflow 510512. -/
def Claim : Prop := ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
    (∃ B : ℝ, ∀ n, r n ≤ B) ∧
    uniformModOne r ∧ uniformModOne (fun n => r n * r (n + 1))

end OMA.S_mo_510512

namespace OMA.PositiveEquidCell

noncomputable def low (t : ℝ) : ℝ := 1 - Real.sqrt (1 - t)

private theorem sqrt_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Real.sqrt (1 - t) ∧ Real.sqrt (1 - t) < 1 := by
  have hpos : 0 < 1 - t := by linarith
  have hroot := Real.sqrt_pos.2 hpos
  have hsquare := Real.sq_sqrt hpos.le
  exact ⟨hroot, by nlinarith⟩

theorem low_pos_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < low t ∧ low t < 1 := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht0 ht1
  constructor <;> unfold low <;> linarith

theorem low_pos_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < low t ∧ low t < 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  exact ⟨h0, by linarith⟩

theorem high_pos_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 2 - low t ∧ 2 - low t < 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  constructor <;> linarith

theorem fract_t {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Int.fract t = t :=
  Int.fract_eq_self.2 ⟨ht0.le, ht1⟩

theorem fract_low_lt {t a : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Int.fract (low t) < a ↔ t < 2 * a - a ^ 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  have hr := (sqrt_bounds ht0 ht1).1
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  rw [fract_t h0 h1]
  have hnon : 0 ≤ 1-a := by linarith
  have e : 1-a < Real.sqrt (1-t) ↔ (1-a)^2 < Real.sqrt (1-t)^2 :=
    (sq_lt_sq₀ hnon hr.le).symm
  unfold low
  constructor
  · intro h
    have := e.mp (by linarith)
    nlinarith
  · intro h
    have := e.mpr (by nlinarith)
    linarith

theorem fract_high_lt {t a : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) : Int.fract (2 - low t) < a ↔ 1 - a ^ 2 < t := by
  obtain ⟨hr, hr1⟩ := sqrt_bounds ht0 ht1
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  have hrep : 2 - low t = Real.sqrt (1-t) + 1 := by unfold low; ring
  rw [hrep, Int.fract_add_one, fract_t hr hr1]
  rw [← sq_lt_sq₀ hr.le ha0, hs]
  constructor <;> intro h <;> linarith

theorem product {t : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) :
    low t * (2 - low t) = t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  unfold low
  nlinarith

end OMA.PositiveEquidCell

namespace OMA.PositiveEquidGrid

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

private theorem grid_reflect {m j : ℕ} (hj : j < m) :
    gridPoint m (m - 1 - j) = 1 - gridPoint m j := by
  have hsumNat : (m - 1 - j) + 1 + (j + 1) = m + 1 := by omega
  have hsum : ((m - 1 - j : ℕ) : ℝ) + 1 + ((j : ℝ) + 1) = (m : ℝ) + 1 := by
    exact_mod_cast hsumNat
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold gridPoint
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div, hsum, div_self hden]

theorem right_count_close {m : ℕ} {b : ℝ} (hm : 0 < m) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(((Finset.range m).filter fun j => 1 - b < gridPoint m j).card : ℝ) - (m : ℝ) * b| ≤ 1 := by
  have hcard :
      ((Finset.range m).filter fun j => 1 - b < gridPoint m j).card =
        ((Finset.range m).filter fun j => gridPoint m j < b).card := by
    refine Finset.card_nbij' (fun j => m - 1 - j) (fun j => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, hjb⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hjr
      have hr : m - 1 - j < m := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr, by rw [grid_reflect hjm]; linarith⟩
    · intro j hj
      obtain ⟨hjr, hjb⟩ := Finset.mem_filter.mp hj
      have hjm := Finset.mem_range.mp hjr
      have hr : m - 1 - j < m := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hr, by rw [grid_reflect hjm]; linarith⟩
    · intro j hj
      have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp
      omega
    · intro j hj
      have hjm := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp
      omega
  rw [hcard]
  exact left_count_close hm hb0 hb1

end OMA.PositiveEquidGrid

namespace OMA.PositiveEquidStage

open Filter Finset
open scoped Topology

/-- The number of terms before the stage with `m + 1` grid points. -/
def stageStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => stageStart m + 2 * (m + 1)^2

theorem stageStart_succ (m : ℕ) : stageStart (m + 1) = stageStart m + 2 * (m + 1)^2 := rfl

private theorem stageStart_strict : StrictMono stageStart := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [stageStart_succ]
  have : 0 < 2 * (m + 1)^2 := by positivity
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

private theorem stageStart_growth (m : ℕ) : (m : ℝ)^3 ≤ 3 * (stageStart m : ℝ) := by
  induction m with
  | zero => simp [stageStart]
  | succ m ih =>
    rw [stageStart_succ]
    push_cast
    nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

private theorem completed_stages {f : ℕ → ℝ} {a : ℝ}
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range (2*(m+1)^2), f (stageStart m + i)) - 2*((m : ℝ)+1)^2*a| ≤ 3*((m : ℝ)+1)) :
    ∀ m : ℕ, |(∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a| ≤ 3*(m : ℝ)^2 := by
  intro m
  induction m with
  | zero => simp [stageStart]
  | succ m ih =>
    rw [stageStart_succ, sum_range_add]
    push_cast
    have hsplit :
        (∑ i ∈ range (stageStart m), f i) + (∑ i ∈ range (2*(m+1)^2), f (stageStart m + i)) -
          ((stageStart m : ℝ) + 2*((m : ℝ)+1)^2)*a =
        ((∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a) +
          ((∑ i ∈ range (2*(m+1)^2), f (stageStart m + i)) - 2*((m : ℝ)+1)^2*a) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have := hblock m
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem prefix_converges {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range (2*(m+1)^2), f (stageStart m + i)) - 2*((m : ℝ)+1)^2*a| ≤ 3*((m : ℝ)+1)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f i) / (N : ℝ)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (33 / ε + 1)
  refine ⟨stageStart M, ?_⟩
  intro N hN
  let m := stage N
  have hlo : stageStart m ≤ N := stage_lower N
  have hhi : N < stageStart (m + 1) := stage_upper N
  have hMm : M ≤ m := by
    by_contra! h
    exact (not_lt_of_ge ((stageStart_strict.monotone (show m + 1 ≤ M by omega)).trans hN)) hhi
  have hMc : (M : ℝ) ≤ m := by exact_mod_cast hMm
  have h33 : 0 < 33 / ε := by positivity
  have hm : (1 : ℝ) ≤ m := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by
    have hx : (m : ℝ) ≤ N := by exact_mod_cast (stageStart_ge m).trans hlo
    linarith
  have hNm : (m : ℝ)^3 ≤ 3 * (N : ℝ) := by
    have hc : (stageStart m : ℝ) ≤ N := by exact_mod_cast hlo
    linarith [stageStart_growth m]
  let q := N - stageStart m
  have hNsplit : stageStart m + q = N := Nat.add_sub_of_le hlo
  have hq : q ≤ 2 * (m+1)^2 := by
    rw [stageStart_succ] at hhi
    omega
  have hqc : (q : ℝ) ≤ 2 * ((m : ℝ)+1)^2 := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) ≤ q := by positivity
  have hQ1 : (0 : ℝ) ≤ (∑ i ∈ range q, f (stageStart m + i)) := sum_nonneg fun i _ => (hf _).1
  have hQ2 : (∑ i ∈ range q, f (stageStart m + i)) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range q, (1 : ℝ) := sum_le_sum fun i _ => (hf _).2
      _ = (q : ℝ) := by simp
  have hQerr : |(∑ i ∈ range q, f (stageStart m + i)) - (q : ℝ)*a| ≤ (q : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hQ0 ha, mul_nonneg hQ0 (sub_nonneg.mpr ha')]
  have hfull : |(∑ i ∈ range N, f i) - (N : ℝ)*a| ≤ 3*(m : ℝ)^2 + (q : ℝ) := by
    rw [← hNsplit, sum_range_add]
    push_cast
    rw [show (∑ i ∈ range (stageStart m), f i) + (∑ i ∈ range q, f (stageStart m + i)) -
        ((stageStart m : ℝ) + q)*a = ((∑ i ∈ range (stageStart m), f i) - (stageStart m : ℝ)*a) +
          ((∑ i ∈ range q, f (stageStart m + i)) - (q : ℝ)*a) by ring]
    exact (abs_add_le _ _).trans (add_le_add (completed_stages hblock m) hQerr)
  have hsmall : 3*(m : ℝ)^2 + (q : ℝ) ≤ 11*(m : ℝ)^2 := by
    have hsquare : ((m : ℝ)+1)^2 ≤ (2*(m : ℝ))^2 := by
      gcongr
      linarith
    nlinarith
  have hbound : 11*(m : ℝ)^2 / (N : ℝ) ≤ 33 / (m : ℝ) := by
    apply (div_le_div_iff₀ hN0 hm0).2
    nlinarith
  rw [Real.dist_eq, show (∑ i ∈ range N, f i) / (N : ℝ) - a =
    ((∑ i ∈ range N, f i) - (N : ℝ)*a) / (N : ℝ) by field_simp, abs_div, abs_of_pos hN0]
  calc
    _ ≤ 11*(m : ℝ)^2 / (N : ℝ) := div_le_div_of_nonneg_right (hfull.trans hsmall) hN0.le
    _ ≤ 33 / (m : ℝ) := hbound
    _ < ε := by
      apply (div_lt_iff₀ hm0).2
      have hlt : 33 / ε < (m : ℝ) := by linarith
      have := (div_lt_iff₀ hε).1 hlt
      nlinarith

end OMA.PositiveEquidStage

namespace OMA.PositiveEquidProof

open Finset OMA.PositiveEquidStage OMA.PositiveEquidGrid

private noncomputable def ratio (n : ℕ) : ℝ :=
  let k := stage n
  let i := n - stageStart k
  let t := gridPoint (k+1) (i / (2*(k+1)))
  if i % 2 = 0 then OMA.PositiveEquidCell.low t else 2 - OMA.PositiveEquidCell.low t

private theorem ratio_at_slot (k j l : ℕ) (hj : j < k+1) (hl : l < 2*(k+1)) :
    ratio (stageStart k+j*(2*(k+1))+l) =
      if l % 2 = 0 then OMA.PositiveEquidCell.low (gridPoint (k+1) j)
      else 2 - OMA.PositiveEquidCell.low (gridPoint (k+1) j) := by
  let w := 2*(k+1)
  have hw : 0 < w := by dsimp [w]; positivity
  have hdiff : j*w+l < 2*(k+1)^2 := calc
    j*w+l < j*w+w := Nat.add_lt_add_left hl _
    _ = (j+1)*w := by ring
    _ ≤ (k+1)*w := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    _ = 2*(k+1)^2 := by dsimp [w]; ring
  have hstart : stage (stageStart k+j*w+l) = k := by
    apply stage_eq
    · omega
    · rw [stageStart_succ]; omega
  have hoff : stageStart k+j*w+l - stageStart k = j*w+l := by omega
  have hdiv : (j*w+l)/w = j := by
    rw [mul_comm j w, Nat.mul_add_div hw, Nat.div_eq_of_lt hl, add_zero]
  have hmod : (j*w+l)%2 = l%2 := by
    rw [show j*w+l = 2*(j*(k+1))+l by dsimp [w]; ring, Nat.mul_add_mod]
  change ratio (stageStart k+j*w+l) = _
  unfold ratio
  rw [hstart]
  dsimp only
  rw [hoff, hdiv, hmod]

private theorem ratio_bounds (n : ℕ) : 0 < ratio n ∧ ratio n < 2 := by
  let k := stage n
  let i := n - stageStart k
  let t := gridPoint (k+1) (i/(2*(k+1)))
  have hlo : stageStart k ≤ n := stage_lower n
  have hk : n < stageStart (k+1) := stage_upper n
  rw [stageStart_succ] at hk
  have hwidth : 0 < 2*(k+1) := by positivity
  have hj : i/(2*(k+1)) < k+1 := by
    apply (Nat.div_lt_iff_lt_mul hwidth).2
    rw [show (k+1)*(2*(k+1)) = 2*(k+1)^2 by ring]
    dsimp [i]; omega
  have ht := grid_pos_lt_one hj
  change (0 < (if i%2=0 then OMA.PositiveEquidCell.low t else 2 - OMA.PositiveEquidCell.low t)) ∧
    (if i%2=0 then OMA.PositiveEquidCell.low t else 2 - OMA.PositiveEquidCell.low t) < 2
  by_cases hp : i % 2 = 0
  · simpa only [hp, if_true] using OMA.PositiveEquidCell.low_pos_lt ht.1 ht.2
  · simpa only [hp, if_false] using OMA.PositiveEquidCell.high_pos_lt ht.1 ht.2

private def indicator (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private theorem indicator_bounds (p : Prop) [Decidable p] : 0 ≤ indicator p ∧ indicator p ≤ 1 := by
  unfold indicator
  split <;> norm_num

private theorem indicator_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    indicator p = indicator q := by
  by_cases hp : p
  · simp [indicator, hp, h.mp hp]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [indicator, hp, hq]

private theorem sum_indicator (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ j ∈ range m, indicator (p j)) = ((range m).filter p).card := by
  rw [show (((range m).filter p).card : ℝ) = ∑ _ ∈ (range m).filter p, (1 : ℝ) by simp,
    sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : p j <;> simp [indicator, h]

private theorem term_cell_count (k j : ℕ) (a : ℝ) (hj : j < k+1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ l ∈ range (2*(k+1)), indicator
      (Int.fract (ratio (stageStart k+j*(2*(k+1))+l)) < a)) =
      ((k : ℝ)+1)*(indicator (gridPoint (k+1) j < 2*a-a^2) +
        indicator (1-a^2 < gridPoint (k+1) j)) := by
  let t := gridPoint (k+1) j
  have ht := grid_pos_lt_one hj
  rw [← Nat.cast_succ k, ← sum_parity (k+1)]
  apply sum_congr rfl
  intro l hl
  rw [ratio_at_slot k j l hj (mem_range.mp hl)]
  change indicator (Int.fract (if l%2=0 then OMA.PositiveEquidCell.low t else
      2-OMA.PositiveEquidCell.low t) < a) = _
  split_ifs with he
  · exact indicator_congr (OMA.PositiveEquidCell.fract_low_lt ht.1 ht.2 ha ha')
  · exact indicator_congr (OMA.PositiveEquidCell.fract_high_lt ht.1 ht.2 ha ha')

private theorem term_stage_error (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    |(∑ i ∈ range (2*(k+1)^2), indicator (Int.fract (ratio (stageStart k+i)) < a)) -
      2*((k : ℝ)+1)^2*a| ≤ 3*((k : ℝ)+1) := by
  let m := k+1
  let c₀ := 2*a-a^2
  let c₁ := a^2
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hc₀ : 0 ≤ c₀ ∧ c₀ ≤ 1 := by
    constructor
    · dsimp [c₀]; nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
    · dsimp [c₀]; nlinarith [sq_nonneg (1-a)]
  have hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 1 := by
    constructor
    · exact sq_nonneg _
    · dsimp [c₁]; nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  let A := ∑ j ∈ range m, indicator (gridPoint m j < c₀)
  let B := ∑ j ∈ range m, indicator (1-c₁ < gridPoint m j)
  have hA : |A-(m : ℝ)*c₀| ≤ 1 := by
    dsimp [A]
    rw [sum_indicator]
    exact left_count_close hm hc₀.1 hc₀.2
  have hB : |B-(m : ℝ)*c₁| ≤ 1 := by
    dsimp [B]
    rw [sum_indicator]
    exact right_count_close hm hc₁.1 hc₁.2
  rw [show 2*(k+1)^2 = m*(2*m) by dsimp [m]; ring, sum_rectangle]
  have hs : (∑ j ∈ range m, ∑ l ∈ range (2*m), indicator
      (Int.fract (ratio (stageStart k+(j*(2*m)+l))) < a)) = (m : ℝ)*(A+B) := by
    calc
      _ = ∑ j ∈ range m, (m : ℝ)*(indicator (gridPoint m j < c₀) +
          indicator (1-c₁ < gridPoint m j)) := by
        apply sum_congr rfl
        intro j hj
        simp only [← add_assoc]
        simpa only [m, c₀, c₁, Nat.cast_succ] using term_cell_count k j a (mem_range.mp hj) ha ha'
      _ = _ := by rw [← mul_sum, sum_add_distrib]
  have hmc : (m : ℝ) = (k : ℝ)+1 := by simp [m]
  rw [hs, ← hmc]
  change |(m : ℝ)*(A+B) - 2*(m : ℝ)^2*a| ≤ 3*(m : ℝ)
  rw [show (m : ℝ)*(A+B)-2*(m : ℝ)^2*a =
    (m : ℝ)*((A-(m : ℝ)*c₀)+(B-(m : ℝ)*c₁)) by dsimp [c₀, c₁]; ring,
    abs_mul, abs_of_nonneg hmR]
  have hab := (abs_add_le (A-(m : ℝ)*c₀) (B-(m : ℝ)*c₁)).trans (add_le_add hA hB)
  have hmul := mul_le_mul_of_nonneg_left hab hmR
  linarith

private theorem product_at_slot (k j l : ℕ) (hj : j < k+1) (hl : l+1 < 2*(k+1)) :
    ratio (stageStart k+j*(2*(k+1))+l) *
      ratio (stageStart k+j*(2*(k+1))+l+1) = gridPoint (k+1) j := by
  rw [add_assoc (stageStart k+j*(2*(k+1))) l 1,
    ratio_at_slot k j l hj (by omega), ratio_at_slot k j (l+1) hj hl]
  let t := gridPoint (k+1) j
  have ht := grid_pos_lt_one hj
  by_cases he : l % 2 = 0
  · have hne : (l+1)%2 ≠ 0 := by omega
    simp only [he, hne, if_true, if_false]
    exact OMA.PositiveEquidCell.product ht.1 ht.2
  · have he' : (l+1)%2 = 0 := by omega
    simp only [he, he', if_true, if_false]
    rw [mul_comm]
    exact OMA.PositiveEquidCell.product ht.1 ht.2

private theorem product_cell_error (k j : ℕ) (a : ℝ) (hj : j < k+1) :
    |(∑ l ∈ range (2*(k+1)), indicator (Int.fract
      (ratio (stageStart k+j*(2*(k+1))+l) * ratio (stageStart k+j*(2*(k+1))+l+1)) < a)) -
      2*((k : ℝ)+1)*indicator (gridPoint (k+1) j < a)| ≤ 1 := by
  let w := 2*(k+1)
  have hw : 0 < w := by dsimp [w]; positivity
  let f := fun l => indicator (Int.fract
      (ratio (stageStart k+j*w+l) * ratio (stageStart k+j*w+l+1)) < a)
  let g := indicator (gridPoint (k+1) j < a)
  have hwR : (w : ℝ) = 2*((k : ℝ)+1) := by dsimp [w]; push_cast; ring
  change |(∑ l ∈ range w, f l) - 2*((k : ℝ)+1)*g| ≤ 1
  rw [← hwR, show w = (w-1)+1 by omega, sum_range_succ]
  have hfg : (∑ l ∈ range (w-1), f l) = ((w-1 : ℕ) : ℝ)*g := by
    calc
      _ = ∑ _ ∈ range (w-1), g := by
        apply sum_congr rfl
        intro l hl
        have hlt : l+1 < w := by have := mem_range.mp hl; omega
        have ht := grid_pos_lt_one hj
        simp only [f, g, w]
        rw [product_at_slot k j l hj hlt, OMA.PositiveEquidCell.fract_t ht.1 ht.2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hfg, Nat.cast_add, Nat.cast_one]
  rw [show ((w-1 : ℕ) : ℝ)*g+f (w-1)-(((w-1 : ℕ) : ℝ)+1)*g = f (w-1)-g by ring,
    abs_le]
  have hf := indicator_bounds (Int.fract
      (ratio (stageStart k+j*w+(w-1)) * ratio (stageStart k+j*w+(w-1)+1)) < a)
  have hg := indicator_bounds (gridPoint (k+1) j < a)
  exact ⟨by dsimp only [f,g]; linarith [hf.1, hg.2], by dsimp only [f,g]; linarith [hf.2, hg.1]⟩

private theorem product_stage_error (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    |(∑ i ∈ range (2*(k+1)^2), indicator
      (Int.fract (ratio (stageStart k+i) * ratio (stageStart k+i+1)) < a)) -
      2*((k : ℝ)+1)^2*a| ≤ 3*((k : ℝ)+1) := by
  let m := k+1
  let C := ∑ j ∈ range m, indicator (gridPoint m j < a)
  let f := fun j => ∑ l ∈ range (2*m), indicator
      (Int.fract (ratio (stageStart k+j*(2*m)+l) * ratio (stageStart k+j*(2*m)+l+1)) < a)
  let g := fun j => (2*(m : ℝ))*indicator (gridPoint m j < a)
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hC : |C-(m : ℝ)*a| ≤ 1 := by
    dsimp [C]
    rw [sum_indicator]
    exact left_count_close hm ha ha'
  rw [show 2*(k+1)^2 = m*(2*m) by dsimp [m]; ring, sum_rectangle]
  simp only [← add_assoc]
  have hmc : (m : ℝ) = (k : ℝ)+1 := by simp [m]
  rw [← hmc]
  change |(∑ j ∈ range m, f j)-2*(m : ℝ)^2*a| ≤ 3*(m : ℝ)
  have hG : (∑ j ∈ range m, g j) = 2*(m : ℝ)*C := by dsimp [g,C]; rw [mul_sum]
  have hdiff : |(∑ j ∈ range m, f j) - 2*(m : ℝ)*C| ≤ (m : ℝ) := by
    rw [← hG, ← sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ range m, |f j-g j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range m, (1 : ℝ) := by
        apply sum_le_sum
        intro j hj
        simpa only [m, f, g, Nat.cast_succ] using product_cell_error k j a (mem_range.mp hj)
      _ = _ := by simp
  have hrest : |2*(m : ℝ)*C - 2*(m : ℝ)^2*a| ≤ 2*(m : ℝ) := by
    rw [show 2*(m : ℝ)*C - 2*(m : ℝ)^2*a = (2*(m : ℝ))*(C-(m : ℝ)*a) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(m : ℝ))]
    simpa using mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2*(m : ℝ))
  rw [show (∑ j ∈ range m, f j) - 2*(m : ℝ)^2*a =
      ((∑ j ∈ range m, f j) - 2*(m : ℝ)*C) + (2*(m : ℝ)*C - 2*(m : ℝ)^2*a) by ring]
  have := (abs_add_le _ _).trans (add_le_add hdiff hrest)
  linarith

theorem solution : OMA.S_mo_510512.Claim := by
  refine ⟨ratio, fun n => (ratio_bounds n).1, ⟨2, fun n => (ratio_bounds n).2.le⟩, ?_, ?_⟩
  · intro a ha ha'
    exact prefix_converges (fun n => indicator_bounds _) ha ha' (term_stage_error a ha ha')
  · intro a ha ha'
    exact prefix_converges (fun n => indicator_bounds _) ha ha' (product_stage_error a ha ha')

end OMA.PositiveEquidProof

theorem OMA.solution : OMA.S_mo_510512.Claim := OMA.PositiveEquidProof.solution

#print axioms OMA.solution
