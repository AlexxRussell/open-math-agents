import Mathlib

/-!
# A deterministic counterexample to joint nonperiodicity

John C's question and conjecture are at https://mathoverflow.net/questions/509100.

This file proves the conjecture false through a finite shifted-grid construction,
greedy control of rectangle counts, and rounding to positive integers that are
periodic modulo every positive integer. The ratio sequence has jointly
equidistributed fractional parts for the one-step and two-step ratios.
-/

namespace OMA.JointBlocks

open Filter Finset
open scoped Topology

/-- The real-valued indicator of a proposition. -/
noncomputable def hit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

/-- Empirical counts in rectangles anchored at the origin converge to their area. -/
def jointlyUniformModOne (x y : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ => (∑ i ∈ range N, hit (Int.fract (x i) < a ∧ Int.fract (y i) < b)) /
      (N : ℝ)) atTop (𝓝 (a*b))

end OMA.JointBlocks

/-!
# Shifted-grid counts for one bounded ratio transition

A shift of the grid modulo one has exactly the expected number of points
below a grid threshold. In a ratio transition, either the fractional part
of the new ratio or that of the product can be counted this way while
holding the other discrete choice fixed.
-/

namespace OMA.ShiftedGrid

open Finset

private theorem shifted_fract {m : ℕ} (hm : 0 < m) (c : ℝ) (j : ℕ) :
    Int.fract (c + (j : ℝ)/m) =
      ((((⌊(m : ℝ)*c⌋ + (j : ℤ)) % (m : ℤ) : ℤ) : ℝ) + Int.fract ((m : ℝ)*c))/(m : ℝ) := by
  let a : ℤ := ⌊(m : ℝ)*c⌋
  let q : ℤ := (a+(j : ℤ))/(m : ℤ)
  let r : ℤ := (a+(j : ℤ))%(m : ℤ)
  let d : ℝ := Int.fract ((m : ℝ)*c)
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hmZ.ne'
  have hrm : r < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  have hr0R : 0 ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr1 : (r : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (show r+1 ≤ (m : ℤ) by omega)
  have hd0 : 0 ≤ d := Int.fract_nonneg _
  have hd1 : d < 1 := Int.fract_lt_one _
  have hsplit : (m : ℤ)*q+r = a+(j : ℤ) := by
    dsimp [q,r]
    linarith [Int.emod_add_mul_ediv (a+(j : ℤ)) m]
  have hsplitR : (m : ℝ)*(q : ℝ)+(r : ℝ) = (a : ℝ)+(j : ℝ) := by exact_mod_cast hsplit
  have hc : d + (a : ℝ) = (m : ℝ)*c := Int.fract_add_floor _
  have hrep : c+(j : ℝ)/m = (q : ℝ)+((r : ℝ)+d)/m := by
    field_simp [hmR.ne']
    nlinarith only [hc,hsplitR]
  rw [hrep, Int.fract_intCast_add]
  exact Int.fract_eq_self.2 ⟨div_nonneg (add_nonneg hr0R hd0) hmR.le,
    (div_lt_iff₀ hmR).2 (by linarith)⟩

private def rotateIndex (m : ℕ) (a : ℤ) (j : ℕ) : ℕ :=
  ((a+(j : ℤ))%(m : ℤ)).toNat

private theorem rotateIndex_cast {m : ℕ} (hm : 0 < m) (a : ℤ) (j : ℕ) :
    ((rotateIndex m a j : ℕ) : ℤ) = (a+(j : ℤ))%(m : ℤ) := by
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')

private theorem rotateIndex_lt {m : ℕ} (hm : 0 < m) (a : ℤ) (j : ℕ) :
    rotateIndex m a j < m := by
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have he := Int.emod_lt_of_pos (a+(j : ℤ)) hmZ
  rw [← rotateIndex_cast hm] at he
  exact_mod_cast he

private theorem rotateIndex_inverse {m j : ℕ} (hm : 0 < m) (hj : j < m) (a : ℤ) :
    rotateIndex m (-a) (rotateIndex m a j) = j := by
  apply Nat.cast_injective (R := ℤ)
  rw [rotateIndex_cast hm, rotateIndex_cast hm]
  have h : 0 ≤ (j : ℤ) := by positivity
  have hjZ : (j : ℤ) < (m : ℤ) := by exact_mod_cast hj
  calc
    (-a+((a+(j : ℤ))%(m : ℤ)))%(m : ℤ) = (-a+(a+(j : ℤ)))%(m : ℤ) := by
      conv_rhs => rw [Int.add_emod]
      rw [Int.add_emod,Int.emod_emod]
    _ = (j : ℤ)%(m : ℤ) := by congr 1; ring
    _ = (j : ℤ) := Int.emod_eq_of_lt h hjZ

private theorem grid_hit_iff {m : ℕ} (hm : 0 < m) (c : ℝ) (j k : ℕ) :
    Int.fract (c+(j : ℝ)/m) < (k : ℝ)/m ↔ rotateIndex m ⌊(m : ℝ)*c⌋ j < k := by
  let d : ℝ := Int.fract ((m : ℝ)*c)
  let i := rotateIndex m ⌊(m : ℝ)*c⌋ j
  have hd0 : 0 ≤ d := Int.fract_nonneg _
  have hd1 : d < 1 := Int.fract_lt_one _
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hi : (i : ℝ) = (((⌊(m : ℝ)*c⌋+(j : ℤ))%(m : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast rotateIndex_cast hm ⌊(m : ℝ)*c⌋ j
  rw [shifted_fract hm c j, ← hi, div_lt_div_iff_of_pos_right hmR]
  change (i : ℝ)+d < k ↔ i < k
  constructor
  · intro h
    have h' : (i : ℝ) < k := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (i : ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    linarith

/-- Every real shift of an (m)-point grid has exactly (k) fractional
parts below the grid threshold (k/m). -/
theorem count_fract_shifted_grid {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (c : ℝ) :
    ((range m).filter (fun j : ℕ => Int.fract (c+(j : ℝ)/m) < (k : ℝ)/m)).card = k := by
  let a : ℤ := ⌊(m : ℝ)*c⌋
  suffices h : ((range m).filter (fun j : ℕ => Int.fract (c+(j : ℝ)/m) < (k : ℝ)/m)).card =
      (range k).card by simpa only [card_range] using h
  refine card_nbij' (rotateIndex m a) (rotateIndex m (-a)) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.2 ((grid_hit_iff hm c j k).1 (mem_filter.1 hj).2)
  · intro j hj
    have hjm := (mem_range.1 hj).trans_le hk
    have he : rotateIndex m a (rotateIndex m (-a) j) = j := by
      simpa using rotateIndex_inverse hm hjm (-a)
    refine mem_filter.2 ⟨mem_range.2 (rotateIndex_lt hm _ _),
      (grid_hit_iff hm c _ k).2 ?_⟩
    change rotateIndex m a (rotateIndex m (-a) j) < k
    exact he.symm ▸ mem_range.1 hj
  · intro j hj
    exact rotateIndex_inverse hm (mem_range.1 (mem_filter.1 hj).1) a
  · intro j hj
    simpa using rotateIndex_inverse hm ((mem_range.1 hj).trans_le hk) (-a)

/-- The next ratio from a current ratio (x) and two grid choices. -/
noncomputable def nextRatio (m i j : ℕ) (x : ℝ) : ℝ :=
  2+(i : ℝ)/m+(j : ℝ)/((m : ℝ)*x)

theorem nextRatio_bounds {m i j : ℕ} {x : ℝ} (hi : i < m) (hj : j < m) (hx : 2 ≤ x) :
    2 ≤ nextRatio m i j x ∧ nextRatio m i j x ≤ 7/2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx0 : 0 < x := by linarith
  have hiR : (i : ℝ) < m := by exact_mod_cast hi
  have hjR : (j : ℝ) < m := by exact_mod_cast hj
  have hl : (i : ℝ)/m < 1 := (div_lt_iff₀ hm).2 (by linarith)
  have hr : (j : ℝ)/((m : ℝ)*x) < 1/2 := by
    apply (div_lt_iff₀ (mul_pos hm hx0)).2
    have hh := mul_le_mul_of_nonneg_left hx hm.le
    linarith
  have hi0 : 0 ≤ (i : ℝ)/m := by positivity
  have hj0 : 0 ≤ (j : ℝ)/((m : ℝ)*x) := by positivity
  unfold nextRatio
  constructor <;> linarith

/-- Fixing the second choice, the next ratio has exact grid-bin counts over
the first choice. -/
theorem nextRatio_frac_count {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (j : ℕ) (x : ℝ) :
    ((range m).filter (fun i => Int.fract (nextRatio m i j x) < (k : ℝ)/m)).card = k := by
  have h (i : ℕ) : nextRatio m i j x = (2+(j : ℝ)/((m : ℝ)*x))+(i : ℝ)/m := by
    unfold nextRatio
    ring
  simp only [h]
  exact count_fract_shifted_grid hm hk _

/-- Fixing the first choice, the product of the two ratios has exact
grid-bin counts over the second choice. -/
theorem nextRatio_product_count {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (i : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ((range m).filter (fun j => Int.fract (x*nextRatio m i j x) < (k : ℝ)/m)).card = k := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have h (j : ℕ) : x*nextRatio m i j x = x*(2+(i : ℝ)/m)+(j : ℝ)/m := by
    unfold nextRatio
    field_simp
  simp only [h]
  exact count_fract_shifted_grid hm hk _

end OMA.ShiftedGrid

/-!
# Choosing a finite centered increment with bounded increase in squared discrepancy
-/

namespace BoundedRatios.Greedy
open Finset

def energy {I : Type*} [Fintype I] (s : I → ℝ) : ℝ := ∑ i, (s i)^2

theorem choose_step {I C : Type*} [Fintype I] [Fintype C] [Nonempty C]
    (s : I → ℝ) (d : C → I → ℝ)
    (centered : ∀ i, ∑ c, d c i = 0) (bounded : ∀ c i, |d c i| ≤ 2) :
    ∃ c, energy (fun i => s i + d c i) ≤ energy s + 4 * Fintype.card I := by
  classical
  let dot (c : C) := ∑ i, s i * d c i
  have total : ∑ c, dot c = 0 := by
    unfold dot
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, centered, mul_zero]
    simp
  have exists_good : ∃ c, dot c ≤ 0 := by
    by_contra! h
    have hpos : 0 < ∑ c, dot c := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
    linarith
  obtain ⟨c, hc⟩ := exists_good
  have hd : ∑ i, (d c i)^2 ≤ 4 * Fintype.card I := calc
    ∑ i, (d c i)^2 ≤ ∑ _i : I, (4:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hr := abs_le.mp (bounded c i)
      nlinarith [mul_nonneg (show 0 ≤ 2 - d c i by linarith [hr.2])
        (show 0 ≤ 2 + d c i by linarith [hr.1])]
    _ = _ := by simp [mul_comm]
  refine ⟨c, ?_⟩
  have expand : energy (fun i => s i + d c i) =
      energy s + 2 * dot c + ∑ i, (d c i)^2 := by
    unfold energy dot
    simp_rw [add_sq, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

end BoundedRatios.Greedy

/-! Complete-stage count estimates control all prefixes of quartic-length stages. -/

open Finset Filter
open scoped BigOperators Topology

namespace OMA.QuarticPrefix

/-- The number of terms before the stage with `(m + 1)^4` terms. -/
def offset : ℕ → ℕ
  | 0 => 0
  | m + 1 => offset m + (m + 1)^4

@[simp] theorem offset_zero : offset 0 = 0 := rfl

theorem offset_succ (m : ℕ) : offset (m + 1) = offset m + (m + 1)^4 := rfl

theorem offset_strict : StrictMono offset := by
  apply strictMono_nat_of_lt_succ
  intro m
  rw [offset_succ]
  have : 0 < (m + 1)^4 := by positivity
  omega

theorem offset_ge (m : ℕ) : m ≤ offset m := by
  induction m with
  | zero => simp
  | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt (offset_strict (Nat.lt_succ_self m)))

private theorem hasStage (n : ℕ) : ∃ m, n < offset (m + 1) :=
  ⟨n, lt_of_le_of_lt (offset_ge n) (offset_strict (Nat.lt_succ_self n))⟩

/-- The unique zero-based stage index of a term. -/
noncomputable def stage (n : ℕ) : ℕ := by
  classical
  exact Nat.find (hasStage n)

theorem stage_upper (n : ℕ) : n < offset (stage n + 1) := by
  classical
  exact Nat.find_spec (hasStage n)

theorem stage_lower (n : ℕ) : offset (stage n) ≤ n := by
  classical
  cases h : stage n with
  | zero => simp
  | succ m =>
    have hm : m < stage n := by omega
    have hn : ¬ n < offset (m + 1) := Nat.find_min (hasStage n) hm
    exact Nat.le_of_not_gt hn

theorem stage_eq (n m : ℕ) (hlo : offset m ≤ n) (hhi : n < offset (m + 1)) :
    stage n = m := by
  have hm : stage n ≤ m := by
    classical
    exact Nat.find_min' (hasStage n) hhi
  apply Nat.le_antisymm hm
  by_contra! h
  exact (not_lt_of_ge ((offset_strict.monotone (show stage n + 1 ≤ m by omega)).trans hlo))
    (stage_upper n)

private theorem offset_growth (m : ℕ) : (m : ℝ)^5 ≤ 5 * (offset m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [offset_succ]
    push_cast
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith [pow_nonneg hm 3, sq_nonneg (m : ℝ)]

private theorem completed_stages {f : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range ((m+1)^4), f (offset m+i)) - ((m : ℝ)+1)^4*a| ≤ C*((m : ℝ)+1)^3) :
    ∀ m : ℕ, |(∑ i ∈ range (offset m), f i) - (offset m : ℝ)*a| ≤ C*(m : ℝ)^4 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [offset_succ, sum_range_add]
    push_cast
    have hsplit :
        (∑ i ∈ range (offset m), f i) + (∑ i ∈ range ((m+1)^4), f (offset m+i)) -
          ((offset m : ℝ) + ((m : ℝ)+1)^4)*a =
        ((∑ i ∈ range (offset m), f i) - (offset m : ℝ)*a) +
          ((∑ i ∈ range ((m+1)^4), f (offset m+i)) - ((m : ℝ)+1)^4*a) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add ih (hblock m)).trans ?_)
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hg : (m : ℝ)^4 + ((m : ℝ)+1)^3 ≤ ((m : ℝ)+1)^4 := by
      nlinarith [sq_nonneg (m : ℝ), pow_nonneg hm 3]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hg hC

/-- Cubic count errors on quartic-length stages give convergence along every prefix. -/
theorem prefix_converges {f : ℕ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hblock : ∀ m : ℕ,
      |(∑ i ∈ range ((m+1)^4), f (offset m+i)) - ((m : ℝ)+1)^4*a| ≤ C*((m : ℝ)+1)^3) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f i) / (N : ℝ)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (5*(C+16) / ε + 1)
  refine ⟨offset M, ?_⟩
  intro N hN
  let m := stage N
  have hlo : offset m ≤ N := stage_lower N
  have hhi : N < offset (m+1) := stage_upper N
  have hMm : M ≤ m := by
    by_contra! h
    exact (not_lt_of_ge ((offset_strict.monotone (show m+1 ≤ M by omega)).trans hN)) hhi
  have hMc : (M : ℝ) ≤ m := by exact_mod_cast hMm
  have hlarge : 0 < 5*(C+16) / ε := by positivity
  have hm : (1 : ℝ) ≤ m := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by
    have hx : (m : ℝ) ≤ N := by exact_mod_cast (offset_ge m).trans hlo
    linarith
  have hNm : (m : ℝ)^5 ≤ 5 * (N : ℝ) := by
    have hc : (offset m : ℝ) ≤ N := by exact_mod_cast hlo
    linarith [offset_growth m]
  let q := N-offset m
  have hNsplit : offset m+q = N := Nat.add_sub_of_le hlo
  have hq : q ≤ (m+1)^4 := by
    rw [offset_succ] at hhi
    omega
  have hqc : (q : ℝ) ≤ ((m : ℝ)+1)^4 := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) ≤ q := by positivity
  have hQ1 : (0 : ℝ) ≤ (∑ i ∈ range q, f (offset m+i)) := sum_nonneg fun i _ => (hf _).1
  have hQ2 : (∑ i ∈ range q, f (offset m+i)) ≤ (q : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range q, (1 : ℝ) := sum_le_sum fun i _ => (hf _).2
      _ = (q : ℝ) := by simp
  have hQerr : |(∑ i ∈ range q, f (offset m+i)) - (q : ℝ)*a| ≤ (q : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hQ0 ha, mul_nonneg hQ0 (sub_nonneg.mpr ha')]
  have hfull : |(∑ i ∈ range N, f i) - (N : ℝ)*a| ≤ C*(m : ℝ)^4 + (q : ℝ) := by
    rw [← hNsplit, sum_range_add]
    push_cast
    rw [show (∑ i ∈ range (offset m), f i) + (∑ i ∈ range q, f (offset m+i)) -
        ((offset m : ℝ) + q)*a = ((∑ i ∈ range (offset m), f i) - (offset m : ℝ)*a) +
          ((∑ i ∈ range q, f (offset m+i)) - (q : ℝ)*a) by ring]
    exact (abs_add_le _ _).trans (add_le_add (completed_stages hC hblock m) hQerr)
  have hsmall : C*(m : ℝ)^4 + (q : ℝ) ≤ (C+16)*(m : ℝ)^4 := by
    have hpow : ((m : ℝ)+1)^4 ≤ (2*(m : ℝ))^4 := by
      gcongr
      linarith
    nlinarith
  have hbound : (C+16)*(m : ℝ)^4 / (N : ℝ) ≤ (5*(C+16)) / (m : ℝ) := by
    apply (div_le_div_iff₀ hN0 hm0).2
    have := mul_le_mul_of_nonneg_left hNm (show 0 ≤ C+16 by positivity)
    nlinarith only [this]
  rw [Real.dist_eq, show (∑ i ∈ range N, f i) / (N : ℝ) - a =
    ((∑ i ∈ range N, f i) - (N : ℝ)*a) / (N : ℝ) by field_simp, abs_div, abs_of_pos hN0]
  calc
    _ ≤ (C+16)*(m : ℝ)^4 / (N : ℝ) := div_le_div_of_nonneg_right (hfull.trans hsmall) hN0.le
    _ ≤ 5*(C+16) / (m : ℝ) := hbound
    _ < ε := by
      apply (div_lt_iff₀ hm0).2
      have hlt : 5*(C+16) / ε < (m : ℝ) := by linarith
      have := (div_lt_iff₀ hε).1 hlt
      nlinarith

end OMA.QuarticPrefix

/-! Extend a rectangle counting estimate from grid thresholds to arbitrary thresholds. -/

namespace OMA.BracketGrid

private theorem grid_bounds {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ k l : ℕ, k ≤ m ∧ l ≤ m ∧
      (k : ℝ) / m ≤ a ∧ a ≤ (l : ℝ) / m ∧
      a - (k : ℝ) / m ≤ 1 / (m : ℝ) ∧ (l : ℝ) / m - a ≤ 1 / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let k := ⌊(m : ℝ) * a⌋₊
  let l := ⌈(m : ℝ) * a⌉₊
  have hma : (m : ℝ) * a ≤ m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha' hmR.le
  have hma0 : 0 ≤ (m : ℝ) * a := mul_nonneg hmR.le ha
  have hk0 : (k : ℝ) ≤ (m : ℝ) * a := Nat.floor_le hma0
  have hk1 : (m : ℝ) * a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl0 : (m : ℝ) * a ≤ (l : ℝ) := Nat.le_ceil _
  have hl1 : (l : ℝ) < (m : ℝ) * a + 1 := Nat.ceil_lt_add_one hma0
  refine ⟨k, l, Nat.floor_le_of_le hma, Nat.ceil_le.mpr hma, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hmR).mpr (by simpa only [mul_comm] using hk0)
  · exact (le_div_iff₀ hmR).mpr (by simpa only [mul_comm] using hl0)
  · apply (le_div_iff₀ hmR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hmR.ne']
    nlinarith only [hk1]
  · apply (le_div_iff₀ hmR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hmR.ne']
    nlinarith only [hl1]

private theorem area_difference {x y u v d : ℝ} (hx : x ≤ 1) (hv : v ≤ 1)
    (hxu : x ≤ u) (hyv : y ≤ v) (hu : u - x ≤ d) (hw : v - y ≤ d) :
    u*v - x*y ≤ 2*d := by
  have h₁ : (u-x)*v ≤ u-x := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hxu)
  have h₂ : x*(v-y) ≤ v-y := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hyv)
  nlinarith only [h₁, h₂, hu, hw]

/-- Lower and upper grid rectangles bound the discrepancy of any anchored rectangle. -/
theorem extend_grid {m : ℕ} (hm : 0 < m) {f : ℝ → ℝ → ℝ}
    (hmono : ∀ ⦃a b a' b' : ℝ⦄, a ≤ a' → b ≤ b' → f a b ≤ f a' b')
    (hgrid : ∀ k l : ℕ, k ≤ m → l ≤ m →
      |f ((k : ℝ)/m) ((l : ℝ)/m) - (m : ℝ)^4 * (((k : ℝ)/m)*((l : ℝ)/m))| ≤ 5*(m : ℝ)^3)
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |f a b - (m : ℝ)^4 * (a*b)| ≤ 7*(m : ℝ)^3 := by
  obtain ⟨ka, la, hka, hla, hkaA, hAla, hkaNear, hlaNear⟩ := grid_bounds hm ha ha'
  obtain ⟨kb, lb, hkb, hlb, hkbB, hBlb, hkbNear, hlbNear⟩ := grid_bounds hm hb hb'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hUpperB : (lb : ℝ)/m ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hlb)
  have hAreaLo := area_difference (hkaA.trans ha') hb' hkaA hkbB hkaNear hkbNear
  have hAreaHi := area_difference ha' hUpperB hAla hBlb hlaNear hlbNear
  have hScale : (m : ℝ)^4 * (2*(1 / (m : ℝ))) = 2*(m : ℝ)^3 := by
    field_simp
  have hLo := mul_le_mul_of_nonneg_left hAreaLo (pow_nonneg hmR.le 4)
  have hHi := mul_le_mul_of_nonneg_left hAreaHi (pow_nonneg hmR.le 4)
  rw [hScale] at hLo hHi
  rw [abs_le]
  constructor
  · have hGridLo := (abs_le.mp (hgrid ka kb hka hkb)).1
    have hCountLo := hmono hkaA hkbB
    nlinarith only [hGridLo, hCountLo, hLo]
  · have hGridHi := (abs_le.mp (hgrid la lb hla hlb)).2
    have hCountHi := hmono hAla hBlb
    nlinarith only [hGridHi, hCountHi, hHi]

end OMA.BracketGrid

/-!
# Joint uniform distribution under vanishing errors

An error modulo an integer can affect a fractional-part threshold only near
0, 1, or the threshold. Marginal equidistribution bounds those exceptional
strips, including for rectangles with a threshold equal to 0 or 1.
-/

namespace OMA.JointBlocks

open Filter Finset
open scoped Topology

/-- For each positive tolerance, all sufficiently late pairs differ by an
integer and an error smaller than that tolerance. -/
def vanishingModOneError (x y : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ k : ℤ, |y n-x n-(k : ℝ)| < ε

private theorem indicator_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem indicator_and (P Q : Prop) : hit (P ∧ Q) = hit P*hit Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hit,hP,hQ]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  classical
  by_cases hp : P
  · simp [hit,hp,h hp]
  · simpa [hit,hp] using (indicator_bounds Q).1

private theorem indicator_diff (P Q : Prop) : |hit P-hit Q| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [(indicator_bounds P).1, (indicator_bounds Q).2],
    by linarith [(indicator_bounds P).2, (indicator_bounds Q).1]⟩

private noncomputable def strip (x a δ : ℝ) : ℝ :=
  hit (Int.fract x < δ) + (1-hit (Int.fract x < 1-δ)) +
    (hit (Int.fract x < min 1 (a+δ))-hit (Int.fract x < max 0 (a-δ)))

private theorem thresholds_ordered {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) :
    max 0 (a-δ) ≤ min 1 (a+δ) := by
  apply le_min
  · exact max_le (by norm_num) (by linarith)
  · exact max_le (by linarith) (by linarith)

private theorem strip_nonneg (x : ℝ) {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) :
    0 ≤ strip x a δ := by
  have h := indicator_mono (fun h : Int.fract x < max 0 (a-δ) =>
    h.trans_le (thresholds_ordered ha ha' hδ))
  unfold strip
  linarith [(indicator_bounds (Int.fract x < δ)).1, (indicator_bounds (Int.fract x < 1-δ)).2]

private theorem fract_shift {x y δ : ℝ}
    (h : |y-x| < δ) (hlo : δ ≤ Int.fract x) (hhi : Int.fract x < 1-δ) :
    Int.fract y = Int.fract x +(y-x) := by
  rw [abs_lt] at h
  have hrepr : y = (⌊x⌋ : ℝ) + (Int.fract x+(y-x)) := by
    unfold Int.fract
    ring
  conv_lhs => rw [hrepr, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by linarith,by linarith⟩]

private theorem threshold_error {x y a δ : ℝ} {k : ℤ}
    (h : |y-x-(k : ℝ)| < δ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |hit (Int.fract y < a)-hit (Int.fract x < a)| ≤ strip x a δ := by
  classical
  have hmarg : |hit (Int.fract y < a)-hit (Int.fract x < a)| ≤ 1 := indicator_diff _ _
  have hbetween := indicator_mono (fun h : Int.fract x < max 0 (a-δ) =>
    h.trans_le (thresholds_ordered ha ha' hδ))
  by_contra! hbad
  have hs : strip x a δ < 1 := hbad.trans_le hmarg
  have h0 : δ ≤ Int.fract x := by
    by_contra! hx
    simp only [strip, hit, hx, if_true] at hs
    have hi := (indicator_bounds (Int.fract x < 1-δ)).2
    unfold hit at hi hbetween
    linarith
  have h1 : Int.fract x < 1-δ := by
    by_contra! hx
    have hnx : ¬ Int.fract x < 1-δ := not_lt_of_ge hx
    simp only [strip, hit, hnx, if_false, sub_zero] at hs
    have hi := (indicator_bounds (Int.fract x < δ)).1
    unfold hit at hi hbetween
    linarith
  have hy : Int.fract y = Int.fract x+(y-x-(k : ℝ)) := by
    have hw : |(y-(k : ℝ))-x| < δ := by
      rw [show (y-(k : ℝ))-x = y-x-(k : ℝ) by ring]
      exact h
    have he := fract_shift hw h0 h1
    rw [Int.fract_sub_intCast, show y-(k : ℝ)-x = y-x-(k : ℝ) by ring] at he
    exact he
  rw [abs_lt] at h
  have hsame : hit (Int.fract y < a) = hit (Int.fract x < a) := by
    by_cases hlo : Int.fract x < max 0 (a-δ)
    · have hx : Int.fract x < a-δ := by
        rcases lt_max_iff.mp hlo with hf | hf
        · exact (not_lt_of_ge (Int.fract_nonneg x) hf).elim
        · exact hf
      have hxa : Int.fract x < a := by linarith
      have hya : Int.fract y < a := by rw [hy]; linarith
      simp [hit,hxa,hya]
    · have hhi : ¬ Int.fract x < min 1 (a+δ) := by
        intro hh
        simp only [strip, hit, hh, hlo, if_true, if_false, sub_zero] at hs
        have hleft := (indicator_bounds (Int.fract x < δ)).1
        have hright := (indicator_bounds (Int.fract x < 1-δ)).2
        unfold hit at hleft hright
        linarith
      have hx : a+δ ≤ Int.fract x := by
        by_contra! hx
        exact hhi (lt_min (Int.fract_lt_one x) hx)
      have hxa : ¬ Int.fract x < a := by linarith
      have hya : ¬ Int.fract y < a := by rw [hy]; linarith
      simp [hit,hxa,hya]
  rw [hsame, sub_self, abs_zero] at hbad
  exact (not_lt_of_ge (strip_nonneg x ha ha' hδ)) hbad

private theorem rectangle_error {x y x' y' a b δ : ℝ} {k l : ℤ}
    (hx : |x'-x-(k : ℝ)| < δ) (hy : |y'-y-(l : ℝ)| < δ)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |hit (Int.fract x' < a ∧ Int.fract y' < b)-hit (Int.fract x < a ∧ Int.fract y < b)| ≤
      strip x a δ + strip y b δ := by
  let i := hit (Int.fract x < a)
  let j := hit (Int.fract y < b)
  let i' := hit (Int.fract x' < a)
  let j' := hit (Int.fract y' < b)
  have hi := indicator_bounds (Int.fract x < a)
  have hj' := indicator_bounds (Int.fract y' < b)
  rw [indicator_and, indicator_and]
  change |i'*j'-i*j| ≤ _
  rw [show i'*j'-i*j = (i'-i)*j'+i*(j'-j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hi.1, abs_of_nonneg hj'.1]
  have h₁ : |i'-i| * j' ≤ |i'-i| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj'.2 (abs_nonneg (i'-i))
  have h₂ : i * |j'-j| ≤ |j'-j| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi.2 (abs_nonneg (j'-j))
  exact (add_le_add h₁ h₂).trans
    (add_le_add (threshold_error hx hδ ha ha') (threshold_error hy hδ hb hb'))

private noncomputable def average (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, f i)/(N : ℝ)

private theorem average_add (f g : ℕ → ℝ) (N : ℕ) :
    average (fun n => f n+g n) N = average f N + average g N := by
  simp only [average, sum_add_distrib, add_div]

private theorem average_sub (f g : ℕ → ℝ) (N : ℕ) :
    average (fun n => f n-g n) N = average f N - average g N := by
  simp only [average, sum_sub_distrib, sub_div]

private theorem average_one :
    Tendsto (average (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hr : (N : ℝ) ≠ 0 := by positivity
  simp [average,hr]

private theorem marginalL {x y : ℕ → ℝ} (h : jointlyUniformModOne x y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (average (fun i => hit (Int.fract (x i) < a))) atTop (𝓝 a) := by
  change Tendsto (fun N => average (fun i => hit (Int.fract (x i) < a)) N) atTop (𝓝 a)
  simpa [average,Int.fract_lt_one] using h a 1 ha ha' zero_le_one le_rfl

private theorem marginalR {x y : ℕ → ℝ} (h : jointlyUniformModOne x y)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Tendsto (average (fun i => hit (Int.fract (y i) < b))) atTop (𝓝 b) := by
  change Tendsto (fun N => average (fun i => hit (Int.fract (y i) < b)) N) atTop (𝓝 b)
  simpa [average,Int.fract_lt_one] using h 1 b zero_le_one le_rfl hb hb'

private noncomputable def stripMass (a δ : ℝ) : ℝ :=
  2*δ + (min 1 (a+δ)-max 0 (a-δ))

private theorem strip_mass_le (a δ : ℝ) : stripMass a δ ≤ 4*δ := by
  unfold stripMass
  linarith [min_le_right (1 : ℝ) (a+δ), le_max_right (0 : ℝ) (a-δ)]

private theorem strip_limit {x : ℕ → ℝ}
    (hx : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Tendsto (average (fun i => hit (Int.fract (x i) < a))) atTop (𝓝 a))
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Tendsto (average (fun i => strip (x i) a δ)) atTop (𝓝 (stripMass a δ)) := by
  have hδlo := hx δ hδ hδ'
  have hδhi := hx (1-δ) (by linarith) (by linarith)
  have hhi := hx (min 1 (a+δ)) (le_min zero_le_one (by linarith)) (min_le_left _ _)
  have hlo := hx (max 0 (a-δ)) (le_max_left _ _) (max_le zero_le_one (by linarith))
  have H := (hδlo.add (average_one.sub hδhi)).add (hhi.sub hlo)
  rw [show δ+(1-(1-δ))+(min 1 (a+δ)-max 0 (a-δ)) = stripMass a δ by unfold stripMass; ring] at H
  have heq : average (fun i => strip (x i) a δ) =
      fun N => average (fun i => hit (Int.fract (x i) < δ)) N +
        (average (fun _ => 1) N - average (fun i => hit (Int.fract (x i) < 1-δ)) N) +
        (average (fun i => hit (Int.fract (x i) < min 1 (a+δ))) N -
          average (fun i => hit (Int.fract (x i) < max 0 (a-δ))) N) := by
    funext N
    simp only [strip,average_add,average_sub]
  exact heq ▸ H

private theorem sum_initial_indicator (M N : ℕ) (hN : M ≤ N) :
    (∑ i ∈ range N, (if i < M then 1 else 0 : ℝ)) = (M : ℝ) := by
  rw [← Nat.add_sub_of_le hN, sum_range_add]
  have hl : (∑ i ∈ range M, (if i < M then 1 else 0 : ℝ)) = (M : ℝ) := by
    calc
      _ = ∑ _ ∈ range M, (1 : ℝ) := by
        exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
      _ = _ := by simp
  have hr : (∑ i ∈ range (N-M), (if M+i < M then 1 else 0 : ℝ)) = 0 := by
    exact sum_eq_zero fun i _ => if_neg (by omega)
  rw [hl,hr,add_zero]

private theorem average_abs_diff_le {f g e : ℕ → ℝ} {M N : ℕ} (hN : M ≤ N) (hN0 : 0 < N)
    (h : ∀ i : ℕ, |f i-g i| ≤ (if i < M then 1 else 0 : ℝ) + e i) :
    |average f N-average g N| ≤ (M : ℝ)/(N : ℝ) + average e N := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN0
  rw [← average_sub, average, abs_div, abs_of_pos hNreal, average, ← add_div]
  apply div_le_div_of_nonneg_right _ hNreal.le
  calc
    _ ≤ ∑ i ∈ range N, |f i-g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, ((if i < M then 1 else 0 : ℝ) + e i) :=
      sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_add_distrib, sum_initial_indicator M N hN]

/-- Joint uniformity is preserved by errors going to zero modulo one in both
coordinates. The integer part of each coordinate may vary arbitrarily. -/
theorem jointlyUniform_of_vanishingModOneError {x y x' y' : ℕ → ℝ}
    (h : jointlyUniformModOne x y) (hx : vanishingModOneError x x')
    (hy : vanishingModOneError y y') : jointlyUniformModOne x' y' := by
  intro a b ha ha' hb hb'
  let f := fun i => hit (Int.fract (x i) < a ∧ Int.fract (y i) < b)
  let g := fun i => hit (Int.fract (x' i) < a ∧ Int.fract (y' i) < b)
  change Tendsto (average g) atTop (𝓝 (a*b))
  have hf : Tendsto (average f) atTop (𝓝 (a*b)) := h a b ha ha' hb hb'
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1/2) (ε/32)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδbig : δ ≤ ε/32 := min_le_right _ _
  let e := fun i => strip (x i) a δ+strip (y i) b δ
  have he : Tendsto (average e) atTop (𝓝 (stripMass a δ+stripMass b δ)) := by
    have hL := strip_limit (fun _ => marginalL h) ha ha' hδ.le hδ'
    have hR := strip_limit (fun _ => marginalR h) hb hb' hδ.le hδ'
    change Tendsto (fun N => average e N) atTop (𝓝 (stripMass a δ+stripMass b δ))
    simpa only [e,average_add] using hL.add hR
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hx δ hδ).and (hy δ hδ))
  have herr : ∀ i : ℕ, |g i-f i| ≤ (if i < M then 1 else 0 : ℝ) + e i := by
    intro i
    by_cases hi : i < M
    · rw [if_pos hi]
      have hpos : 0 ≤ e i :=
        add_nonneg (strip_nonneg _ ha ha' hδ.le) (strip_nonneg _ hb hb' hδ.le)
      exact (indicator_diff _ _).trans (le_add_of_nonneg_right hpos)
    · rw [if_neg hi, zero_add]
      obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := hM i (le_of_not_gt hi)
      exact rectangle_error hk hl hδ.le ha ha' hb hb'
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(M : ℝ)/ε+1)
  obtain ⟨F,hF⟩ := (Metric.tendsto_atTop.1 hf) (ε/4) (by positivity)
  obtain ⟨E,hE⟩ := (Metric.tendsto_atTop.1 he) (ε/4) (by positivity)
  refine ⟨max M (max K (max F E)), ?_⟩
  intro N hN
  have hNM : M ≤ N := by omega
  have hNK : K ≤ N := by omega
  have hNF : F ≤ N := by omega
  have hNE : E ≤ N := by omega
  have hKc : (K : ℝ) ≤ N := by exact_mod_cast hNK
  have hNreal : 0 < (N : ℝ) := by
    have hnon : 0 ≤ 4*(M : ℝ)/ε := by positivity
    linarith
  have hNpos : 0 < N := by exact_mod_cast hNreal
  have hratio : (M : ℝ)/(N : ℝ) < ε/4 := by
    apply (div_lt_iff₀ hNreal).2
    have hq : 4*(M : ℝ)/ε < (N : ℝ) := by linarith
    have := (div_lt_iff₀ hε).1 hq
    linarith
  have hfa := hF N hNF
  have hea := hE N hNE
  rw [Real.dist_eq] at hfa hea ⊢
  have heBound : average e N < ε/2 := by
    have hlim := (abs_lt.mp hea).2
    linarith [strip_mass_le a δ, strip_mass_le b δ]
  have hd := average_abs_diff_le hNM hNpos herr
  rw [show average g N-a*b = (average g N-average f N)+(average f N-a*b) by ring]
  refine ((abs_add_le _ _).trans (add_le_add hd (le_of_lt hfa))).trans_lt ?_
  linarith only [hratio, heBound, hfa]

/-- A real error tending to zero also tends to zero modulo one. -/
theorem vanishingModOneError_of_real {x x' : ℕ → ℝ}
    (h : Tendsto (fun i => x' i-x i) atTop (𝓝 0)) : vanishingModOneError x x' := by
  intro ε hε
  obtain ⟨M,hM⟩ := (Metric.tendsto_atTop.1 h) ε hε
  refine eventually_atTop.2 ⟨M,fun i hi => ⟨0,?_⟩⟩
  simpa [Real.dist_eq] using hM i hi

/-- Joint uniformity is preserved by independent real errors tending to zero
in the two coordinates. -/
theorem jointlyUniform_of_vanishingRealError {x y x' y' : ℕ → ℝ}
    (h : jointlyUniformModOne x y)
    (hx : Tendsto (fun i => x' i-x i) atTop (𝓝 0))
    (hy : Tendsto (fun i => y' i-y i) atTop (𝓝 0)) : jointlyUniformModOne x' y' :=
  jointlyUniform_of_vanishingModOneError h (vanishingModOneError_of_real hx)
    (vanishingModOneError_of_real hy)

end OMA.JointBlocks

/-!
# Factorial congruences for rounding a growing sequence

A single residue chosen at each index suffices to make the whole sequence
periodic modulo every positive integer, starting at index zero.
-/

namespace BoundedRatios

theorem factorial_period {z : ℕ → ℕ}
    (step : ∀ n : ℕ, 0 < n →
      z n ≡ z (n % 2 ^ n.log2) [MOD n.log2.factorial]) (m n : ℕ) :
    z n ≡ z (n % 2 ^ m) [MOD m.factorial] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2 ^ m
    · rw [Nat.mod_eq_of_lt small]
    · have hmn : 2 ^ m ≤ n := Nat.le_of_not_gt small
      have hn : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 ^ m) hmn
      have hm : m ≤ n.log2 := (Nat.le_log2 hn.ne').2 hmn
      have hpow : 2 ^ n.log2 ≤ n := (Nat.le_log2 hn.ne').1 le_rfl
      have hrem : n % 2 ^ n.log2 < n :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
      have hdiv : 2 ^ m ∣ 2 ^ n.log2 := pow_dvd_pow 2 hm
      have hrec := ih (n % 2 ^ n.log2) hrem
      rw [Nat.mod_mod_of_dvd _ hdiv] at hrec
      exact (Nat.ModEq.of_dvd (Nat.factorial_dvd_factorial hm) (step n hn)).trans hrec

theorem periodic_mod_every_integer {z : ℕ → ℕ}
    (step : ∀ n : ℕ, 0 < n →
      z n ≡ z (n % 2 ^ n.log2) [MOD n.log2.factorial]) (m : ℕ) (hm : 0 < m)
    (n : ℕ) : z (n + 2 ^ m) ≡ z n [MOD m] := by
  have h₁ := factorial_period step m (n + 2 ^ m)
  have h₂ := factorial_period step m n
  rw [Nat.add_mod_right] at h₁
  exact Nat.ModEq.of_dvd (Nat.dvd_factorial hm le_rfl) (h₁.trans h₂.symm)


/-- Round above an integer threshold into the residue class of a representative. -/
def liftResidue (threshold modulus representative : ℕ) : ℕ :=
  (threshold / modulus + 1) * modulus + representative % modulus

theorem liftResidue_congr (threshold modulus representative : ℕ) :
    liftResidue threshold modulus representative ≡ representative [MOD modulus] := by
  simp [liftResidue, Nat.ModEq, Nat.add_mod]

theorem liftResidue_bounds (threshold modulus representative : ℕ) (hm : 0 < modulus) :
    threshold < liftResidue threshold modulus representative ∧
      liftResidue threshold modulus representative ≤ threshold + 2 * modulus := by
  have hdecomp := Nat.div_add_mod threshold modulus
  have hleft := Nat.mod_lt threshold hm
  have hright := Nat.mod_lt representative hm
  simp only [liftResidue, Nat.add_mul, one_mul, Nat.mul_comm (threshold / modulus) modulus]
  omega

/-- The threshold at step n can be chosen from n and the preceding term. -/
def roundSequence (threshold : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : n = 0 then 1 else
    liftResidue (threshold n (roundSequence threshold (n - 1))) n.log2.factorial
      (roundSequence threshold (n % 2 ^ n.log2))
termination_by n
decreasing_by
  · omega
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) ((Nat.le_log2 h).1 le_rfl)

theorem roundSequence_step (threshold : ℕ → ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    roundSequence threshold n ≡ roundSequence threshold (n % 2 ^ n.log2)
        [MOD n.log2.factorial] ∧
    threshold n (roundSequence threshold (n - 1)) < roundSequence threshold n ∧
    roundSequence threshold n ≤ threshold n (roundSequence threshold (n - 1)) +
        2 * n.log2.factorial := by
  have heq : roundSequence threshold n =
      liftResidue (threshold n (roundSequence threshold (n - 1))) n.log2.factorial
        (roundSequence threshold (n % 2 ^ n.log2)) := by
    rw [roundSequence, dif_neg hn.ne']
  rw [heq]
  exact ⟨liftResidue_congr _ _ _, liftResidue_bounds _ _ _ (Nat.factorial_pos _)⟩

theorem roundSequence_period (threshold : ℕ → ℕ → ℕ) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    roundSequence threshold (n + 2 ^ m) ≡ roundSequence threshold n [MOD m] :=
  periodic_mod_every_integer (fun k hk => (roundSequence_step threshold k hk).1) m hm n


/-- A concrete sequence adapting the thresholds to a desired real ratio at each index. -/
noncomputable def integersFor (r : ℕ → ℝ) : ℕ → ℕ :=
  roundSequence (fun n previous => ⌊r (n - 1) * previous⌋₊)

theorem integersFor_period (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    integersFor r (n + 2 ^ m) ≡ integersFor r n [MOD m] :=
  roundSequence_period _ m hm n

theorem integersFor_growth_error (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) :
    2 ^ n ≤ integersFor r n ∧
    0 ≤ (integersFor r (n + 1) : ℝ) - r n * integersFor r n ∧
    (integersFor r (n + 1) : ℝ) - r n * integersFor r n ≤
       2 * ((n + 1).log2.factorial : ℝ) := by
  have localStep (k : ℕ) :
      0 ≤ (integersFor r (k + 1) : ℝ) - r k * integersFor r k ∧
      (integersFor r (k + 1) : ℝ) - r k * integersFor r k ≤
        2 * ((k + 1).log2.factorial : ℝ) := by
    have bounds := (roundSequence_step (fun j previous => ⌊r (j - 1) * previous⌋₊)
      (k + 1) (Nat.succ_pos _)).2
    change _ < integersFor r (k + 1) ∧ integersFor r (k + 1) ≤ _ at bounds
    simp only [Nat.add_sub_cancel] at bounds
    change ⌊r k * (integersFor r k : ℝ)⌋₊ < integersFor r (k + 1) ∧
      integersFor r (k + 1) ≤ ⌊r k * (integersFor r k : ℝ)⌋₊ +
        2 * (k + 1).log2.factorial at bounds
    have h₁ : (⌊r k * (integersFor r k : ℝ)⌋₊ : ℝ) + 1 ≤ (integersFor r (k+1) : ℝ) := by
      exact_mod_cast bounds.1
    have h₂ : (integersFor r (k+1) : ℝ) ≤ (⌊r k * (integersFor r k : ℝ)⌋₊ : ℝ) +
        2 * ((k+1).log2.factorial : ℝ) := by exact_mod_cast bounds.2
    have hp : 0 ≤ r k * (integersFor r k : ℝ) := mul_nonneg (by linarith [hr k]) (by positivity)
    constructor
    · linarith [Nat.lt_floor_add_one (r k * (integersFor r k : ℝ))]
    · linarith [Nat.floor_le hp]
  refine ⟨?_, localStep n⟩
  induction n with
  | zero => simp [integersFor, roundSequence]
  | succ k ih =>
    have hh := (localStep k).1
    have hw := mul_le_mul_of_nonneg_right (hr k) (Nat.cast_nonneg (α := ℝ) (integersFor r k))
    have he : 2 * (integersFor r k : ℝ) ≤ (integersFor r (k+1) : ℝ) := by linarith
    have hz : 2 * integersFor r k ≤ integersFor r (k+1) := by exact_mod_cast he
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans hz


private theorem twice_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      omega

private theorem factorial_sq_le (j : ℕ) : j.factorial ^ 2 ≤ 2 ^ (2 ^ j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hs : (j + 1) ^ 2 ≤ 2 ^ (2 ^ j) := calc
      (j + 1) ^ 2 ≤ (2 ^ j) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := j)) _
      _ = 2 ^ (2 * j) := by rw [← pow_mul, Nat.mul_comm j 2]
      _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by decide) (twice_le_two_pow j)
    rw [Nat.factorial_succ, mul_pow]
    calc
      (j + 1) ^ 2 * j.factorial ^ 2 ≤ (2 ^ (2 ^ j)) * (2 ^ (2 ^ j)) := Nat.mul_le_mul hs ih
      _ = 2 ^ (2 ^ (j+1)) := by rw [← pow_add, pow_succ 2 j]; congr 1; omega

theorem ratio_error_tendsTo_zero (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) :
    Filter.Tendsto (fun n => (integersFor r (n+1) : ℝ) / integersFor r n - r n)
      Filter.atTop (nhds 0) := by
  let e (n : ℕ) := (integersFor r (n+1) : ℝ) / integersFor r n - r n
  have estimate (n : ℕ) : 0 ≤ e n ∧ (e n)^2 ≤ 8 * (1/2 : ℝ)^n := by
    obtain ⟨hg,hn,he⟩ := integersFor_growth_error r hr n
    let P : ℝ := 2 ^ n
    let Z : ℝ := integersFor r n
    let F : ℝ := (n+1).log2.factorial
    have hP : 0 < P := by dsimp [P]; positivity
    have hPZ : P ≤ Z := by dsimp [P,Z]; exact_mod_cast hg
    have hZ : 0 < Z := hP.trans_le hPZ
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have h : 2 ^ (n+1).log2 ≤ n+1 := (Nat.le_log2 (by omega)).1 le_rfl
    have hsq : F^2 ≤ 2 * P := by
      have hh := (factorial_sq_le (n+1).log2).trans (Nat.pow_le_pow_right (by decide) h)
      dsimp [F, P]
      rw [pow_succ 2 n, mul_comm (2 ^ n) 2] at hh
      exact_mod_cast hh
    have heq : e n = ((integersFor r (n+1) : ℝ) - r n * Z)/Z := by
      dsimp [e,Z] at *
      field_simp
    have hpos : 0 ≤ e n := by rw [heq]; exact div_nonneg hn hZ.le
    have hupper : e n ≤ (2*F)/P := by
      rw [heq]
      exact div_le_div₀ (by positivity) he hP hPZ
    refine ⟨hpos, (pow_le_pow_left₀ hpos hupper 2).trans ?_⟩
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_pow]
    change (2*F)^2 / P^2 ≤ 8/P
    rw [div_le_div_iff₀ (sq_pos_of_pos hP) hP]
    have hm := mul_le_mul_of_nonneg_right hsq hP.le
    nlinarith
  have lim : Filter.Tendsto (fun n => (e n)^2) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => (estimate n).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).const_mul 8
  have hlim := (Real.continuous_sqrt.tendsto 0).comp lim
  change Filter.Tendsto (fun n => Real.sqrt ((e n)^2)) Filter.atTop (nhds (Real.sqrt 0)) at hlim
  have heq : (fun n => Real.sqrt ((e n)^2)) = e := funext (fun n => Real.sqrt_sq (estimate n).1)
  rw [heq, Real.sqrt_zero] at hlim
  exact hlim


theorem two_step_error_tendsTo_zero (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n)
    {B : ℝ} (bounded : ∀ n, r n ≤ B) :
    Filter.Tendsto (fun n => (integersFor r (n+2) : ℝ) / integersFor r n - r n * r (n+1))
      Filter.atTop (nhds 0) := by
  let q (n : ℕ) : ℝ := (integersFor r (n+1) : ℝ) / integersFor r n
  let e (n : ℕ) := q n - r n
  have hz (n : ℕ) : 0 < (integersFor r n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^n) (integersFor_growth_error r hr n).1)
  have he (n : ℕ) : 0 ≤ e n := by
    change 0 ≤ (integersFor r (n+1) : ℝ) / integersFor r n - r n
    rw [sub_nonneg, le_div_iff₀ (hz n)]
    exact sub_nonneg.mp (integersFor_growth_error r hr n).2.1
  have hq (n : ℕ) : q n = r n + e n := by dsimp [e]; ring
  have hboth (n : ℕ) : (integersFor r (n+2) : ℝ) / integersFor r n =
      q n * q (n+1) := by
    dsimp [q]
    field_simp [(hz n).ne', (hz (n+1)).ne']
  have limit : Filter.Tendsto e Filter.atTop (nhds 0) := ratio_error_tendsTo_zero r hr
  have next : Filter.Tendsto (fun n => e (n+1)) Filter.atTop (nhds 0) :=
    limit.comp (Filter.tendsto_add_atTop_nat 1)
  have upper := ((limit.add next).const_mul B).add (limit.mul next)
  apply squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using upper)
  · rw [hboth, hq n, hq (n+1)]
    have h₁ := mul_nonneg (show 0 ≤ r n by linarith [hr n]) (he (n+1))
    have h₂ := mul_nonneg (show 0 ≤ r (n+1) by linarith [hr (n+1)]) (he n)
    nlinarith [mul_nonneg (he n) (he (n+1))]
  · rw [hboth, hq n, hq (n+1)]
    have h₁ := mul_le_mul_of_nonneg_right (bounded n) (he (n+1))
    have h₂ := mul_le_mul_of_nonneg_right (bounded (n+1)) (he n)
    change _ ≤ B * (e n + e (n+1)) + e n * e (n+1)
    nlinarith

end BoundedRatios

/-!
# Greedy joint equidistribution with periodic integer residues

The bounded real ratios use only finite shifted-grid counts and a greedy
choice of increments. Each stage starts with the final ratio of the
previous stage. Rounding then gives integer ratios with periodic residues.
-/

namespace OMA.GreedyJoint

open Finset Filter OMA.JointBlocks OMA.ShiftedGrid BoundedRatios.Greedy
open scoped Topology

private theorem hit_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  classical
  by_cases hp : P
  · simp [hit,hp,h hp]
  · simpa [hit,hp] using (hit_bounds Q).1

private theorem hit_and (P Q : Prop) : hit (P ∧ Q) = hit P*hit Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hit,hP,hQ]

private theorem hit_diff_le_one {P Q : Prop} : |hit P-hit Q| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [(hit_bounds P).1,(hit_bounds Q).2],
    by linarith [(hit_bounds P).2,(hit_bounds Q).1]⟩

/-- Hit function for a fractional-part threshold. -/
noncomputable def below (a x : ℝ) : ℝ := hit (Int.fract x < a)

private theorem sum_below (m : ℕ) (x : ℕ → ℝ) (a : ℝ) :
    (∑ i ∈ range m, below a (x i)) =
      (((range m).filter (fun i => Int.fract (x i) < a)).card : ℝ) := by
  rw [show (((range m).filter (fun i => Int.fract (x i) < a)).card : ℝ) =
      ∑ _ ∈ (range m).filter (fun i => Int.fract (x i) < a), (1 : ℝ) by simp,
    sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases H : Int.fract (x i) < a <;> simp [below,hit,H]

private theorem next_frac_centered {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (j : ℕ) (x : ℝ) :
    (∑ i ∈ range m, (below ((k : ℝ)/m) (nextRatio m i j x)-(k : ℝ)/m)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib,sum_below,nextRatio_frac_count hm hk]
  simp [nsmul_eq_mul]
  field_simp
  ring

private theorem next_product_centered {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (i : ℕ)
    {x : ℝ} (hx : x ≠ 0) :
    (∑ j ∈ range m, (below ((k : ℝ)/m) (x*nextRatio m i j x)-(k : ℝ)/m)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib,sum_below,nextRatio_product_count hm hk i hx]
  simp [nsmul_eq_mul]
  field_simp
  ring

/-- The centered increment for one rectangle and one transition. Its
second term compensates for the change in the first-coordinate indicator. -/
noncomputable def increment (a b x y : ℝ) : ℝ :=
  below a x*(below b (x*y)-b)+b*(below a y-a)

theorem increment_centered {m k l : ℕ} (hm : 0 < m) (hk : k ≤ m) (hl : l ≤ m) {x : ℝ} (hx : x ≠ 0) :
    (∑ c : Fin m × Fin m, increment ((k : ℝ)/m) ((l : ℝ)/m) x
      (nextRatio m c.1 c.2 x)) = 0 := by
  let a : ℝ := (k : ℝ)/m
  let b : ℝ := (l : ℝ)/m
  let P := fun i j => below b (x * nextRatio m i j x)-b
  let Q := fun i j => below a (nextRatio m i j x)-a
  have hP (i : ℕ) : (∑ j ∈ range m, P i j) = 0 :=
    next_product_centered hm hl i hx
  have hQ (j : ℕ) : (∑ i ∈ range m, Q i j) = 0 :=
    next_frac_centered hm hk j x
  rw [Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j : Fin m, increment a b x (nextRatio m i j x)) m]
  have hfin (i : ℕ) :
      (∑ j : Fin m, increment a b x (nextRatio m i j x)) =
        ∑ j ∈ range m, increment a b x (nextRatio m i j x) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => increment a b x (nextRatio m i j x)) m
  simp only [hfin]
  change (∑ i ∈ range m, ∑ j ∈ range m, (below a x*P i j+b*Q i j)) = 0
  simp only [sum_add_distrib,← mul_sum,hP,mul_zero,zero_add]
  rw [show (∑ i ∈ range m, ∑ j ∈ range m, Q i j) =
    (∑ j ∈ range m, ∑ i ∈ range m, Q i j) by rw [sum_comm]]
  simp [hQ]

private theorem diff_le_one (v t : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |v-t| ≤ 1 := by rw [abs_le]; constructor <;> linarith

theorem increment_bound {a b x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |increment a b x y| ≤ 2 := by
  have hA : 0 ≤ below a x ∧ below a x ≤ 1 := hit_bounds _
  have hA' : 0 ≤ below a y ∧ below a y ≤ 1 := hit_bounds _
  have hB : 0 ≤ below b (x*y) ∧ below b (x*y) ≤ 1 := hit_bounds _
  have h₁ := diff_le_one _ _ hB.1 hB.2 hb hb'
  have h₂ := diff_le_one _ _ hA'.1 hA'.2 ha ha'
  unfold increment
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hA.1,abs_of_nonneg hb]
  have h₁' : below a x*|below b (x*y)-b| ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h₁ hA.1).trans (by simpa only [mul_one] using hA.2)
  have h₂' : b*|below a y-a| ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h₂ hb).trans (by simpa only [mul_one] using hb')
  linarith

/-- The rectangle error differs from the centered increment by an endpoint
term that telescopes along a path. -/
theorem increment_identity (a b x y : ℝ) :
    hit (Int.fract x < a ∧ Int.fract (x*y) < b)-a*b =
      increment a b x y + b*(below a x-below a y) := by
  rw [hit_and]
  unfold increment below
  ring

private abbrev Ratio := {x : ℝ // 2 ≤ x ∧ x ≤ 7/2}
private abbrev Choice (m : ℕ) := Fin m × Fin m
private abbrev Thresholds (m : ℕ) := Fin (m+1) × Fin (m+1)

private noncomputable def advance (m : ℕ) (x : Ratio) (c : Choice m) : Ratio :=
  ⟨nextRatio m c.1 c.2 x, nextRatio_bounds c.1.isLt c.2.isLt x.property.1⟩

private noncomputable def gridIncrement (m : ℕ) (x : Ratio) (c : Choice m)
    (t : Thresholds m) : ℝ :=
  increment ((t.1.val : ℝ)/m) ((t.2.val : ℝ)/m) x (advance m x c)

private theorem grid_centered {m : ℕ} (hm : 0 < m) (x : Ratio) (t : Thresholds m) :
    (∑ c : Choice m, gridIncrement m x c t) = 0 :=
  increment_centered hm (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.isLt)
    (by linarith [x.property.1])

private theorem grid_fraction_bounds {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    0 ≤ (i : ℝ)/m ∧ (i : ℝ)/m ≤ 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hiR : (i : ℝ) ≤ m := by exact_mod_cast hi
  exact ⟨by positivity, (div_le_iff₀ hmR).2 (by simpa using hiR)⟩

private theorem grid_bounded {m : ℕ} (hm : 0 < m) (x : Ratio) (c : Choice m) (t : Thresholds m) :
    |gridIncrement m x c t| ≤ 2 := by
  have ha := grid_fraction_bounds hm (Nat.le_of_lt_succ t.1.isLt)
  have hb := grid_fraction_bounds hm (Nat.le_of_lt_succ t.2.isLt)
  exact increment_bound ha.1 ha.2 hb.1 hb.2

private noncomputable def choose {m : ℕ} (hm : 0 < m) (x : Ratio) (s : Thresholds m → ℝ) : Choice m := by
  letI : NeZero m := ⟨hm.ne'⟩
  exact Classical.choose (choose_step s (gridIncrement m x) (grid_centered hm x) (grid_bounded hm x))

private theorem choose_energy {m : ℕ} (hm : 0 < m) (x : Ratio) (s : Thresholds m → ℝ) :
    energy (fun t => s t+gridIncrement m x (choose hm x s) t) ≤ energy s+4*(Fintype.card (Thresholds m) : ℝ) := by
  let : NeZero m := ⟨hm.ne'⟩
  exact Classical.choose_spec (choose_step s (gridIncrement m x) (grid_centered hm x) (grid_bounded hm x))

private noncomputable def walkState {m : ℕ} (hm : 0 < m) (start : Ratio) :
    ℕ → Ratio × (Thresholds m → ℝ) :=
  Nat.rec (start,fun _ => 0) (fun _ st =>
    let c := choose hm st.1 st.2
    (advance m st.1 c, fun t => st.2 t+gridIncrement m st.1 c t))

private noncomputable def walk {m : ℕ} (hm : 0 < m) (start : Ratio) (j : ℕ) : Ratio :=
  (walkState hm start j).1

private theorem walk_sum {m : ℕ} (hm : 0 < m) (start : Ratio) (j : ℕ) (t : Thresholds m) :
    (walkState hm start j).2 t =
      ∑ i ∈ range j, increment ((t.1.val : ℝ)/m) ((t.2.val : ℝ)/m)
        (walk hm start i) (walk hm start (i+1)) := by
  induction j with
  | zero => simp [walkState]
  | succ j ih =>
    rw [sum_range_succ,← ih]
    rfl

private theorem walk_energy {m : ℕ} (hm : 0 < m) (start : Ratio) (j : ℕ) :
    energy (walkState hm start j).2 ≤ 4*(Fintype.card (Thresholds m) : ℝ)*(j : ℝ) := by
  induction j with
  | zero => simp [energy,walkState]
  | succ j ih =>
    have h := choose_energy hm (walkState hm start j).1 (walkState hm start j).2
    change energy (walkState hm start (j+1)).2 ≤
      4*(Fintype.card (Thresholds m) : ℝ)*((j+1 : ℕ) : ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    have he : energy (walkState hm start (j+1)).2 ≤
        energy (walkState hm start j).2 + 4*(Fintype.card (Thresholds m) : ℝ) := h
    linarith only [he,ih]

private theorem coordinate_bound {m : ℕ} (hm : 0 < m) (start : Ratio) (t : Thresholds m) :
    |(walkState hm start (m^4)).2 t| ≤ 4*(m : ℝ)^3 := by
  let s := (walkState hm start (m^4)).2
  have hs : (s t)^2 ≤ energy s := by
    unfold energy
    exact single_le_sum (fun u _ => sq_nonneg (s u)) (mem_univ t)
  have hcard : Fintype.card (Thresholds m) = (m+1)^2 := by simp [Thresholds,pow_two]
  have he := walk_energy hm start (m^4)
  rw [hcard] at he
  push_cast at he
  have hsq : |s t|^2 ≤ (2*((m : ℝ)+1)*(m : ℝ)^2)^2 := by
    rw [sq_abs]
    change energy s ≤ 4*((m : ℝ)+1)^2*(m : ℝ)^4 at he
    nlinarith only [hs,he]
  have h : |s t| ≤ 2*((m : ℝ)+1)*(m : ℝ)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hsq
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (sq_nonneg (m : ℝ))])

private noncomputable def rectangle (a b x y : ℝ) : ℝ :=
  hit (Int.fract x < a ∧ Int.fract (x*y) < b)

private theorem telescoping (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f i-f (i+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem walk_grid_discrepancy {m k l : ℕ} (hm : 0 < m) (hk : k ≤ m) (hl : l ≤ m)
    (start : Ratio) :
    |(∑ i ∈ range (m^4), rectangle ((k : ℝ)/m) ((l : ℝ)/m)
          (walk hm start i) (walk hm start (i+1))) -
        (m : ℝ)^4*(((k : ℝ)/m)*((l : ℝ)/m))| ≤ 5*(m : ℝ)^3 := by
  let n := m^4
  let a : ℝ := (k : ℝ)/m
  let b : ℝ := (l : ℝ)/m
  let t : Thresholds m := (⟨k,Nat.lt_succ_of_le hk⟩,⟨l,Nat.lt_succ_of_le hl⟩)
  let x := fun i => (walk hm start i : ℝ)
  have hstate : (∑ i ∈ range n, increment a b (x i) (x (i+1))) = (walkState hm start n).2 t :=
    (walk_sum hm start n t).symm
  have hsum : (∑ i ∈ range n, rectangle a b (x i) (x (i+1))) -
        (m : ℝ)^4*(a*b) =
      (walkState hm start n).2 t + b*(below a (x 0)-below a (x n)) := by
    calc
      _ = ∑ i ∈ range n, (rectangle a b (x i) (x (i+1))-a*b) := by
        rw [sum_sub_distrib]
        simp [n,nsmul_eq_mul]
      _ = ∑ i ∈ range n, (increment a b (x i) (x (i+1))+
          b*(below a (x i)-below a (x (i+1)))) := by
        exact sum_congr rfl fun i _ => increment_identity a b (x i) (x (i+1))
      _ = _ := by rw [sum_add_distrib,hstate,← mul_sum,telescoping]
  have hb := grid_fraction_bounds hm hl
  have hend : |b*(below a (x 0)-below a (x n))| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left hit_diff_le_one hb.1).trans (by simpa using hb.2)
  change |(∑ i ∈ range n, rectangle a b (x i) (x (i+1))) - (m : ℝ)^4*(a*b)| ≤ _
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add (coordinate_bound hm start t) hend).trans ?_)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ hmR
  linarith

private noncomputable def stageSeed : ℕ → Ratio
  | 0 => ⟨2,by norm_num,by norm_num⟩
  | k+1 => walk (Nat.succ_pos k) (stageSeed k) ((k+1)^4)

private noncomputable def ratios (n : ℕ) : ℝ :=
  let k := QuarticPrefix.stage n
  walk (Nat.succ_pos k) (stageSeed k) (n-QuarticPrefix.offset k)

private theorem ratios_range (n : ℕ) : 2 ≤ ratios n ∧ ratios n ≤ 7/2 :=
  (walk (Nat.succ_pos (QuarticPrefix.stage n)) (stageSeed (QuarticPrefix.stage n))
    (n-QuarticPrefix.offset (QuarticPrefix.stage n))).property

private theorem ratios_at_slot (k i : ℕ) (hi : i ≤ (k+1)^4) :
    ratios (QuarticPrefix.offset k+i) = (walk (Nat.succ_pos k) (stageSeed k) i : ℝ) := by
  by_cases h : i < (k+1)^4
  · have hs : QuarticPrefix.stage (QuarticPrefix.offset k+i) = k := by
      apply QuarticPrefix.stage_eq
      · omega
      · rw [QuarticPrefix.offset_succ]
        omega
    unfold ratios
    simp only [hs,Nat.add_sub_cancel_left]
  · have he : i = (k+1)^4 := by omega
    subst i
    rw [← QuarticPrefix.offset_succ]
    have hs : QuarticPrefix.stage (QuarticPrefix.offset (k+1)) = k+1 :=
      QuarticPrefix.stage_eq _ _ le_rfl (QuarticPrefix.offset_strict (Nat.lt_succ_self (k+1)))
    unfold ratios
    rw [hs]
    dsimp only
    rw [Nat.sub_self]
    rfl

private theorem stage_grid_error (k i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) :
    |(∑ n ∈ range ((k+1)^4), rectangle ((i : ℝ)/(k+1)) ((j : ℝ)/(k+1))
      (ratios (QuarticPrefix.offset k+n)) (ratios (QuarticPrefix.offset k+n+1))) -
      ((k : ℝ)+1)^4 * (((i : ℝ)/(k+1))*((j : ℝ)/(k+1)))| ≤ 5*((k : ℝ)+1)^3 := by
  let m := k+1
  let a : ℝ := (i : ℝ)/m
  let b : ℝ := (j : ℝ)/m
  have hsum :
      (∑ n ∈ range (m^4), rectangle a b (ratios (QuarticPrefix.offset k+n))
        (ratios (QuarticPrefix.offset k+n+1))) =
        ∑ n ∈ range (m^4), rectangle a b (walk (Nat.succ_pos k) (stageSeed k) n)
          (walk (Nat.succ_pos k) (stageSeed k) (n+1)) := by
    apply sum_congr rfl
    intro n hn
    have hn' : n < m^4 := mem_range.mp hn
    rw [add_assoc,ratios_at_slot k n (by exact hn'.le),ratios_at_slot k (n+1) (by exact hn')]
  have hmcast : (m : ℝ) = (k : ℝ)+1 := by simp [m]
  simp only [← hmcast]
  change |(∑ n ∈ range (m^4), rectangle a b (ratios (QuarticPrefix.offset k+n))
      (ratios (QuarticPrefix.offset k+n+1))) - (m : ℝ)^4*(a*b)| ≤ 5*(m : ℝ)^3
  rw [hsum]
  exact walk_grid_discrepancy (Nat.succ_pos k) hi hj (stageSeed k)

private theorem stage_error (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |(∑ n ∈ range ((k+1)^4), rectangle a b
      (ratios (QuarticPrefix.offset k+n)) (ratios (QuarticPrefix.offset k+n+1))) -
      ((k : ℝ)+1)^4*(a*b)| ≤ 7*((k : ℝ)+1)^3 := by
  let f : ℝ → ℝ → ℝ := fun u v => ∑ n ∈ range ((k+1)^4),
      rectangle u v (ratios (QuarticPrefix.offset k+n)) (ratios (QuarticPrefix.offset k+n+1))
  have hmono ⦃a b a' b' : ℝ⦄ (ha : a ≤ a') (hb : b ≤ b') : f a b ≤ f a' b' := by
    apply sum_le_sum
    intro n _
    unfold rectangle
    exact hit_mono (fun h => ⟨h.1.trans_le ha,h.2.trans_le hb⟩)
  have hgrid (i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) :
      |f ((i : ℝ)/((k+1 : ℕ) : ℝ)) ((j : ℝ)/((k+1 : ℕ) : ℝ)) -
        ((k+1 : ℕ) : ℝ)^4*(((i : ℝ)/((k+1 : ℕ) : ℝ))*((j : ℝ)/((k+1 : ℕ) : ℝ)))| ≤
          5*((k+1 : ℕ) : ℝ)^3 := by
    simpa [f] using stage_grid_error k i j hi hj
  simpa [f] using BracketGrid.extend_grid (Nat.succ_pos k) hmono hgrid ha ha' hb hb'

/-- A bounded sequence of real ratios with jointly equidistributed
fractional parts of its one-step and two-step ratios. -/
theorem exists_greedy_real_ratios :
    ∃ r : ℕ → ℝ, (∀ n, 2 ≤ r n ∧ r n ≤ 7/2) ∧
      jointlyUniformModOne r (fun n => r n*r (n+1)) := by
  refine ⟨ratios,ratios_range,?_⟩
  intro a b ha ha' hb hb'
  have hab : a*b ≤ 1 := by
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha' hb
      _ ≤ 1 := by simpa using hb'
  refine QuarticPrefix.prefix_converges (C := 7) (by norm_num) (fun _ => hit_bounds _)
    (mul_nonneg ha hb) hab ?_
  intro k
  simpa only [rectangle,add_assoc] using stage_error k ha ha' hb hb'

/-- A positive integer sequence whose successive ratios are bounded and
whose one-step and two-step fractional parts are jointly equidistributed.
It has a period (2^m) modulo every positive integer (m). -/
theorem exists_periodic_joint_integer_ratios :
    ∃ z : ℕ → ℕ, (∀ n, 0 < z n) ∧
      (∃ B : ℝ, ∀ n, (z (n+1) : ℝ)/z n ≤ B) ∧
      jointlyUniformModOne (fun n => (z (n+1) : ℝ)/z n) (fun n => (z (n+2) : ℝ)/z n) ∧
      ∀ m : ℕ, 0 < m → ∀ n : ℕ, z (n+2^m) ≡ z n [MOD m] := by
  obtain ⟨r,hr,hjoint⟩ := exists_greedy_real_ratios
  have hlo (n : ℕ) := (hr n).1
  have hhi (n : ℕ) := (hr n).2
  have hfirst := BoundedRatios.ratio_error_tendsTo_zero r hlo
  have hsecond := BoundedRatios.two_step_error_tendsTo_zero r hlo hhi
  refine ⟨BoundedRatios.integersFor r, ?_, ?_,
    jointlyUniform_of_vanishingRealError hjoint hfirst hsecond, BoundedRatios.integersFor_period r⟩
  · intro n
    exact (show 0 < 2^n by positivity).trans_le (BoundedRatios.integersFor_growth_error r hlo n).1
  · obtain ⟨E,hE⟩ := hfirst.bddAbove_range
    refine ⟨7/2+E,fun n => ?_⟩
    have he := hE (Set.mem_range_self n)
    linarith [hhi n]

/-- A periodic integer sequence modulo a specified modulus. -/
def PeriodicModulo (z : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, z (n+p) ≡ z n [MOD m]

/-- John C's joint nonperiodicity conjecture is false even when only
moduli greater than one are considered. -/
theorem joint_nonperiodicity_conjecture_false :
    ¬ (∀ z : ℕ → ℕ, (∀ n, 0 < z n) →
      (∃ B : ℝ, ∀ n, (z (n+1) : ℝ)/z n ≤ B) →
      jointlyUniformModOne (fun n => (z (n+1) : ℝ)/z n) (fun n => (z (n+2) : ℝ)/z n) →
      ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 1 < m → m.Coprime d → ¬ PeriodicModulo z m) := by
  intro H
  obtain ⟨z,hz,hbounded,huniform,hperiod⟩ := exists_periodic_joint_integer_ratios
  obtain ⟨d,hd,hbad⟩ := H z hz hbounded huniform
  have hcoprime : (d+1).Coprime d := by simp [Nat.coprime_self_add_left]
  exact hbad (d+1) (by omega) hcoprime ⟨2^(d+1),by positivity,hperiod (d+1) (by omega)⟩

end OMA.GreedyJoint

#print axioms OMA.GreedyJoint.exists_greedy_real_ratios
#print axioms OMA.GreedyJoint.exists_periodic_joint_integer_ratios
#print axioms OMA.GreedyJoint.joint_nonperiodicity_conjecture_false
