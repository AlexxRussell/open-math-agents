import Mathlib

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

#print axioms OMA.ShiftedGrid.count_fract_shifted_grid
#print axioms OMA.ShiftedGrid.nextRatio_bounds
#print axioms OMA.ShiftedGrid.nextRatio_frac_count
#print axioms OMA.ShiftedGrid.nextRatio_product_count
