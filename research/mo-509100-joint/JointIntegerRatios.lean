import JointTransfer
import PeriodicRounding

/-!
# Periodic residues with jointly equidistributed integer ratios

This theorem combines the finite sample block construction with periodic
rounding. Its hypothesis is the existence of the conditional finite pair
samples specified in JointBlocks.
-/

namespace OMA.JointBlocks

open Filter Finset
open scoped Topology

private theorem bounded_of_vanishing_error {r q : ℕ → ℝ} {B : ℝ}
    (hr : ∀ n, r n ≤ B)
    (he : Tendsto (fun n => q n-r n) atTop (𝓝 0)) :
    ∃ B' : ℝ, ∀ n, q n ≤ B' := by
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.1 he) 1 zero_lt_one
  let S := ∑ i ∈ range N, |q i|
  have hS : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg (q i)
  refine ⟨max 0 (B+1)+S,?_⟩
  intro n
  by_cases hn : n < N
  · have hsmall : |q n| ≤ S := by
      exact single_le_sum (fun i _ => abs_nonneg (q i)) (mem_range.mpr hn)
    linarith [le_abs_self (q n), le_max_left (0 : ℝ) (B+1)]
  · have hd := hN n (le_of_not_gt hn)
    rw [Real.dist_eq,sub_zero,abs_lt] at hd
    linarith [hd.2, hr n, le_max_right (0 : ℝ) (B+1)]

/-- Given finite conditional pair samples, there is a positive integer
sequence with bounded successive ratios, joint uniformity of the one-step
and two-step fractional parts, and a period (2^m) modulo every (m>0). -/
theorem exists_periodic_integer_ratios (s : PairSamples) :
    ∃ z : ℕ → ℕ, (∀ n, 0 < z n) ∧
      (∃ B : ℝ, ∀ n, (z (n+1) : ℝ)/z n ≤ B) ∧
      jointlyUniformModOne (fun n => (z (n+1) : ℝ)/z n) (fun n => (z (n+2) : ℝ)/z n) ∧
      ∀ m : ℕ, 0 < m → ∀ n : ℕ, z (n+2^m) ≡ z n [MOD m] := by
  obtain ⟨r, hr, hjoint⟩ := exists_jointlyUniform s
  have hlo (n : ℕ) := (hr n).1
  have hhi (n : ℕ) := (hr n).2
  have hfirst := BoundedRatios.ratio_error_tendsTo_zero r hlo
  have hsecond := BoundedRatios.two_step_error_tendsTo_zero r hlo hhi
  refine ⟨BoundedRatios.integersFor r, ?_, bounded_of_vanishing_error hhi hfirst,
    jointlyUniform_of_vanishingRealError hjoint hfirst hsecond, BoundedRatios.integersFor_period r⟩
  intro n
  exact (show 0 < 2^n by positivity).trans_le (BoundedRatios.integersFor_growth_error r hlo n).1

end OMA.JointBlocks

#print axioms OMA.JointBlocks.exists_periodic_integer_ratios
