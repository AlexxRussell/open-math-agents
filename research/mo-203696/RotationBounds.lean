import Mathlib

/-! Cyclic evaluations of sets of base-b exponents. -/
namespace ZeroOneMultiples
open scoped BigOperators
open Finset

def repunit (b k : ℕ) : ℕ := ∑ i ∈ range k, b ^ i

def rotate (b k : ℕ) (s : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ s, b ^ ((i + t) % k)

private theorem pow_fold {b k n : ℕ} (hk : b ^ k ≡ 1 [MOD n]) (j : ℕ) :
    b ^ (j % k) ≡ b ^ j [MOD n] := by
  have h := (hk.pow (j / k)).mul_left (b ^ (j % k))
  simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using h.symm

theorem rotated_mod {b k n : ℕ} (hk : b ^ k ≡ 1 [MOD n])
    (s : Finset ℕ) (t : ℕ) : rotate b k s t ≡ (∑ i ∈ s, b ^ i) * b ^ t [MOD n] := by
  induction s using Finset.induction_on with
  | empty => simp [rotate, Nat.ModEq]
  | insert i s hi ih =>
    simp only [rotate, Finset.sum_insert hi, add_mul] at ih ⊢
    have hfold : b ^ ((i + t) % k) ≡ b ^ i * b ^ t [MOD n] := by
      simpa only [pow_add] using pow_fold hk (i+t)
    exact hfold.add ih

theorem sum_rotations (b k : ℕ) [NeZero k] (s : Finset ℕ) :
    ∑ t : Fin k, rotate b k s t.val = s.card * repunit b k := by
  simp only [rotate]
  rw [Finset.sum_comm]
  have h (i : ℕ) : (∑ t : Fin k, b ^ ((i+t.val) % k)) = repunit b k := by
    rw [repunit, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ t : Fin k, b ^ (((Fin.ofNat k i) + t).val) := by
        congr 1
        funext t
        rw [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]
      _ = _ := Equiv.sum_comp (Equiv.addLeft (Fin.ofNat k i)) (fun t : Fin k => b ^ t.val)
  simp only [h, Finset.sum_const, smul_eq_mul]

theorem weight_bound {b k c : ℕ} [NeZero k] (hb : 1 < b) (s : Finset ℕ) (hs : s.Nonempty)
    (hcycle : b ^ k ≡ 1 [MOD c * repunit b k])
    (hd : c * repunit b k ∣ ∑ i ∈ s, b ^ i) : k * c ≤ s.card := by
  have hpoint (t : Fin k) : c * repunit b k ≤ rotate b k s t.val := by
    have hpos : 0 < rotate b k s t.val :=
      Finset.sum_pos (fun i _ => pow_pos (by omega) _) hs
    have hdiv : c * repunit b k ∣ rotate b k s t.val :=
      Nat.modEq_zero_iff_dvd.mp ((rotated_mod hcycle s t.val).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)))
    exact Nat.le_of_dvd hpos hdiv
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hpoint t)
  simp only [sum_rotations, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Nat.mul_assoc] at h
  have hr : 0 < repunit b k := by
    apply Finset.sum_pos (fun i _ => pow_pos (by omega) _)
    exact Finset.nonempty_range_iff.mpr (NeZero.ne k)
  exact Nat.le_of_mul_le_mul_right h hr


private theorem repunit_add (b a k : ℕ) :
    repunit b (a+k) = repunit b a + b ^ a * repunit b k := by
  simp only [repunit, Finset.sum_range_add, pow_add, Finset.mul_sum]

private theorem smallest_by_weight {b : ℕ} (hb : 1 < b) (s : Finset ℕ) :
    repunit b s.card ≤ ∑ i ∈ s, b ^ i := by
  refine Finset.induction_on_max s (by simp [repunit]) ?_
  intro a t hmax ih
  have ha : a ∉ t := fun h => (lt_irrefl a) (hmax a h)
  have hcard : t.card ≤ a := by
    simpa using Finset.card_le_card (show t ⊆ range a from fun j hj => mem_range.mpr (hmax j hj))
  rw [card_insert_of_notMem ha, sum_insert ha, repunit, sum_range_succ]
  exact (Nat.add_le_add ih (Nat.pow_le_pow_right (by omega) hcard)).trans_eq (Nat.add_comm _ _)

private theorem base_cycle {b k c : ℕ} (hb : 1 < b) (hc : c ∣ b-1) :
    b ^ k ≡ 1 [MOD c * repunit b k] := by
  symm
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2
  rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ b) k, mul_comm c]
  exact mul_dvd_mul_left _ hc

private theorem witness_mod {b k c : ℕ} (hb : 1 < b) (hc : c ∣ b-1) (l : ℕ) :
    repunit b (k*l) ≡ l * repunit b k [MOD c * repunit b k] := by
  induction l with
  | zero => simp [repunit, Nat.ModEq]
  | succ l ih =>
    have hf := (base_cycle (k := k) hb hc).pow l
    rw [← pow_mul, one_pow] at hf
    rw [Nat.mul_succ, repunit_add, Nat.succ_mul]
    exact ih.add (by simpa using hf.mul_right (repunit b k))

/-- The least positive sum of distinct powers divisible by the repdigit c R_k is R_(kc). -/
theorem least_repdigit_multiple {b k c : ℕ} [NeZero k] (hb : 1 < b) (hc : c ∣ b-1) :
    c * repunit b k ∣ repunit b (k*c) ∧
    ∀ s : Finset ℕ, s.Nonempty → c * repunit b k ∣ ∑ i ∈ s, b ^ i →
      repunit b (k*c) ≤ ∑ i ∈ s, b ^ i := by
  constructor
  · exact Nat.modEq_zero_iff_dvd.mp ((witness_mod hb hc c).trans Nat.modulus_modEq_zero)
  · intro s hs hd
    have hw := weight_bound hb s hs (base_cycle hb hc) hd
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hw)
      (fun _ _ _ => Nat.zero_le _)).trans (smallest_by_weight hb s)

#print axioms least_repdigit_multiple
end ZeroOneMultiples
