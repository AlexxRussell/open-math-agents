import Mathlib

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

end BoundedRatios

#print axioms BoundedRatios.periodic_mod_every_integer
