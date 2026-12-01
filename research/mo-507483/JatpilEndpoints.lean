
/-!
# Equality and strictness in Jatpil's bound

Append this file to the checked JatpilAllDegrees.lean before compiling. The
strict inequality uses the ordered-rate lemma local to that proof.
-/

namespace OMA.JatpilResidue

open OMA.AllPassGram OMA.S_mo_507483

theorem degree_zero (x : ℝ) : f 0 x = 1 := by
  simp [f]

theorem endpoint_zero (n : ℕ) : f n 0 = 1 := by
  unfold f
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [Real.zero_rpow (by positivity : (1 : ℝ) / (j : ℝ) ≠ 0), mul_zero]

theorem endpoint_one (n : ℕ) : f n 1 = (-1 : ℝ) ^ n := by
  rw [jatpil_eq_stepResponse n zero_lt_one, Real.log_one, neg_zero,
    residue_stepResponse_zero (rates n) (rates_pos n) (rates_injective n), Fintype.card_fin]

theorem abs_lt_one_of_interior {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) : |f n x| < 1 := by
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ n =>
    let a := rates (n+1)
    let d := factorialNumerator (n+1)
    let s := Tuple.sort a
    let apos := rates_pos (n+1)
    have hmono : StrictMono (a ∘ s) :=
      (Tuple.monotone_sort a).strictMono_of_injective ((rates_injective (n+1)).comp s.injective)
    rw [jatpil_eq_stepResponse (n+1) hx, ← stepResponse_reindex a s (-Real.log x)]
    exact ordered_rational_rate_bound (a ∘ s) (fun i => apos (s i)) hmono
      (by positivity : 0 < ((n+1).factorial : ℝ)) (d ∘ s)
      ((factorialNumerator_injective (n+1)).comp s.injective)
      (fun i => common_denominator (n+1) (s i))
      (residue_sign_of_strictMono (a ∘ s) (fun i => apos (s i)) hmono)
      (-Real.log x) (neg_pos.mpr (Real.log_neg hx hx1))

theorem abs_eq_one_iff_endpoint {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x)
    (hx1 : x ≤ 1) : |f n x| = 1 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro he
    rcases eq_or_lt_of_le hx with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hx1 with h' | h'
    · exact Or.inr h'
    exact ((abs_lt_one_of_interior hn h h').ne he).elim
  · rintro (rfl | rfl)
    · rw [endpoint_zero, abs_one]
    · rw [endpoint_one, abs_pow]
      simp

end OMA.JatpilResidue

#print axioms OMA.JatpilResidue.degree_zero
#print axioms OMA.JatpilResidue.endpoint_zero
#print axioms OMA.JatpilResidue.endpoint_one
#print axioms OMA.JatpilResidue.abs_lt_one_of_interior
#print axioms OMA.JatpilResidue.abs_eq_one_iff_endpoint
