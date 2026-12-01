import JatpilAllDegrees

/-!
# Exact root and critical-point counts for Jatpil’s polynomial

The proof uses the formal moment identity, sparse polynomial
interpolation, Descartes’ rule of signs, and Rolle’s theorem.
-/

namespace OMA.AllPassGram

open Polynomial MeasureTheory Set
open scoped BigOperators

/-- Ordinary polynomial for the all-pass response at a common denominator. -/
noncomputable def responsePoly {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℕ) : ℝ[X] :=
  1 + expPoly d (fun i => -(residue a i / a i))

theorem responsePoly_eval {n : ℕ} (a : Fin n → ℝ) {L : ℝ} (d : Fin n → ℕ)
    (ha : ∀ i, a i = (d i : ℝ)/L) (t : ℝ) :
    (responsePoly a d).eval (scaledExp L t) = stepResponse a (residue a) t := by
  have hav : (fun i => (d i : ℝ)/L) = a := (funext ha).symm
  rw [responsePoly, eval_add, eval_one, expPoly_eval d _ L t, hav]
  simp only [stepResponse, expSum, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem responsePoly_zero {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℕ)
    (hdpos : ∀ i, 0 < d i) : (responsePoly a d).eval 0 = 1 := by
  simp only [responsePoly, expPoly, eval_add, eval_one, eval_finsetSum, eval_monomial]
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [zero_pow (hdpos i).ne', mul_zero]

theorem responsePoly_support_card {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℕ) :
    (responsePoly a d).support.card ≤ n + 1 := by
  have hcard : (1:ℝ[X]).support.card = 1 := by
    rw [← pow_zero (X : ℝ[X]), support_X_pow, Finset.card_singleton]
  exact (Finset.card_le_card (support_add (p := (1:ℝ[X]))
    (q := expPoly d (fun i => -(residue a i / a i))))).trans
      ((Finset.card_union_le _ _).trans (by
        rw [hcard, add_comm]
        exact Nat.add_le_add_right (expPoly_support_card _ _) 1))

theorem responsePoly_derivative_support_card {n : ℕ} (a : Fin n → ℝ) (d : Fin n → ℕ) :
    (responsePoly a d).derivative.support.card ≤ n := by
  simp only [responsePoly, expPoly, derivative_add, derivative_one, zero_add, derivative_sum,
    derivative_monomial]
  exact expPoly_support_card (fun i => d i - 1) _

/-- Exactly `n` simple positive roots, all lying in the open unit interval. -/
theorem rational_response_roots {n : ℕ} (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    {L : ℝ} (hL : 0 < L) (d : Fin n → ℕ) (hd : Function.Injective d)
    (ha : ∀ i, a i = (d i : ℝ)/L) :
    let p := responsePoly a d
    let R := p.roots.filter (0 < ·)
    R.card = n ∧ R.Nodup ∧ ∀ x ∈ R, x ∈ Ioo (0:ℝ) 1 := by
  classical
  let p := responsePoly a d
  let R := p.roots.filter (0 < ·)
  change R.card = n ∧ R.Nodup ∧ ∀ x ∈ R, x ∈ Ioo (0:ℝ) 1
  have hdpos (i : Fin n) : 0 < d i := by
    have hi := apos i
    rw [ha i, div_pos_iff_of_pos_right hL] at hi
    exact_mod_cast hi
  have hP : p ≠ 0 := by
    intro h
    have h0 := responsePoly_zero a d hdpos
    change p.eval 0 = 1 at h0
    simp [h] at h0
  have hai : Function.Injective a := by
    intro i j h
    have hh : (d i : ℝ) / L = (d j : ℝ) / L := by simpa only [ha] using h
    field_simp [hL.ne'] at hh
    exact hd (by exact_mod_cast hh)
  let u : ℝ → ℝ := scaledExp L
  let g : ℝ → ℝ := stepResponse a (residue a)
  have hu_cont : Continuous u := by
    change Continuous (fun t : ℝ => Real.exp (-t/L))
    fun_prop
  have hsgn (t : ℝ) (_ht : 0 < t) : ∃ C : ℝ, 0 < C ∧ g t = C * p.eval (u t) := by
    exact ⟨1, one_pos, by rw [one_mul]; exact (responsePoly_eval a d ha t).symm⟩
  have he (i : Fin n) (t : ℝ) : u t ^ d i = Real.exp (-a i*t) := by
    rw [ha i]
    exact scaledExp_pow L t (d i)
  have hlo := Jatpil.sparse_moments_force_odd_roots p hP u g hu_cont (scaledExp_mapsTo hL)
    (scaledExp_surjOn hL) hsgn d hd (fun i => by
      simp_rw [he i]
      exact weighted_stepResponse_integrable a apos (apos i)) (fun i => by
      simp_rw [he i]
      exact stepResponse_moment_zero a apos hai i)
  have hhi := Jatpil.sparse_positive_roots p
  rw [Multiset.countP_eq_card_filter] at hhi
  change R.card ≤ p.support.card - 1 at hhi
  have hsup : p.support.card ≤ n+1 := responsePoly_support_card a d
  have hsub : Jatpil.oddRoots p ⊆ R.toFinset := by
    intro x hx
    obtain ⟨hxr,_⟩ := Jatpil.mem_oddRoots.mp hx
    exact Multiset.mem_toFinset.mpr <| Multiset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1, hxr.1⟩
  have hs := Finset.card_le_card hsub
  have hRs := Multiset.toFinset_card_le R
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), ?_⟩
  intro x hx
  have hrp : x ∈ R.toFinset := Multiset.mem_toFinset.mpr hx
  rw [← heq] at hrp
  exact (Jatpil.mem_oddRoots.mp hrp).1

/-- The roots and stationary points of a rational-rate response interlace,
and all stationary points are simple. -/
theorem rational_response_critical {n : ℕ} (a : Fin (n+1) → ℝ) (apos : ∀ i, 0 < a i)
    {L : ℝ} (hL : 0 < L) (d : Fin (n+1) → ℕ) (hd : Function.Injective d)
    (ha : ∀ i, a i = (d i : ℝ)/L) :
    let p := responsePoly a d
    ∃ z : Fin (n+1) → ℝ, ∃ c : Fin n → ℝ,
      StrictMono z ∧ StrictMono c ∧ (∀ i, z i ∈ Ioo (0:ℝ) 1 ∧ p.eval (z i) = 0) ∧
      (∀ i, z i.castSucc < c i ∧ c i < z i.succ ∧ p.derivative.eval (c i) = 0) ∧
      (∀ x : ℝ, 0 < x → p.derivative.eval x = 0 → ∃! i, c i = x) ∧
      (p.derivative.roots.filter (0 < ·)).Nodup := by
  classical
  let p := responsePoly a d
  let R := p.roots.filter (0 < ·)
  obtain ⟨hc, hnodup, hmem⟩ := rational_response_roots a apos hL d hd ha
  change R.card = n+1 at hc
  change R.Nodup at hnodup
  change ∀ x ∈ R, x ∈ Ioo (0:ℝ) 1 at hmem
  have hRc : R.toFinset.card = n+1 := (Multiset.toFinset_card_of_nodup hnodup).trans hc
  let z := R.toFinset.orderEmbOfFin hRc
  have hzmem (i : Fin (n+1)) : z i ∈ R := Multiset.mem_toFinset.mp
    (Finset.orderEmbOfFin_mem R.toFinset hRc i)
  have hz_root (i : Fin (n+1)) : p.eval (z i) = 0 :=
    isRoot_of_mem_roots (Multiset.mem_filter.mp (hzmem i)).1
  have hpD : p.derivative ≠ 0 := by
    intro h
    have he := eq_C_of_derivative_eq_zero h
    have hz := hz_root 0
    rw [he, eval_C] at hz
    have hp0 : p.eval 0 = 1 := responsePoly_zero a d (fun i => by
      have hi := apos i
      rw [ha i, div_pos_iff_of_pos_right hL] at hi
      exact_mod_cast hi)
    rw [he, eval_C, hz] at hp0
    norm_num at hp0
  obtain ⟨c,hmono,hgap,hex,hs⟩ := Jatpil.sparse_rolle_interlacing p z z.strictMono
    (fun i => (hmem _ (hzmem i)).1) hz_root hpD (responsePoly_derivative_support_card a d)
  exact ⟨z,c,z.strictMono,hmono, fun i => ⟨hmem _ (hzmem i), hz_root i⟩, hgap,hex,hs⟩

end OMA.AllPassGram

namespace OMA.JatpilResidue

open Polynomial OMA.AllPassGram OMA.S_mo_507483
open scoped BigOperators

/-- The ordinary polynomial obtained by substituting x = t^(n!) in Jatpil’s sum. -/
noncomputable def jatpilPoly (n : ℕ) : ℝ[X] :=
  1 + ∑ j ∈ Finset.Icc 1 n, monomial (n.factorial / j) (k n j : ℝ)

theorem responsePoly_eq_jatpilPoly (n : ℕ) :
    responsePoly (rates n) (factorialNumerator n) = jatpilPoly n := by
  simp only [responsePoly, expPoly, jatpilPoly, factorialNumerator]
  congr 1
  refine Finset.sum_bij (fun (i : Fin n) _ => i.val+1)
    (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j-1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro i _
    have h := congrFun (coefficients_eq_residue n) i
    change -(k n (i.val+1) : ℝ) * rates n i = residue (rates n) i at h
    rw [← h, mul_div_cancel_right₀ _ (rates_pos n i).ne', neg_neg]

theorem jatpilPoly_eval (n : ℕ) (t : ℝ) :
    (jatpilPoly n).eval t = 1 + ∑ j ∈ Finset.Icc 1 n, (k n j : ℝ) * t ^ (n.factorial / j) := by
  simp [jatpilPoly, eval_finsetSum, eval_monomial]

/-- Every positive root of the original ordinary polynomial is simple and
interior, and there are exactly as many as the number of reciprocal rates. -/
theorem jatpilPoly_roots (n : ℕ) :
    let R := (jatpilPoly n).roots.filter (0 < ·)
    R.card = n ∧ R.Nodup ∧ ∀ x ∈ R, x ∈ Set.Ioo (0:ℝ) 1 := by
  have h := rational_response_roots (rates n) (rates_pos n)
    (show 0 < (n.factorial:ℝ) by positivity) (factorialNumerator n)
    (factorialNumerator_injective n) (common_denominator n)
  simpa only [responsePoly_eq_jatpilPoly] using h

/-- The original ordinary polynomial has one simple stationary point in each
consecutive root gap, and these exhaust its positive stationary points. -/
theorem jatpilPoly_critical (n : ℕ) :
    let p := jatpilPoly (n+1)
    ∃ z : Fin (n+1) → ℝ, ∃ c : Fin n → ℝ,
      StrictMono z ∧ StrictMono c ∧ (∀ i, z i ∈ Set.Ioo (0:ℝ) 1 ∧ p.eval (z i) = 0) ∧
      (∀ i, z i.castSucc < c i ∧ c i < z i.succ ∧ p.derivative.eval (c i) = 0) ∧
      (∀ x : ℝ, 0 < x → p.derivative.eval x = 0 → ∃! i, c i = x) ∧
      (p.derivative.roots.filter (0 < ·)).Nodup := by
  have h := rational_response_critical (rates (n+1)) (rates_pos (n+1))
    (show 0 < ((n+1).factorial:ℝ) by positivity) (factorialNumerator (n+1))
    (factorialNumerator_injective (n+1)) (common_denominator (n+1))
  simpa only [responsePoly_eq_jatpilPoly] using h

end OMA.JatpilResidue

#print axioms OMA.JatpilResidue.jatpilPoly_roots
#print axioms OMA.JatpilResidue.jatpilPoly_critical
