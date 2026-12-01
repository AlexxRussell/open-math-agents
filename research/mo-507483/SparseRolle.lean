import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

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

#print axioms OMA.Jatpil.sparse_positive_roots
#print axioms OMA.Jatpil.sparse_rolle_interlacing
