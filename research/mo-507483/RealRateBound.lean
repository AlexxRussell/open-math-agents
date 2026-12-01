import JatpilAllDegrees

/-!
# The bound for arbitrary distinct positive real rates

Approximate the rates by positive grid points with a common integer
denominator. Distinctness holds eventually and the residues converge.
-/

namespace OMA.AllPassGram

open Filter Set
open scoped BigOperators Topology

private noncomputable def gridNumerator (a : ℝ) (k : ℕ) : ℕ :=
  ⌊((k : ℝ) + 1) * a⌋₊

private theorem tendsto_grid_rate {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun k : ℕ => (gridNumerator a k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  let L := (k : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hN' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlarge : 1 / ε < L := by dsimp [L]; linarith
  have hm : 1 < ε * L := by linarith [(div_lt_iff₀ hε).mp hlarge]
  have hlow : (gridNumerator a k : ℝ) ≤ L * a :=
    Nat.floor_le (mul_nonneg hL.le ha)
  have hhigh : L * a < (gridNumerator a k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (gridNumerator a k : ℝ) / L ≤ a :=
    (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hlow)
  have hlt : a - ε < (gridNumerator a k : ℝ) / L :=
    (lt_div_iff₀ hL).mpr (by nlinarith only [hm, hhigh])
  change dist ((gridNumerator a k : ℝ) / L) a < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- The real-pole step response stays in the interval [-1,1] for all
finite lists of distinct positive real rates. -/
theorem real_rate_bound {n : ℕ} (a : Fin n → ℝ) (apos : ∀ i, 0 < a i)
    (ha : Function.Injective a) {t : ℝ} (ht : 0 ≤ t) :
    |stepResponse a (residue a) t| ≤ 1 := by
  let d (k : ℕ) (i : Fin n) := gridNumerator (a i) k
  let b (k : ℕ) (i : Fin n) := (d k i : ℝ) / ((k : ℝ) + 1)
  have hclose (i : Fin n) : Tendsto (fun k => b k i) atTop (𝓝 (a i)) :=
    tendsto_grid_rate (apos i).le
  have hpos : ∀ᶠ k in atTop, ∀ i, 0 < b k i :=
    eventually_all.mpr fun i => (hclose i).eventually (Ioi_mem_nhds (apos i))
  have hne : ∀ᶠ k in atTop, ∀ i j, i ≠ j → b k j ≠ b k i :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases h : i ≠ j
      · refine (((hclose j).sub (hclose i)).eventually_ne (sub_ne_zero.mpr (fun hh =>
          h (ha hh.symm)))).mono fun _ hk _ => sub_ne_zero.mp hk
      · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hres (i : Fin n) :
      Tendsto (fun k => residue (b k) i) atTop (𝓝 (residue a i)) := by
    unfold residue
    refine (tendsto_const_nhds.mul (hclose i)).mul <| tendsto_finsetProd _ fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact ((hclose i).add (hclose j)).div ((hclose j).sub (hclose i))
      (sub_ne_zero.mpr (fun h => hji (ha h)))
  have hlim : Tendsto (fun k => stepResponse (b k) (residue (b k)) t) atTop
      (𝓝 (stepResponse a (residue a) t)) := by
    unfold stepResponse
    refine tendsto_const_nhds.sub <| tendsto_finsetSum _ fun i _ => ?_
    exact ((hres i).div (hclose i) (apos i).ne').mul
      (Real.continuous_exp.continuousAt.tendsto.comp ((hclose i).neg.mul_const t))
  apply le_of_tendsto hlim.abs
  filter_upwards [hpos, hne] with k hkpos hkne
  have hbinj : Function.Injective (b k) := by
    intro i j he
    exact not_not.mp fun hij => hkne i j hij he.symm
  have hdinj : Function.Injective (d k) := by
    intro i j he
    apply hbinj
    simp only [b, he]
  exact rational_rate_bound_of_residue_sign residue_sign_of_strictMono (b k) hkpos hbinj
    (by positivity : 0 < (k : ℝ) + 1) (d k) hdinj (fun _ => rfl) t ht

end OMA.AllPassGram

#print axioms OMA.AllPassGram.real_rate_bound
