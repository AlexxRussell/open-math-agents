import OMAStatements.S_mo_330178

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open OMA.S_mo_330178

/-!
The three-point specialization chain gives the obstruction. In any hypothetical
Noetherian spectrum with this chain, an element of the largest prime outside the
middle prime makes the largest prime minimal over a principal ideal. Its height
is at least two, contrary to Krull’s principal ideal theorem. Christopher Francis Tedd gives the same
example just before Proposition 1.41 in Ring constructions on spectral spaces.
https://pure.manchester.ac.uk/ws/portalfiles/portal/60831662/FULL_TEXT.PDF#page=48
-/

universe u

private abbrev Chain := WithLowerSet (ULift.{u} (Fin 3))

private def chainPoint (i : Fin 3) : Chain.{u} := WithLowerSet.toLowerSet (ULift.up i)

private theorem chainFinite : Finite Chain.{u} :=
  Finite.of_equiv (ULift.{u} (Fin 3)) WithLowerSet.toLowerSet

private theorem chainSpectral : SpectralSpace Chain.{u} := by
  let _ : Finite Chain.{u} := chainFinite
  let _ : T0Space Chain.{u} := ⟨by
    intro x y h
    rw [inseparable_iff_specializes_and, IsLowerSet.specializes_iff_le,
      IsLowerSet.specializes_iff_le] at h
    exact WithLowerSet.ofLowerSet.injective (le_antisymm h.1 h.2)⟩
  let _ : QuasiSober Chain.{u} := ⟨by
    intro S hS hclosed
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S
      (fun x => (WithLowerSet.ofLowerSet x).down) (Set.toFinite S) hS.nonempty
    refine ⟨a, ?_⟩
    change closure ({a} : Set Chain.{u}) = S
    rw [IsLowerSet.closure_singleton]
    exact Set.Subset.antisymm
      (fun b hb => (IsLowerSet.isClosed_iff_isUpper.mp hclosed) hb ha)
      (fun b hb => hmin b hb)⟩
  let _ : QuasiSeparatedSpace Chain.{u} :=
    ⟨fun U V _ _ _ _ => NoetherianSpace.isCompact (U ∩ V)⟩
  exact {
    toT0Space := inferInstance
    toCompactSpace := inferInstance
    toQuasiSober := inferInstance
    toQuasiSeparatedSpace := inferInstance
    toPrespectralSpace := inferInstance }

private theorem noChainSpectrum (R : Type u) [CommRing R] [IsNoetherianRing R]
    (e : Chain.{u} ≃ₜ PrimeSpectrum R) : False := by
  let p := e (chainPoint 0)
  let q := e (chainPoint 1)
  let m := e (chainPoint 2)
  have horder (i j : Fin 3) : e (chainPoint i) ≤ e (chainPoint j) ↔ i ≤ j := by
    rw [PrimeSpectrum.le_iff_specializes, e.isInducing.specializes_iff,
      IsLowerSet.specializes_iff_le]
    rfl
  have hpq : p < q := by
    exact lt_of_le_not_ge ((horder 0 1).mpr (by decide))
      (fun h => (by decide : ¬ (1 : Fin 3) ≤ 0) ((horder 1 0).mp h))
  have hqm : q < m := by
    exact lt_of_le_not_ge ((horder 1 2).mpr (by decide))
      (fun h => (by decide : ¬ (2 : Fin 3) ≤ 1) ((horder 2 1).mp h))
  obtain ⟨_, x, hxm, hxq⟩ := SetLike.lt_iff_le_and_exists.mp
    (show q.asIdeal < m.asIdeal from hqm)
  have hsurj : Function.Surjective (fun i : Fin 3 => e (chainPoint i)) :=
    e.surjective.comp (fun a => ⟨(WithLowerSet.ofLowerSet a).down, rfl⟩)
  have hmin : m.asIdeal ∈ (Ideal.span {x}).minimalPrimes := by
    refine ⟨⟨inferInstance, m.asIdeal.span_singleton_le_iff_mem.mpr hxm⟩, ?_⟩
    intro I hI _
    let r : PrimeSpectrum R := ⟨I, hI.1⟩
    have hxr : x ∈ r.asIdeal := I.span_singleton_le_iff_mem.mp hI.2
    obtain ⟨i, hi⟩ := hsurj r
    fin_cases i
    · have heq : p = r := hi
      rw [← heq] at hxr
      exact (hxq ((PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq.le hxr)).elim
    · have heq : q = r := hi
      rw [← heq] at hxr
      exact (hxq hxr).elim
    · have heq : m = r := hi
      exact (PrimeSpectrum.asIdeal_le_asIdeal m r).mpr heq.le
  have hupper := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (Ideal.span {x}) m.asIdeal hmin
  have hlowQ : 1 ≤ Order.height q := calc
    1 = 0 + 1 := (zero_add _).symm
    _ ≤ Order.height p + 1 := add_le_add_left (zero_le : 0 ≤ Order.height p) _
    _ ≤ Order.height q := Order.height_add_one_le hpq
  have hlowM : 2 ≤ Order.height m := calc
    2 = 1 + 1 := by norm_num
    _ ≤ Order.height q + 1 := add_le_add_left hlowQ _
    _ ≤ Order.height m := Order.height_add_one_le hqm
  rw [PrimeSpectrum.height_eq_orderHeight] at hupper
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hlowM.trans hupper)

private theorem noAffineLift : ¬ ∃ G : SpectralObject.{u} ⥤ AffineObject.{u},
    G ⋙ underlying = inclusion := by
  rintro ⟨G, hG⟩
  let _ : Finite Chain.{u} := chainFinite
  let X : SpectralObject.{u} := ⟨TopCat.of Chain.{u}, inferInstance, chainSpectral⟩
  obtain ⟨R, hR, ⟨e⟩⟩ := (G.obj X).presentation
  let _ : IsNoetherianRing R := hR
  have hX : Scheme.forgetToTop.obj (G.obj X).scheme = TopCat.of Chain.{u} :=
    congrArg (fun F : SpectralObject.{u} ⥤ TopCat.{u} => F.obj X) hG
  exact noChainSpectrum R ((TopCat.homeoOfIso (eqToIso hX).symm).trans (Scheme.homeoOfIso e))

theorem OMA.solution : type_of% @OMA.S_mo_330178.main := by
  exact noAffineLift
