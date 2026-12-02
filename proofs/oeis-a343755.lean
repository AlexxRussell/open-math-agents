import OMAStatements.S_oeis_a343755
import Mathlib

/-! Connected components of the complement of finitely many real affine hyperplanes. -/


namespace OMA.LineSignCells

open Set

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points lying on none of the affine hyperplanes of the family. -/
def complement (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) : Set E :=
  {x | ∀ i, L i x ≠ b i}

/-- The intersection of the open half-spaces specified by a Boolean pattern. -/
def signCell (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (s : ι → Bool) : Set E :=
  {x | ∀ i, if s i then b i < L i x else L i x < b i}

/-- The signs of the affine equations at a point. -/
noncomputable def pattern (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) : ι → Bool :=
  fun i => decide (b i < L i x)

variable (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ)

private theorem signCell_eq_iInter (s : ι → Bool) :
    signCell L b s = ⋂ i, L i ⁻¹' (if s i then Ioi (b i) else Iio (b i)) := by
  ext x
  simp only [signCell, mem_ofPred_eq, mem_iInter, mem_preimage]
  apply forall_congr'
  intro i
  split <;> simp_all

theorem convex_signCell (s : ι → Bool) : Convex ℝ (signCell L b s) := by
  rw [signCell_eq_iInter]
  apply convex_iInter
  intro i
  split
  · exact (convex_Ioi (b i)).linear_preimage (L i).toLinearMap
  · exact (convex_Iio (b i)).linear_preimage (L i).toLinearMap

theorem isOpen_signCell [Finite ι] (s : ι → Bool) : IsOpen (signCell L b s) := by
  rw [signCell_eq_iInter]
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_Ioi.preimage (L i).continuous
  · exact isOpen_Iio.preimage (L i).continuous

theorem signCell_subset_complement (s : ι → Bool) : signCell L b s ⊆ complement L b := by
  intro x hx i
  have hi := hx i
  split at hi
  · exact (ne_of_lt hi).symm
  · exact ne_of_lt hi

theorem mem_signCell_pattern {x : E} (hx : x ∈ complement L b) :
    x ∈ signCell L b (pattern L b x) := by
  intro i
  by_cases hi : b i < L i x
  · simp [pattern, hi]
  · have hn := lt_of_le_of_ne (le_of_not_gt hi) (hx i)
    simp [pattern, hi, hn]

/-- In the complement, the signs at a point determine its entire connected component. -/
theorem connectedComponentIn_eq_signCell {x : E} (hx : x ∈ complement L b) :
    connectedComponentIn (complement L b) x = signCell L b (pattern L b x) := by
  apply Subset.antisymm
  · intro y hy i
    have hpre : IsPreconnected (L i '' connectedComponentIn (complement L b) x) :=
      isPreconnected_connectedComponentIn.image _ (L i).continuous.continuousOn
    have hxm : L i x ∈ L i '' connectedComponentIn (complement L b) x :=
      ⟨x, mem_connectedComponentIn hx, rfl⟩
    have hym : L i y ∈ L i '' connectedComponentIn (complement L b) x := ⟨y, hy, rfl⟩
    have hb : b i ∉ L i '' connectedComponentIn (complement L b) x := by
      rintro ⟨z, hz, he⟩
      exact (connectedComponentIn_subset (complement L b) x hz i) he
    by_cases hi : b i < L i x
    · simp only [pattern, decide_eq_true_eq, hi, if_true]
      by_contra! hn
      exact hb (hpre.ordConnected.out hym hxm ⟨hn, hi.le⟩)
    · have hle := le_of_not_gt hi
      simp only [pattern, decide_eq_true_eq, hi, if_false]
      by_contra! hn
      exact hb (hpre.ordConnected.out hxm hym ⟨hle, hn⟩)
  · exact (convex_signCell L b _).isPreconnected.subset_connectedComponentIn
      (mem_signCell_pattern L b hx) (signCell_subset_complement L b _)

/-- The nonempty connected components of the complement. -/
def regions : Set (Set E) :=
  {R | ∃ x ∈ complement L b, R = connectedComponentIn (complement L b) x}

theorem regions_eq_signCells :
    regions L b = signCell L b '' {s | (signCell L b s).Nonempty} := by
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pattern L b x, ⟨x, mem_signCell_pattern L b hx⟩,
      (connectedComponentIn_eq_signCell L b hx).symm⟩
  · rintro ⟨s, ⟨x, hx⟩, rfl⟩
    have hx' := signCell_subset_complement L b s hx
    refine ⟨x, hx', ?_⟩
    rw [connectedComponentIn_eq_signCell L b hx']
    congr 1
    funext i
    have hi := hx i
    cases hs : s i with
    | false =>
      simp only [hs, Bool.false_eq_true, if_false] at hi
      simp [pattern, not_lt.mpr hi.le]
    | true =>
      simp only [hs, if_true] at hi
      simp [pattern, hi]

theorem regions_finite [Finite ι] : (regions L b).Finite := by
  rw [regions_eq_signCells]
  exact (Set.toFinite _).image _

end OMA.LineSignCells

/-! Counting the unbounded regions of a finite arrangement of nonvertical lines. -/


namespace OMA.LineArrangement

open Set

variable {ι : Type*} [Fintype ι]

/-- The signs that can occur simultaneously above or below finitely many ordinates. -/
def cuts (v : ι → ℝ) : Set (ι → Bool) :=
  {s | ∃ y : ℝ, ∀ i, if s i then v i < y else y < v i}

private theorem finite_upper (v : ι → ℝ) : ∃ y, ∀ i, v i < y := by
  obtain ⟨z, hz⟩ := (Set.finite_range v).bddAbove
  exact ⟨z + 1, fun i => (hz ⟨i, rfl⟩).trans_lt (by linarith)⟩

private theorem finite_lower (v : ι → ℝ) : ∃ y, ∀ i, y < v i := by
  obtain ⟨z, hz⟩ := (Set.finite_range v).bddBelow
  exact ⟨z - 1, fun i => (show z - 1 < z by linarith).trans_le (hz ⟨i, rfl⟩)⟩

/-- A cut exists exactly when all its lower ordinates precede all its upper ones. -/
theorem mem_cuts_iff (v : ι → ℝ) (s : ι → Bool) :
    s ∈ cuts v ↔ ∀ i j, s i = true → s j = false → v i < v j := by
  classical
  constructor
  · rintro ⟨y, hy⟩ i j hi hj
    have h₁ : v i < y := by simpa only [hi, if_true] using hy i
    have h₂ : y < v j := by simpa only [hj, Bool.false_eq_true, if_false] using hy j
    exact h₁.trans h₂
  · intro hs
    let P := Finset.univ.filter fun i => s i = true
    let N := Finset.univ.filter fun i => s i = false
    by_cases hP : P.Nonempty
    · by_cases hN : N.Nonempty
      · obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image P v hP
        obtain ⟨n, hn, hnm⟩ := Finset.exists_min_image N v hN
        have hp' : s p = true := (Finset.mem_filter.mp hp).2
        have hn' : s n = false := (Finset.mem_filter.mp hn).2
        have hpn := hs p n hp' hn'
        refine ⟨(v p + v n) / 2, fun i => ?_⟩
        cases hi : s i with
        | false =>
          simp only [Bool.false_eq_true, if_false]
          have h := hnm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          linarith
        | true =>
          simp only [if_true]
          have h := hpm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          linarith
      · obtain ⟨y, hy⟩ := finite_upper v
        refine ⟨y, fun i => ?_⟩
        have hi : s i = true := by
          cases h : s i with
          | false => exact (hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).elim
          | true => rfl
        simpa only [hi, if_true] using hy i
    · obtain ⟨y, hy⟩ := finite_lower v
      refine ⟨y, fun i => ?_⟩
      have hi : s i = false := by
        cases h : s i with
        | false => rfl
        | true => exact (hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).elim
      simpa only [hi, Bool.false_eq_true, if_false] using hy i

/-- A cut is encoded by the greatest lower ordinate, if one exists. -/
noncomputable def cutCode (v : ι → ℝ) : Option ι → ι → Bool
  | none => fun _ => false
  | some p => fun i => decide (v i ≤ v p)

theorem cuts_eq_range (v : ι → ℝ) : cuts v = Set.range (cutCode v) := by
  classical
  ext s
  rw [mem_cuts_iff]
  constructor
  · intro hs
    let P := Finset.univ.filter fun i => s i = true
    by_cases hP : P.Nonempty
    · obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image P v hP
      have hp' : s p = true := (Finset.mem_filter.mp hp).2
      refine ⟨some p, funext fun i => ?_⟩
      cases hi : s i with
      | false => simp [cutCode, not_le_of_gt (hs p i hp' hi)]
      | true => simp [cutCode, hpm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
    · refine ⟨none, funext fun i => ?_⟩
      cases hi : s i with
      | false => rfl
      | true => exact (hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
  · rintro ⟨p, rfl⟩ i j hi hj
    cases p with
    | none => simp [cutCode] at hi
    | some p =>
      have hi' : v i ≤ v p := by simpa [cutCode] using hi
      have hj' : v p < v j := by simpa [cutCode, not_le] using hj
      exact hi'.trans_lt hj'

omit [Fintype ι] in
theorem cutCode_injective {v : ι → ℝ} (hv : Function.Injective v) :
    Function.Injective (cutCode v) := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q => simpa [cutCode] using congrFun hpq q
  | some p =>
    cases q with
    | none => simpa [cutCode] using congrFun hpq p
    | some q =>
      have hp : v p ≤ v q := by simpa [cutCode] using (congrFun hpq p).symm
      have hq : v q ≤ v p := by simpa [cutCode] using congrFun hpq q
      exact congrArg some (hv (le_antisymm hp hq))

theorem ncard_cuts {v : ι → ℝ} (hv : Function.Injective v) :
    (cuts v).ncard = Fintype.card ι + 1 := by
  rw [cuts_eq_range, Set.ncard_range_of_injective (cutCode_injective hv),
    Nat.card_eq_fintype_card, Fintype.card_option]

def ordinate (a b : ι → ℝ) (x : ℝ) (i : ι) := a i * x + b i

omit [Fintype ι] in
private theorem abs_sub_lt_mul_right (a b : ι → ℝ) {R x : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : R < x)
    {i j : ι} (hij : a i ≠ a j) : |b i - b j| < |a i - a j| * x :=
  (h i j hij).trans (mul_lt_mul_of_pos_left hx (abs_pos.mpr (sub_ne_zero.mpr hij)))

omit [Fintype ι] in
private theorem right_lt_iff (a b : ι → ℝ) {R x : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : R < x)
    (i j : ι) : ordinate a b x i < ordinate a b x j ↔
      a i < a j ∨ (a i = a j ∧ b i < b j) := by
  by_cases he : a i = a j
  · simp [ordinate, he]
  by_cases hl : a i < a j
  · have hp := abs_sub_lt_mul_right a b h hx he
    rw [abs_of_neg (sub_neg.mpr hl)] at hp
    have hc : ordinate a b x i < ordinate a b x j := by
      unfold ordinate
      linarith [le_abs_self (b i - b j)]
    simp [hl, hc]
  · have hp := abs_sub_lt_mul_right a b h hx he
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hl) (fun h' => he h'.symm)))] at hp
    have hc : ordinate a b x j < ordinate a b x i := by
      unfold ordinate
      linarith [neg_abs_le (b i - b j)]
    simp [hl, he, not_lt_of_gt hc]

omit [Fintype ι] in
private theorem left_lt_iff (a b : ι → ℝ) {R x : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : x < -R)
    (i j : ι) : ordinate a b x i < ordinate a b x j ↔
      a j < a i ∨ (a i = a j ∧ b i < b j) := by
  have hneg (i j : ι) (hij : -a i ≠ -a j) :
      |b i - b j| < |-a i - -a j| * R := by
    rw [show -a i - -a j = -(a i - a j) by ring, abs_neg]
    exact h i j (fun h' => hij (congrArg Neg.neg h'))
  simpa [ordinate] using right_lt_iff (fun k => -a k) b hneg (show R < -x by linarith) i j

theorem exists_crossing_bound (a b : ι → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R := by
  let f (ij : ι × ι) : ℝ := |b ij.1 - b ij.2| / |a ij.1 - a ij.2|
  obtain ⟨r, hr⟩ := finite_upper f
  refine ⟨max r 0, le_max_right _ _, fun i j hij => ?_⟩
  have ht : |b i - b j| / |a i - a j| < max r 0 :=
    (hr (i, j)).trans_le (le_max_left _ _)
  have hp := abs_pos.mpr (sub_ne_zero.mpr hij)
  simpa [mul_comm] using (div_lt_iff₀ hp).mp ht

theorem right_cuts_stable (a b : ι → ℝ) {R x y : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : R < x) (hy : R < y) :
    cuts (ordinate a b x) = cuts (ordinate a b y) := by
  ext s
  simp only [mem_cuts_iff, right_lt_iff a b h hx, right_lt_iff a b h hy]

theorem left_cuts_stable (a b : ι → ℝ) {R x y : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : x < -R) (hy : y < -R) :
    cuts (ordinate a b x) = cuts (ordinate a b y) := by
  ext s
  simp only [mem_cuts_iff, left_lt_iff a b h hx, left_lt_iff a b h hy]

omit [Fintype ι] in
private theorem ordinate_injective {a b : ι → ℝ} {x : ℝ}
    (hab : Function.Injective fun i => (a i, b i))
    (h : ∀ i j, ordinate a b x i < ordinate a b x j ↔
      (a i < a j ∨ a i = a j ∧ b i < b j)) :
    Function.Injective (ordinate a b x) := by
  intro i j hij
  have h₁ : ¬ (a i < a j ∨ a i = a j ∧ b i < b j) :=
    mt (h i j).mpr (not_lt_of_ge hij.ge)
  have h₂ : ¬ (a j < a i ∨ a j = a i ∧ b j < b i) :=
    mt (h j i).mpr (not_lt_of_ge hij.le)
  apply hab
  exact Prod.ext (by grind) (by grind)

omit [Fintype ι] in
theorem right_ordinate_injective {a b : ι → ℝ} {R x : ℝ}
    (hab : Function.Injective fun i => (a i, b i))
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : R < x) :
    Function.Injective (ordinate a b x) :=
  ordinate_injective hab (right_lt_iff a b h hx)

omit [Fintype ι] in
theorem left_ordinate_injective {a b : ι → ℝ} {R x : ℝ}
    (hab : Function.Injective fun i => (a i, b i))
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) (hx : x < -R) :
    Function.Injective (ordinate a b x) := by
  have hneg : Function.Injective fun i => (-a i, b i) := by
    intro i j hij
    have hi : -a i = -a j := congrArg Prod.fst hij
    have hj : b i = b j := congrArg (fun p : ℝ × ℝ => p.2) hij
    apply hab
    exact Prod.ext (neg_inj.mp hi) hj
  have hi := ordinate_injective (a := fun i => -a i) (x := -x) hneg (fun i j => by
    simpa [ordinate] using left_lt_iff a b h hx i j)
  have he : ordinate (fun i => -a i) b (-x) = ordinate a b x := by
    funext i
    simp [ordinate]
  rwa [he] at hi

theorem cuts_inter_eq_pair (a b : ι → ℝ) {R x y : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R)
    (hx : R < x) (hy : y < -R) (hslopes : ∃ i j, a i ≠ a j) :
    cuts (ordinate a b x) ∩ cuts (ordinate a b y) = {fun _ => true, fun _ => false} := by
  ext s
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs₁' := (mem_cuts_iff _ _).mp hs₁
    have hs₂' := (mem_cuts_iff _ _).mp hs₂
    have he (i j : ι) (hi : s i = true) (hj : s j = false) : a i = a j := by
      have hl := (right_lt_iff a b h hx i j).mp (hs₁' i j hi hj)
      have hr := (left_lt_iff a b h hy i j).mp (hs₂' i j hi hj)
      rcases hl with hl | hl <;> rcases hr with hr | hr <;> grind
    by_cases htrue : s = fun _ => true
    · exact Or.inl htrue
    by_cases hfalse : s = fun _ => false
    · exact Or.inr hfalse
    exfalso
    obtain ⟨p, hp⟩ : ∃ p, s p = true := by
      contrapose! hfalse
      exact funext fun i => Bool.eq_false_of_not_eq_true (hfalse i)
    obtain ⟨n, hn⟩ : ∃ n, s n = false := by
      contrapose! htrue
      exact funext fun i => Bool.eq_true_of_not_eq_false (htrue i)
    have hsame (i : ι) : a i = a p := by
      cases hi : s i with
      | true => exact (he i n hi hn).trans (he p n hp hn).symm
      | false => exact (he p i hp hi).symm
    obtain ⟨i, j, hij⟩ := hslopes
    exact hij ((hsame i).trans (hsame j).symm)
  · intro hs
    rcases hs with hs | hs <;> subst s <;> simp [mem_cuts_iff]

/-- The linear form whose affine level set is the graph of the corresponding line. -/
noncomputable def graphLinear (a : ι → ℝ) (i : ι) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - a i • ContinuousLinearMap.fst ℝ ℝ ℝ

omit [Fintype ι] in
@[simp] theorem graphLinear_apply (a : ι → ℝ) (i : ι) (p : ℝ × ℝ) :
    graphLinear a i p = p.2 - a i * p.1 := by
  simp [graphLinear, smul_eq_mul]

omit [Fintype ι] in
private theorem mem_graphCell_iff (a b : ι → ℝ) (s : ι → Bool) (p : ℝ × ℝ) :
    p ∈ LineSignCells.signCell (graphLinear a) b s ↔
      ∀ i, if s i then ordinate a b p.1 i < p.2 else p.2 < ordinate a b p.1 i := by
  unfold LineSignCells.signCell
  apply forall_congr'
  intro i
  split <;> simp only [graphLinear_apply, ordinate] <;> constructor <;> intro h <;> linarith

theorem unbounded_signCell_iff (a b : ι → ℝ) (s : ι → Bool) {R : ℝ}
    (h : ∀ i j, a i ≠ a j → |b i - b j| < |a i - a j| * R) :
    ¬ Bornology.IsBounded (LineSignCells.signCell (graphLinear a) b s) ↔
      s ∈ cuts (ordinate a b (R + 1)) ∪ cuts (ordinate a b (-R - 1)) := by
  let U := LineSignCells.signCell (graphLinear a) b s
  have hright : R < R + 1 := by linarith
  have hleft : -R - 1 < -R := by linarith
  constructor
  · contrapose!
    intro hs
    have hpos : s ∉ cuts (ordinate a b (R + 1)) := fun hp => hs (Or.inl hp)
    have hneg : s ∉ cuts (ordinate a b (-R - 1)) := fun hn => hs (Or.inr hn)
    obtain ⟨i, hi⟩ : ∃ i, s i = true := by
      by_contra! hnone
      apply hpos
      rw [mem_cuts_iff]
      exact fun i _ hi _ => (hnone i hi).elim
    obtain ⟨j, hj⟩ : ∃ j, s j = false := by
      by_contra! hnone
      apply hpos
      rw [mem_cuts_iff]
      exact fun _ j _ hj => (hnone j hj).elim
    let C (k : ι) := |a k| * R + |b k|
    refine isBounded_iff_forall_norm_le.mpr ⟨max R (max (C i) (C j)), fun p hp => ?_⟩
    have hpts := (mem_graphCell_iff a b s p).mp hp
    have habs : |p.1| ≤ R := by
      rw [abs_le]
      constructor
      · by_contra! hx
        apply hneg
        rw [left_cuts_stable a b h hleft hx]
        exact ⟨p.2, hpts⟩
      · by_contra! hx
        apply hpos
        rw [right_cuts_stable a b h hright hx]
        exact ⟨p.2, hpts⟩
    have ho (k : ι) : |ordinate a b p.1 k| ≤ C k := by
      calc
        _ ≤ |a k * p.1| + |b k| := abs_add_le _ _
        _ ≤ C k := by
          rw [abs_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_left habs (abs_nonneg _)) _
    have hylo : ordinate a b p.1 i < p.2 := by simpa only [hi, if_true] using hpts i
    have hyhi : p.2 < ordinate a b p.1 j := by
      simpa only [hj, Bool.false_eq_true, if_false] using hpts j
    rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨habs.trans (le_max_left _ _), abs_le.mpr ⟨?_, ?_⟩⟩
    · have hc : C i ≤ max R (max (C i) (C j)) := (le_max_left _ _).trans (le_max_right _ _)
      exact (neg_le_neg hc).trans (((abs_le.mp (ho i)).1).trans hylo.le)
    · have hc : C j ≤ max R (max (C i) (C j)) := (le_max_right _ _).trans (le_max_right _ _)
      exact hyhi.le.trans (((abs_le.mp (ho j)).2).trans hc)
  · intro hs hbound
    obtain ⟨C, hC⟩ := hbound.exists_norm_le
    rcases hs with hs | hs
    · let x := max R C + 1
      have hx : R < x := (le_max_left R C).trans_lt (by dsimp [x]; linarith)
      have hCx : C < x := (le_max_right R C).trans_lt (by dsimp [x]; linarith)
      rw [right_cuts_stable a b h hright hx] at hs
      obtain ⟨y, hy⟩ := hs
      have hxy : (x, y) ∈ U := (mem_graphCell_iff a b s _).mpr hy
      have hnorm : |x| ≤ C := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (x, y)).trans (hC _ hxy)
      exact (not_le_of_gt hCx) (le_abs_self x |>.trans hnorm)
    · let x := min (-R) (-C) - 1
      have hx : x < -R := (show x < min (-R) (-C) by dsimp [x]; linarith).trans_le (min_le_left _ _)
      have hCx : C < -x := by
        have hh : x < -C := (show x < min (-R) (-C) by dsimp [x]; linarith).trans_le (min_le_right _ _)
        linarith
      rw [left_cuts_stable a b h hleft hx] at hs
      obtain ⟨y, hy⟩ := hs
      have hxy : (x, y) ∈ U := (mem_graphCell_iff a b s _).mpr hy
      have hnorm : |x| ≤ C := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (x, y)).trans (hC _ hxy)
      exact (not_le_of_gt hCx) (neg_le_abs x |>.trans hnorm)

theorem unbounded_region_count (a b : ι → ℝ)
    (hab : Function.Injective fun i => (a i, b i)) (hslopes : ∃ i j, a i ≠ a j) :
    {U ∈ LineSignCells.regions (graphLinear a) b | ¬ Bornology.IsBounded U}.ncard =
      2 * Fintype.card ι := by
  classical
  obtain ⟨R, _, h⟩ := exists_crossing_bound a b
  let P := cuts (ordinate a b (R + 1))
  let N := cuts (ordinate a b (-R - 1))
  let cell := LineSignCells.signCell (graphLinear a) b
  have hpn (s : ι → Bool) : ¬ Bornology.IsBounded (cell s) ↔ s ∈ P ∪ N :=
    unbounded_signCell_iff a b s h
  have hnon (s : ι → Bool) (hs : s ∈ P ∪ N) : (cell s).Nonempty := by
    by_contra! h'
    exact (hpn s).mpr hs (by rw [h']; exact Bornology.isBounded_empty)
  have heq : {U ∈ LineSignCells.regions (graphLinear a) b | ¬ Bornology.IsBounded U} =
      cell '' (P ∪ N) := by
    rw [LineSignCells.regions_eq_signCells]
    ext U
    constructor
    · rintro ⟨⟨s, _, rfl⟩, hU⟩
      exact ⟨s, (hpn s).mp hU, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hnon s hs, rfl⟩, (hpn s).mpr hs⟩
  have hinj : Set.InjOn cell (P ∪ N) := by
    intro s hs s' _ hss
    obtain ⟨p, hp⟩ := hnon s hs
    have hp' : p ∈ cell s' := hss ▸ hp
    have h₁ := (mem_graphCell_iff a b s p).mp hp
    have h₂ := (mem_graphCell_iff a b s' p).mp hp'
    funext i
    specialize h₁ i
    specialize h₂ i
    cases hsi : s i <;> cases hsi' : s' i <;> simp_all only [Bool.false_eq_true, if_false, if_true]
      <;> linarith
  have hP : P.ncard = Fintype.card ι + 1 :=
    ncard_cuts (right_ordinate_injective hab h (by linarith))
  have hN : N.ncard = Fintype.card ι + 1 :=
    ncard_cuts (left_ordinate_injective hab h (by linarith))
  have hI : (P ∩ N).ncard = 2 := by
    have hpair := cuts_inter_eq_pair a b h (show R < R + 1 by linarith)
      (show -R - 1 < -R by linarith) hslopes
    change (P ∩ N).ncard = _
    rw [show P ∩ N = {fun _ => true, fun _ => false} from hpair, ncard_pair]
    obtain ⟨i, _, _⟩ := hslopes
    intro he
    exact Bool.noConfusion (congrFun he i)
  rw [heq, hinj.ncard_image]
  have hn := ncard_union_add_ncard_inter P N
  omega

end OMA.LineArrangement

/-! Transport of connected regions and their boundedness under linear changes of coordinates. -/


namespace OMA.RegionTransport

open Set

/-- The connected components of a subset, indexed by points in that subset. -/
def regionsOf {E : Type*} [TopologicalSpace E] (s : Set E) : Set (Set E) :=
  {C | ∃ x ∈ s, C = connectedComponentIn s x}

theorem regionsOf_image {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (s : Set E) :
    regionsOf (e '' s) = (fun C : Set E => e '' C) '' regionsOf s := by
  ext C
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨connectedComponentIn s x, ⟨x, hx, rfl⟩, e.image_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, mem_image_of_mem e hx, e.image_connectedComponentIn hx⟩

theorem regionsOf_image_finite_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (s : Set E) : (regionsOf (e '' s)).Finite ↔ (regionsOf s).Finite := by
  rw [regionsOf_image]
  exact finite_image_iff (image_injective.mpr e.injective).injOn

theorem ncard_regionsOf_image {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (s : Set E) : (regionsOf (e '' s)).ncard = (regionsOf s).ncard := by
  rw [regionsOf_image]
  exact ncard_image_of_injective _ (image_injective.mpr e.injective)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isBounded_image_iff (e : E ≃L[ℝ] F) (s : Set E) :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have h' := e.symm.toContinuousLinearMap.lipschitz.isBounded_image h
    simpa [Set.image_image, Function.comp_def] using h'
  · exact e.toContinuousLinearMap.lipschitz.isBounded_image

theorem unbounded_regionsOf_image (e : E ≃L[ℝ] F) (s : Set E) :
    {C ∈ regionsOf (e '' s) | ¬ Bornology.IsBounded C} =
      (fun C : Set E => e '' C) '' {C ∈ regionsOf s | ¬ Bornology.IsBounded C} := by
  change {C ∈ regionsOf (e.toHomeomorph '' s) | ¬ Bornology.IsBounded C} = _
  rw [regionsOf_image]
  ext C
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, hC⟩
    exact ⟨D, ⟨hD, fun h => hC ((isBounded_image_iff e D).mpr h)⟩, rfl⟩
  · rintro ⟨D, ⟨hD, hU⟩, rfl⟩
    exact ⟨⟨D, hD, rfl⟩, fun h => hU ((isBounded_image_iff e D).mp h)⟩

theorem ncard_unbounded_regionsOf_image (e : E ≃L[ℝ] F) (s : Set E) :
    {C ∈ regionsOf (e '' s) | ¬ Bornology.IsBounded C}.ncard =
      {C ∈ regionsOf s | ¬ Bornology.IsBounded C}.ncard := by
  rw [unbounded_regionsOf_image]
  exact ncard_image_of_injective _ (image_injective.mpr e.injective)

end OMA.RegionTransport

namespace OMA.LineShear

open Set
open OMA.S_oeis_a343755 (Point fullLine)
open OMA.LineArrangement (graphLinear)

def shear (c : ℝ) : Point ≃L[ℝ] Point where
  toLinearEquiv :=
    { toFun := fun p => (p.1+c*p.2,p.2)
      invFun := fun p => (p.1-c*p.2,p.2)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp
      map_add' := by
        intro p q
        apply Prod.ext
        · change p.1+q.1+c*(p.2+q.2) = (p.1+c*p.2)+(q.1+c*q.2)
          ring
        · rfl
      map_smul' := by
        intro a p
        apply Prod.ext
        · change a*p.1+c*(a*p.2) = a*(p.1+c*p.2)
          ring
        · rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem shear_apply (c : ℝ) (p : Point) :
    shear c p = (p.1+c*p.2,p.2) := rfl

theorem shear_avoids_vertical {ι : Type*} [Finite ι] (p q : ι → Point)
    (hd : ∀ i, p i ≠ q i) :
    ∃ c : ℝ, ∀ i, (shear c (q i)).1 - (shear c (p i)).1 ≠ 0 := by
  let f : ι → ℝ := fun i => -((q i).1 - (p i).1) / ((q i).2 - (p i).2)
  obtain ⟨c,hc⟩ := (Set.finite_range f).exists_notMem
  refine ⟨c,?_⟩
  intro i h
  simp only [shear_apply] at h
  by_cases hy : (q i).2 - (p i).2 = 0
  · have hy' := sub_eq_zero.mp hy
    exact hd i (Prod.ext (by linarith only [h, congrArg (fun u : ℝ => c*u) hy']) hy'.symm)
  · apply hc
    refine ⟨i,?_⟩
    apply (div_eq_iff hy).2
    linear_combination -h

noncomputable def slope (p q : Point) : ℝ := (q.2-p.2)/(q.1-p.1)

noncomputable def intercept (p q : Point) : ℝ := p.2-slope p q*p.1

theorem shear_preserves_incidence (c : ℝ) {p q x : Point} :
    shear c x ∈ fullLine (shear c p) (shear c q) ↔ x ∈ fullLine p q := by
  simp only [fullLine, shear_apply, mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

theorem fullLine_eq_graph {p q : Point} (hx : q.1-p.1 ≠ 0) :
    fullLine p q = {x | x.2 - slope p q*x.1 = intercept p q} := by
  ext x
  simp only [fullLine, slope, intercept, mem_ofPred_eq]
  constructor
  · intro h
    field_simp [hx]
    linear_combination h
  · intro h
    field_simp [hx] at h
    linear_combination h

theorem image_fullLine_eq_graph (c : ℝ) {p q : Point}
    (hx : (shear c q).1-(shear c p).1 ≠ 0) :
    (shear c) '' fullLine p q =
      {x | x.2 - slope (shear c p) (shear c q)*x.1 = intercept (shear c p) (shear c q)} := by
  rw [← fullLine_eq_graph hx]
  ext x
  obtain ⟨y,rfl⟩ := (shear c).surjective x
  constructor
  · rintro ⟨z,hz,he⟩
    have hzy := (shear c).injective he
    subst z
    exact (shear_preserves_incidence c).2 hz
  · intro hy
    exact ⟨y,(shear_preserves_incidence c).1 hy,rfl⟩

private theorem graph_family (lines : Set (Set Point)) (hf : lines.Finite)
    (hline : ∀ L ∈ lines, ∃ p q : Point, p ≠ q ∧ L = fullLine p q)
    (hint : ∃ L ∈ lines, ∃ M ∈ lines, ∃ z : Point, L ∩ M = {z}) :
    ∃ (e : Point ≃L[ℝ] Point) (a b : lines → ℝ),
      (∀ i : lines, e '' i.val = {x | graphLinear a i x = b i}) ∧
      Function.Injective (fun i => (a i, b i)) ∧
      (∃ i j, a i ≠ a j) := by
  classical
  let := hf.fintype
  have hx (i : lines) := hline i.val i.property
  choose p q hne hline' using hx
  obtain ⟨c,hc⟩ := shear_avoids_vertical p q hne
  let e := shear c
  let a (i : lines) := slope (e (p i)) (e (q i))
  let b (i : lines) := intercept (e (p i)) (e (q i))
  have hs (i : lines) : (e : Point → Point) '' i.val = {x | graphLinear a i x = b i} := by
    rw [hline' i]
    simpa [e, a, b] using image_fullLine_eq_graph c (hc i)
  have hinj : Function.Injective (fun i => (a i,b i)) := by
    intro i j h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply (e.injective.image_injective)
    rw [hs i, hs j]
    simp [ha, hb]
  refine ⟨e,a,b,hs,hinj,?_⟩
  obtain ⟨L,hL,M,hM,z,hz⟩ := hint
  let i : lines := ⟨L,hL⟩
  let j : lines := ⟨M,hM⟩
  have hz' : z ∈ L ∩ M := by rw [hz]; simp
  have hzi : e z ∈ (e : Point → Point) '' i.val := mem_image_of_mem _ hz'.1
  have hzj : e z ∈ (e : Point → Point) '' j.val := mem_image_of_mem _ hz'.2
  rw [hs i] at hzi
  rw [hs j] at hzj
  simp only [mem_ofPred_eq, OMA.LineArrangement.graphLinear_apply] at hzi hzj
  refine ⟨i,j,?_⟩
  intro he
  have hb : b i = b j := by rw [← hzi, ← hzj, he]
  have hij : i = j := hinj (Prod.ext he hb)
  have hLM : L = M := congrArg Subtype.val hij
  have hunit : L = {z} := by
    rw [← hz, ← hLM, inter_self]
  have graph_point (x : ℝ) : (x, b i + a i*x) ∈ (e : Point → Point) '' L := by
    change (x, b i + a i*x) ∈ (e : Point → Point) '' i.val
    rw [hs i]
    simp
  have h0 := graph_point 0
  have h1 := graph_point 1
  rw [hunit, image_singleton, mem_singleton_iff] at h0 h1
  have hwrong : (0 : ℝ) = 1 := congrArg Prod.fst (h0.trans h1.symm)
  norm_num at hwrong

private theorem image_complement {lines : Set (Set Point)} {e : Point ≃L[ℝ] Point}
    {a b : lines → ℝ}
    (he : ∀ i : lines, e '' i.val = {x | graphLinear a i x = b i}) :
    e '' (⋃₀ lines)ᶜ = OMA.LineSignCells.complement (graphLinear a) b := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  constructor
  · rintro ⟨z,hz,hzy⟩
    have : z=y := e.injective hzy
    subst z
    intro i hi
    have hy : e y ∈ (e : Point → Point) '' i.val := by
      rw [he i]
      exact hi
    obtain ⟨v,hv,hvy⟩ := hy
    have : v=y := e.injective hvy
    subst v
    exact hz (mem_sUnion_of_mem hv i.property)
  · intro h
    refine ⟨y,?_,rfl⟩
    intro hy
    obtain ⟨L,hL,hyL⟩ := mem_sUnion.mp hy
    let i : lines := ⟨L,hL⟩
    have hv : e y ∈ (e : Point → Point) '' i.val := mem_image_of_mem _ hyL
    rw [he i] at hv
    exact h i hv

theorem unbounded_count (lines : Set (Set Point)) (hf : lines.Finite)
    (hline : ∀ L ∈ lines, ∃ p q : Point, p ≠ q ∧ L = fullLine p q)
    (hint : ∃ L ∈ lines, ∃ M ∈ lines, ∃ z : Point, L ∩ M = {z}) :
    let S := (⋃₀ lines)ᶜ
    let C := {A : Set Point | ∃ x ∈ S, A = connectedComponentIn S x}
    C.Finite ∧ {A | A ∈ C ∧ ¬ Bornology.IsBounded A}.ncard = 2 * lines.ncard := by
  classical
  let := hf.fintype
  obtain ⟨e,a,b,hgraph,hinj,hslopes⟩ := graph_family lines hf hline hint
  have hs := image_complement hgraph
  have hfinite := OMA.LineSignCells.regions_finite (graphLinear a) b
  have hcount := OMA.LineArrangement.unbounded_region_count a b hinj hslopes
  have hcard : Fintype.card lines = lines.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have he := OMA.RegionTransport.regionsOf_image_finite_iff e.toHomeomorph (⋃₀ lines)ᶜ
  have hu := OMA.RegionTransport.ncard_unbounded_regionsOf_image e (⋃₀ lines)ᶜ
  change (OMA.RegionTransport.regionsOf ((e : Point → Point) '' (⋃₀ lines)ᶜ)).Finite ↔ _ at he
  rw [hs] at he hu
  constructor
  · exact he.mp hfinite
  · change {A | A ∈ OMA.RegionTransport.regionsOf (⋃₀ lines)ᶜ ∧
        ¬ Bornology.IsBounded A}.ncard = _
    rw [← hu]
    change {A | A ∈ OMA.LineSignCells.regions (graphLinear a) b ∧
      ¬ Bornology.IsBounded A}.ncard = _
    rw [← hcard]
    exact hcount

end OMA.LineShear

/-! Supporting line count for the triangle boundary arrangement in OEIS A343755. -/


namespace OMA.TriangleLineCount

abbrev Point := Fin 3 → ℝ

def boundary (n : ℕ) : Set Point :=
  {p | (∀ i, 0 ≤ p i) ∧ (∃ i, p i = 0) ∧ ∑ i, p i = n}

def line (p q : Point) : Set Point :=
  Set.range (fun t : ℝ => fun i => (1 - t) * p i + t * q i)

private theorem left_mem (p q : Point) : p ∈ line p q :=
  ⟨0, by ext i; simp⟩

private theorem right_mem (p q : Point) : q ∈ line p q :=
  ⟨1, by ext i; simp⟩

theorem line_swap (p q : Point) : line p q = line q p := by
  suffices flip : ∀ a b : Point, line a b ⊆ line b a by
    exact Set.Subset.antisymm (flip p q) (flip q p)
  rintro a b _ ⟨t, rfl⟩
  exact ⟨1 - t, by ext i; ring⟩

theorem boundary_inter_line {n : ℕ} {p q : Point} (hp : p ∈ boundary n)
    (hq : q ∈ boundary n) (hshare : ∀ i, p i ≠ 0 ∨ q i ≠ 0) :
    line p q ∩ boundary n = {p, q} := by
  rcases hp with ⟨hp, ⟨ip, hip⟩, hpsum⟩
  rcases hq with ⟨hq, ⟨iq, hiq⟩, hqsum⟩
  have hqip : 0 < q ip := lt_of_le_of_ne (hq ip) (Ne.symm ((hshare ip).resolve_left (not_not_intro hip)))
  have hpiq : 0 < p iq := lt_of_le_of_ne (hp iq) (Ne.symm ((hshare iq).resolve_right (not_not_intro hiq)))
  ext r
  constructor
  · rintro ⟨⟨t, rfl⟩, hr, ⟨ir, hir⟩, -⟩
    have ht0 : 0 ≤ t := by
      have h := hr ip
      dsimp at h
      rw [hip, mul_zero, zero_add] at h
      exact nonneg_of_mul_nonneg_left h hqip
    have ht1 : t ≤ 1 := by
      have h := hr iq
      dsimp at h
      rw [hiq, mul_zero, add_zero] at h
      have := nonneg_of_mul_nonneg_left h hpiq
      linarith
    rcases eq_or_lt_of_le ht0 with rfl | ht0
    · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht1
    · simp
    exfalso
    rcases hshare ir with hir' | hir'
    · apply (ne_of_gt (add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr ht1) (lt_of_le_of_ne (hp ir) hir'.symm))
        (mul_nonneg ht0.le (hq ir)))) hir
    · apply (ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht1.le) (hp ir))
        (mul_pos ht0 (lt_of_le_of_ne (hq ir) hir'.symm)))) hir
  · intro hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact ⟨left_mem _ _, hp, ⟨ip, hip⟩, hpsum⟩
    · rw [Set.mem_singleton_iff] at hr
      subst r
      exact ⟨right_mem _ _, hq, ⟨iq, hiq⟩, hqsum⟩


abbrev Label (m : ℕ) := Fin 3 ⊕ (Fin 3 × Fin m)

def divisionPoint (m : ℕ) : Label m → Point
  | .inl v => fun i => if i = v then (m : ℝ) + 1 else 0
  | .inr (side, k) => fun i =>
      if i = side then 0 else if i = side + 1 then (k.val : ℝ) + 1 else (m : ℝ) - k.val

def onSide {m : ℕ} : Label m → Fin 3 → Prop
  | .inl v, i => i ≠ v
  | .inr (side, _), i => i = side

theorem divisionPoint_zero_iff {m : ℕ} (v : Label m) (i : Fin 3) :
    divisionPoint m v i = 0 ↔ onSide v i := by
  rcases v with v | ⟨side, k⟩
  · by_cases h : i = v
    · simp [divisionPoint, onSide, h]; positivity
    · simp [divisionPoint, onSide, h]
  · have hk : (k.val : ℝ) < m := by exact_mod_cast k.isLt
    by_cases hs : i = side
    · simp [divisionPoint, onSide, hs]
    · by_cases hn : i = side + 1
      · simp [divisionPoint, onSide, hn]; positivity
      · simp [divisionPoint, onSide, hs, hn, ne_of_gt (sub_pos.mpr hk)]

theorem divisionPoint_mem {m : ℕ} (v : Label m) :
    divisionPoint m v ∈ boundary (m+1) := by
  rcases v with v | ⟨side, k⟩
  · refine ⟨fun i => ?_, ⟨v+1, ?_⟩, ?_⟩
    · simp only [divisionPoint]
      split <;> positivity
    · rw [divisionPoint_zero_iff]
      change v + 1 ≠ v
      fin_cases v <;> decide
    · simp [divisionPoint]
  · have hk : (k.val : ℝ) < m := by exact_mod_cast k.isLt
    refine ⟨fun i => ?_, ⟨side, (divisionPoint_zero_iff _ _).2 rfl⟩, ?_⟩
    · simp only [divisionPoint]
      split
      · rfl
      · split
        · positivity
        · exact (sub_pos.mpr hk).le
    · rw [Fin.sum_univ_three]
      fin_cases side <;> simp [divisionPoint] <;> ring

theorem divisionPoint_injective (m : ℕ) : Function.Injective (divisionPoint m) := by
  intro x y h
  have hs (i : Fin 3) : onSide x i ↔ onSide y i :=
    (divisionPoint_zero_iff x i).symm.trans ((congrArg (fun f : Point => f i) h) ▸
      divisionPoint_zero_iff y i)
  rcases x with x | ⟨x,k⟩ <;> rcases y with y | ⟨y,l⟩
  · congr 1
    simpa [onSide] using (not_congr (hs x)).mp (by simp [onSide])
  · obtain ⟨i, hix, hiy⟩ : ∃ i : Fin 3, i ≠ x ∧ i ≠ y := by
      fin_cases x <;> fin_cases y <;> decide
    exact (hiy ((hs i).mp hix)).elim
  · obtain ⟨i, hix, hiy⟩ : ∃ i : Fin 3, i ≠ x ∧ i ≠ y := by
      fin_cases x <;> fin_cases y <;> decide
    exact (hix ((hs i).mpr hiy)).elim
  · have hxy : x = y := by simpa [onSide] using (hs x).mp (by simp [onSide])
    subst y
    have hne : x + 1 ≠ x := by fin_cases x <;> decide
    have hp := congrArg (fun p : Point => p (x+1)) h
    simp [divisionPoint, hne] at hp
    congr
    exact Fin.ext hp

private theorem three_positions (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sum_positions (p : Point) (i : Fin 3) :
    ∑ j, p j = p i + p (i+1) + p (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · change p 0 + p 1 + p 2 = p 0 + p 1 + p 2
    rfl
  · change p 0 + p 1 + p 2 = p 1 + p 2 + p 0
    ring
  · change p 0 + p 1 + p 2 = p 2 + p 0 + p 1
    ring

theorem line_on_side {n : ℕ} {p q : Point} (hp : p ∈ boundary n) (hq : q ∈ boundary n)
    (hne : p ≠ q) {i : Fin 3} (hip : p i = 0) (hiq : q i = 0) :
    line p q = {r | r i = 0 ∧ ∑ j, r j = (n : ℝ)} := by
  obtain ⟨-, -, hpsum⟩ := hp
  obtain ⟨-, -, hqsum⟩ := hq
  rw [sum_positions p i] at hpsum
  rw [sum_positions q i] at hqsum
  have hden : q (i+1) - p (i+1) ≠ 0 := by
    intro he
    apply hne
    ext j
    rcases three_positions i j with rfl | rfl | rfl <;> linarith
  ext r
  constructor
  · rintro ⟨t, rfl⟩
    change (1-t) * p i + t*q i = 0 ∧
      ∑ j, ((1-t)*p j + t*q j) = (n : ℝ)
    constructor
    · simp [hip, hiq]
    · rw [sum_positions (fun j => (1-t)*p j + t*q j) i]
      calc
        (1-t)*p i + t*q i + ((1-t)*p (i+1)+t*q (i+1)) +
            ((1-t)*p (i+2)+t*q (i+2)) =
            (1-t)*(p i+p (i+1)+p (i+2))+t*(q i+q (i+1)+q (i+2)) := by ring
        _ = n := by rw [hpsum, hqsum]; ring
  · rintro ⟨hir, hrsum⟩
    rw [sum_positions r i] at hrsum
    let t := (r (i+1) - p (i+1)) / (q (i+1) - p (i+1))
    have ht : (1-t)*p (i+1) + t*q (i+1) = r (i+1) := by
      dsimp [t]
      field_simp [hden]
      ring
    refine ⟨t, ?_⟩
    ext j
    change (1-t)*p j+t*q j = r j
    rcases three_positions i j with rfl|rfl|rfl
    · simp [hip, hiq, hir]
    · exact ht
    · have hp' : p (i+2) = (n : ℝ)-p (i+1) := by linarith
      have hq' : q (i+2) = (n : ℝ)-q (i+1) := by linarith
      have hr' : r (i+2) = (n : ℝ)-r (i+1) := by linarith
      rw [hp', hq', hr']
      linarith [show (1-t)*((n : ℝ)-p (i+1)) + t*((n : ℝ)-q (i+1)) =
        (n : ℝ)-((1-t)*p (i+1)+t*q (i+1)) by ring]

abbrev Chord (m : ℕ) := (Fin 3 × Fin m) ⊕ (Fin 3 × Fin m × Fin m)

def chordEnds {m : ℕ} : Chord m → Label m × Label m
  | .inl (i,k) => (.inl i, .inr (i,k))
  | .inr (i,k,l) => (.inr (i,k), .inr (i+1,l))

private theorem next_ne (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide

private theorem next_twice_ne (i : Fin 3) : i+1+1 ≠ i := by fin_cases i <;> decide

private theorem alternate_next (i j : Fin 3) (h : i ≠ j) : j = i+1 ∨ i = j+1 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem chord_no_common {m : ℕ} (c : Chord m) (i : Fin 3) :
    ¬ (onSide (chordEnds c).1 i ∧ onSide (chordEnds c).2 i) := by
  rcases c with ⟨j,k⟩ | ⟨j,k,l⟩
  · simp [chordEnds, onSide]
  · simp only [chordEnds, onSide]
    rintro ⟨rfl, h⟩
    exact next_ne i h.symm

private theorem chord_unique {m : ℕ} {c d : Chord m}
    (h : (chordEnds c).1 = (chordEnds d).1 ∧ (chordEnds c).2 = (chordEnds d).2 ∨
      (chordEnds c).1 = (chordEnds d).2 ∧ (chordEnds c).2 = (chordEnds d).1) :
    c = d := by
  rcases c with ⟨i,k⟩ | ⟨i,k,l⟩ <;> rcases d with ⟨j,u⟩ | ⟨j,u,v⟩
  · simp only [chordEnds, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
      false_and, or_false] at h
    rcases h with ⟨rfl, -, rfl⟩
    rfl
  · simp [chordEnds] at h
  · simp [chordEnds] at h
  · simp only [chordEnds, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl,rfl⟩, -, rfl⟩ | ⟨⟨hij,-⟩, hji,-⟩
    · rfl
    · exact (next_twice_ne j (by rw [← hij, hji])).elim

abbrev LineIndex (m : ℕ) := Fin 3 ⊕ Chord m

def sideLine (m : ℕ) (i : Fin 3) : Set Point :=
  {r | r i = 0 ∧ ∑ j, r j = (m : ℝ)+1}

def chordLine {m : ℕ} (c : Chord m) : Set Point :=
  line (divisionPoint m (chordEnds c).1) (divisionPoint m (chordEnds c).2)

def arrangementLine (m : ℕ) : LineIndex m → Set Point
  | .inl i => sideLine m i
  | .inr c => chordLine c

private theorem side_index_injective (m : ℕ) : Function.Injective (sideLine m) := by
  intro i j h
  by_contra hne
  let q := divisionPoint m (.inl i)
  have hqsum := (divisionPoint_mem (.inl i : Label m)).2.2
  have hq : q ∈ sideLine m j := by
    refine ⟨(divisionPoint_zero_iff _ _).2 (Ne.symm hne), ?_⟩
    simpa [q] using hqsum
  rw [← h] at hq
  exact ((divisionPoint_zero_iff _ _).1 hq.1) rfl

private theorem side_ne_chord (m : ℕ) (i : Fin 3) (c : Chord m) :
    sideLine m i ≠ chordLine c := by
  intro he
  have hl : divisionPoint m (chordEnds c).1 ∈ sideLine m i := by
    rw [he]
    exact left_mem _ _
  have hr : divisionPoint m (chordEnds c).2 ∈ sideLine m i := by
    rw [he]
    exact right_mem _ _
  exact chord_no_common c i
    ⟨(divisionPoint_zero_iff _ _).1 hl.1, (divisionPoint_zero_iff _ _).1 hr.1⟩

private theorem chord_index_injective (m : ℕ) : Function.Injective (@chordLine m) := by
  intro c d he
  have h c : chordLine (m := m) c ∩ boundary (m+1) =
      {divisionPoint m (chordEnds c).1, divisionPoint m (chordEnds c).2} := by
    apply boundary_inter_line (divisionPoint_mem _) (divisionPoint_mem _)
    intro i
    by_contra! hn
    exact chord_no_common c i ⟨(divisionPoint_zero_iff _ _).1 hn.1,
      (divisionPoint_zero_iff _ _).1 hn.2⟩
  have he' := Set.pair_eq_pair_iff.mp ((h c).symm.trans ((congrArg (· ∩ boundary (m+1)) he).trans (h d)))
  rcases he' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact chord_unique (Or.inl ⟨divisionPoint_injective m h₁, divisionPoint_injective m h₂⟩)
  · exact chord_unique (Or.inr ⟨divisionPoint_injective m h₁, divisionPoint_injective m h₂⟩)

theorem arrangement_index_injective (m : ℕ) : Function.Injective (arrangementLine m) := by
  intro i j he
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (side_index_injective m he)
  · exact (side_ne_chord m i j he).elim
  · exact (side_ne_chord m j i he.symm).elim
  · exact congrArg Sum.inr (chord_index_injective m he)

theorem arrangement_index_card (m : ℕ) :
    Nat.card (Set.range (arrangementLine m)) = 3 * (m*m+m+1) := by
  rw [Nat.card_congr (Equiv.ofInjective _ (arrangement_index_injective m)).symm]
  simp [Nat.card_eq_fintype_card]
  ring

def generatedLines (m : ℕ) : Set (Set Point) :=
  {l | ∃ u v : Label m, u ≠ v ∧
    l = line (divisionPoint m u) (divisionPoint m v)}

theorem arrangement_eq_generated (m : ℕ) :
    Set.range (arrangementLine m) = generatedLines m := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with j | c
    · let a : Label m := .inl (j+1)
      let b : Label m := .inl (j+2)
      have hab : a ≠ b := by
        intro he
        have he' : j + 1 = j + 2 := Sum.inl.inj he
        have hne : j+1 ≠ j+2 := by fin_cases j <;> decide
        exact hne he' 
      have ha : divisionPoint m a j = 0 := by
        apply (divisionPoint_zero_iff _ _).2
        exact (next_ne j).symm
      have hb : divisionPoint m b j = 0 := by
        apply (divisionPoint_zero_iff _ _).2
        change j ≠ j+2
        fin_cases j <;> decide
      refine ⟨a,b,hab,?_⟩
      have hl := line_on_side (divisionPoint_mem a) (divisionPoint_mem b)
        ((divisionPoint_injective m).ne hab) ha hb
      simpa [arrangementLine, sideLine] using hl.symm
    · let ends := chordEnds c
      refine ⟨ends.1, ends.2, ?_, rfl⟩
      intro he
      obtain ⟨i, hi⟩ := (divisionPoint_mem ends.1).2.1
      apply chord_no_common c i
      change onSide ends.1 i ∧ onSide ends.2 i
      rw [← he]
      exact ⟨(divisionPoint_zero_iff _ _).1 hi, (divisionPoint_zero_iff _ _).1 hi⟩
  · rintro ⟨u,v,huv,rfl⟩
    by_cases hs : ∃ i, onSide u i ∧ onSide v i
    · obtain ⟨i,hiu,hiv⟩ := hs
      refine ⟨.inl i, ?_⟩
      have hl := line_on_side (divisionPoint_mem u) (divisionPoint_mem v)
        ((divisionPoint_injective m).ne huv)
        ((divisionPoint_zero_iff _ _).2 hiu) ((divisionPoint_zero_iff _ _).2 hiv)
      simpa [arrangementLine, sideLine] using hl.symm
    · rcases u with i|⟨i,k⟩ <;> rcases v with j|⟨j,l⟩
      · obtain ⟨a,ha,hb⟩ : ∃ a : Fin 3, a ≠ i ∧ a ≠ j := by
          fin_cases i <;> fin_cases j <;> decide
        exact (hs ⟨a, ha, hb⟩).elim
      · have hij : i = j := by
          by_contra hn
          exact hs ⟨j, Ne.symm hn, rfl⟩
        subst j
        exact ⟨.inr (.inl (i,l)), rfl⟩
      · have hij : i = j := by
          by_contra hn
          exact hs ⟨i, rfl, hn⟩
        subst j
        exact ⟨.inr (.inl (i,k)), line_swap _ _⟩
      · have hij : i ≠ j := by
          rintro rfl
          exact hs ⟨i, rfl, rfl⟩
        rcases alternate_next i j hij with h | h
        · subst j
          exact ⟨.inr (.inr (i,k,l)), rfl⟩
        · subst i
          exact ⟨.inr (.inr (j,l,k)), line_swap _ _⟩

theorem number_of_lines (m : ℕ) : Nat.card (generatedLines m) = 3*(m*m+m+1) := by
  rw [← arrangement_eq_generated, arrangement_index_card]

end OMA.TriangleLineCount

namespace OMA.TriangleProjection

open OMA.TriangleLineCount
open OMA.S_oeis_a343755 (boundaryPoints fullLine complementOfLines)

abbrev Plane := ℝ × ℝ

def project (p : OMA.TriangleLineCount.Point) : Plane := (p 0, p 1)

private theorem project_inj {n : ℝ} {p q : OMA.TriangleLineCount.Point}
    (hp : ∑ j, p j = n) (hq : ∑ j, q j = n) (h : project p = project q) : p = q := by
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  rw [Fin.sum_univ_three] at hp hq
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · change p 2 = q 2
    linarith

private theorem image_line {p q : OMA.TriangleLineCount.Point} (hne : project p ≠ project q) :
    project '' line p q = fullLine (project p) (project q) := by
  ext x
  rcases x with ⟨x,y⟩
  constructor
  · rintro ⟨_, ⟨t,rfl⟩, he⟩
    change ((1-t)*p 0+t*q 0,(1-t)*p 1+t*q 1) = (x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    change (q 0-p 0)*((1-t)*p 1+t*q 1-p 1) =
      (q 1-p 1)*((1-t)*p 0+t*q 0-p 0)
    ring
  · intro h
    change (q 0-p 0)*(y-p 1) = (q 1-p 1)*(x-p 0) at h
    by_cases hn0 : p 0 = q 0
    · have hn1 : q 1 - p 1 ≠ 0 := by
        intro he
        exact hne (Prod.ext hn0 (sub_eq_zero.mp he).symm)
      have hx : x = p 0 := by
        rw [hn0, sub_self, zero_mul, eq_comm] at h
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn1)).trans hn0.symm
      let t := (y-p 1)/(q 1-p 1)
      refine ⟨_, ⟨t,rfl⟩, Prod.ext ?_ ?_⟩
      · change (1-t)*p 0+t*q 0=x
        rw [hx, ← hn0]
        ring
      · change (1-t)*p 1+t*q 1=y
        dsimp [t]
        field_simp [hn1]
        ring
    · have hn : q 0 - p 0 ≠ 0 := by
        intro he
        exact hn0 (sub_eq_zero.mp he).symm
      let t := (x-p 0)/(q 0-p 0)
      refine ⟨_, ⟨t,rfl⟩, Prod.ext ?_ ?_⟩
      · change (1-t)*p 0+t*q 0=x
        dsimp [t]
        field_simp [hn]
        ring
      · change (1-t)*p 1+t*q 1=y
        dsimp [t]
        field_simp [hn]
        linarith only [h]

private theorem boundary_image (m : ℕ) :
    Set.range (project ∘ divisionPoint m) = boundaryPoints (m+1) := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    rcases v with v | ⟨s,k⟩
    · fin_cases v
      · refine ⟨⟨m+1, by omega⟩, Or.inl ?_⟩
        simp [project, divisionPoint]
      · refine ⟨⟨m+1, by omega⟩, Or.inr (Or.inl ?_)⟩
        simp [project, divisionPoint]
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        simp [project, divisionPoint]
    · fin_cases s
      · refine ⟨⟨k.val+1, by omega⟩, Or.inr (Or.inl ?_)⟩
        simp [project, divisionPoint]
      · refine ⟨⟨m-k.val, by omega⟩, Or.inl ?_⟩
        simp [project, divisionPoint, Nat.cast_sub k.isLt.le]
      · refine ⟨⟨k.val+1, by omega⟩, Or.inr (Or.inr ?_)⟩
        simp [project, divisionPoint]
  · rintro ⟨i,hi⟩
    by_cases h0 : i.val = 0
    · rcases hi with rfl|rfl|rfl
      · exact ⟨.inl 2, by simp [project, divisionPoint, h0]⟩
      · exact ⟨.inl 2, by simp [project, divisionPoint, h0]⟩
      · exact ⟨.inl 1, by simp [project, divisionPoint, h0]⟩
    by_cases hn : i.val = m+1
    · rcases hi with rfl|rfl|rfl
      · exact ⟨.inl 0, by simp [project, divisionPoint, hn]⟩
      · exact ⟨.inl 1, by simp [project, divisionPoint, hn]⟩
      · exact ⟨.inl 0, by simp [project, divisionPoint, hn]⟩
    have him : i.val ≤ m := by omega
    have hi0 : 1 ≤ i.val := by omega
    let k : Fin m := ⟨i.val-1, by omega⟩
    let l : Fin m := ⟨m-i.val, by omega⟩
    rcases hi with rfl|rfl|rfl
    · refine ⟨.inr (1,l), ?_⟩
      simp [project, divisionPoint, l, Nat.cast_sub him]
    · refine ⟨.inr (0,k), ?_⟩
      simp [project, divisionPoint, k, Nat.cast_sub hi0]
    · refine ⟨.inr (2,k), ?_⟩
      simp [project, divisionPoint, k, Nat.cast_sub hi0]
      ring

def sourceLine (m : ℕ) (i : LineIndex m) : Set Plane :=
  project '' arrangementLine m i

def sourceLines (n : ℕ) : Set (Set Plane) :=
  {L | ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n, p ≠ q ∧ L = fullLine p q}

theorem project_division_inj (m : ℕ) : Function.Injective (project ∘ divisionPoint m) := by
  intro p q h
  exact divisionPoint_injective m
    (project_inj (divisionPoint_mem p).2.2 (divisionPoint_mem q).2.2 h)

private theorem arrange_line_sum {m : ℕ} {i : LineIndex m} {p : OMA.TriangleLineCount.Point}
    (hp : p ∈ arrangementLine m i) : ∑ j, p j = ((m+1 : ℕ) : ℝ) := by
  have hi : arrangementLine m i ∈ generatedLines m := by
    rw [← arrangement_eq_generated]
    exact Set.mem_range_self _
  obtain ⟨q,r,-,he⟩ := hi
  rw [he] at hp
  obtain ⟨t,rfl⟩ := hp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    (divisionPoint_mem q).2.2, (divisionPoint_mem r).2.2]
  ring

theorem sourceLine_inj (m : ℕ) : Function.Injective (sourceLine m) := by
  intro i j h
  apply arrangement_index_injective m
  ext p
  constructor
  · intro hp
    have h0 : project p ∈ sourceLine m i := Set.mem_image_of_mem _ hp
    rw [h] at h0
    obtain ⟨q,hq,he⟩ := h0
    have hqp := project_inj (arrange_line_sum hq) (arrange_line_sum hp) he
    simpa [hqp] using hq
  · intro hp
    have h0 : project p ∈ sourceLine m j := Set.mem_image_of_mem _ hp
    rw [← h] at h0
    obtain ⟨q,hq,he⟩ := h0
    have hqp := project_inj (arrange_line_sum hq) (arrange_line_sum hp) he
    simpa [hqp] using hq

theorem sourceLine_range (m : ℕ) : Set.range (sourceLine m) = sourceLines (m+1) := by
  ext L
  constructor
  · rintro ⟨i,rfl⟩
    have hi : arrangementLine m i ∈ generatedLines m := by
      rw [← arrangement_eq_generated]
      exact Set.mem_range_self _
    obtain ⟨p,q,hpq,he⟩ := hi
    have hp : project (divisionPoint m p) ∈ boundaryPoints (m+1) := by
      rw [← boundary_image]
      exact Set.mem_range_self p
    have hq : project (divisionPoint m q) ∈ boundaryPoints (m+1) := by
      rw [← boundary_image]
      exact Set.mem_range_self q
    have hne := (project_division_inj m).ne hpq
    refine ⟨_,hp,_,hq,hne,?_⟩
    unfold sourceLine
    rw [he]
    exact image_line hne
  · rintro ⟨p,hp,q,hq,hne,rfl⟩
    rw [← boundary_image] at hp hq
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    have he : line (divisionPoint m p) (divisionPoint m q) ∈ generatedLines m :=
      ⟨p,q,fun hpq => hne (congrArg _ hpq),rfl⟩
    rw [← arrangement_eq_generated] at he
    obtain ⟨i,hi⟩ := he
    refine ⟨i,?_⟩
    unfold sourceLine
    rw [hi]
    exact image_line hne

theorem sourceLines_finite_card (n : ℕ) (hn : 1 ≤ n) :
    (sourceLines n).Finite ∧ (sourceLines n).ncard = 3*(n^2+1-n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← sourceLine_range]
  refine ⟨Set.finite_range _, ?_⟩
  rw [Set.ncard_range_of_injective (sourceLine_inj m)]
  simp [Nat.card_eq_fintype_card]
  have he : (m+1)^2 = (m*m+m+1) + m := by ring
  rw [he, Nat.add_sub_cancel]
  ring

end OMA.TriangleProjection

/-!
Counting unbounded regions of the triangle arrangement splits into counting
its distinct supporting lines and counting the unbounded chambers of an
arbitrary finite arrangement having two nonparallel lines.
-/

namespace OMA.R_oeis_a343755_R1

open OMA.S_oeis_a343755

/-- The number of different supporting lines of the boundary grid. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  let lines := {L : Set Point | ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n,
    p ≠ q ∧ L = fullLine p q}
  lines.Finite ∧ lines.ncard = 3 * (n ^ 2 + 1 - n)

/-- Each line in a finite essential plane arrangement contributes two
unbounded chambers to the total. -/
def H2 : Prop := ∀ lines : Set (Set Point), lines.Finite →
  (∀ L ∈ lines, ∃ p q : Point, p ≠ q ∧ L = fullLine p q) →
  (∃ L ∈ lines, ∃ M ∈ lines, ∃ z : Point, L ∩ M = {z}) →
  let S := (⋃₀ lines)ᶜ
  let C := {A : Set Point | ∃ x ∈ S, A = connectedComponentIn S x}
  C.Finite ∧ {A | A ∈ C ∧ ¬ Bornology.IsBounded A}.ncard = 2 * lines.ncard

theorem ncard_partition {C : Set (Set Point)} (hf : C.Finite) :
    C.ncard = {A | A ∈ C ∧ Bornology.IsBounded A}.ncard +
      {A | A ∈ C ∧ ¬ Bornology.IsBounded A}.ncard := by
  classical
  let B := {A | A ∈ C ∧ Bornology.IsBounded A}
  have hB : B ⊆ C := fun _ h => h.1
  have hd : C \ B = {A | A ∈ C ∧ ¬ Bornology.IsBounded A} := by
    ext A
    simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  have h := Set.ncard_sdiff_add_ncard_of_subset hB hf
  rw [hd] at h
  change C.ncard = B.ncard + _
  omega

theorem first_count (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 ≤ n) :
    totalRegions n = boundedRegions n + 6 * (n ^ 2 + 1 - n) := by
  classical
  let lines := {L : Set Point | ∃ p ∈ boundaryPoints n, ∃ q ∈ boundaryPoints n,
    p ≠ q ∧ L = fullLine p q}
  have hreal : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ho : ((0, 0) : Point) ∈ boundaryPoints n :=
    ⟨⟨0, by omega⟩, Or.inl (by simp)⟩
  have hx : (((n : ℝ), 0) : Point) ∈ boundaryPoints n :=
    ⟨⟨n, by omega⟩, Or.inl rfl⟩
  have hy : ((0, (n : ℝ)) : Point) ∈ boundaryPoints n :=
    ⟨⟨n, by omega⟩, Or.inr (Or.inl rfl)⟩
  have hox : ((0, 0) : Point) ≠ ((n : ℝ), 0) := by simp [hreal.ne]
  have hoy : ((0, 0) : Point) ≠ (0, (n : ℝ)) := by simp [hreal.ne]
  have meets : ∃ L ∈ lines, ∃ M ∈ lines, ∃ z : Point, L ∩ M = {z} := by
    refine ⟨_, ⟨_, ho, _, hx, hox, rfl⟩, _, ⟨_, ho, _, hy, hoy, rfl⟩, (0,0), ?_⟩
    ext z
    rcases z with ⟨a,b⟩
    simp [fullLine, hreal.ne', Prod.mk.injEq, and_comm, eq_comm]
  have allLines : ∀ L ∈ lines, ∃ p q : Point, p ≠ q ∧ L = fullLine p q := by
    rintro _ ⟨p, _, q, _, hnq, he⟩
    exact ⟨p,q,hnq,he⟩
  have heq : (⋃₀ lines)ᶜ = complementOfLines n := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_sUnion, complementOfLines, Set.mem_ofPred_eq]
    constructor
    · rintro h ⟨p,hp,q,hq,hpq,hxq⟩
      exact h ⟨_, ⟨p,hp,q,hq,hpq,rfl⟩, hxq⟩
    · rintro h ⟨L,⟨p,hp,q,hq,hpq,rfl⟩,hxq⟩
      exact h ⟨p,hp,q,hq,hpq,hxq⟩
  obtain ⟨hfinite,hcard⟩ := h1 n hn
  have hg := h2 lines hfinite allLines meets
  dsimp only at hg
  rw [heq] at hg
  change (regions n).Finite ∧ {A | A ∈ regions n ∧ ¬ Bornology.IsBounded A}.ncard =
    2 * lines.ncard at hg
  have partition := ncard_partition hg.1
  rw [hg.2] at partition
  change lines.ncard = _ at hcard
  rw [hcard] at partition
  unfold totalRegions boundedRegions
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343755.main := by
  intro h1 h2
  refine ⟨first_count h1 h2, ?_⟩
  intro n hn
  have hn' : 1 ≤ n := by omega
  rw [first_count h1 h2 n hn']
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [baseValue666, Nat.succ_sub_one, Nat.succ_eq_add_one]
  have he : (m+1)^2+1 = (m^2 + m + 1) + (m+1) := by ring
  rw [he, Nat.add_sub_cancel]

end OMA.R_oeis_a343755_R1

theorem OMA.solution : type_of% @OMA.S_oeis_a343755.main :=
  OMA.R_oeis_a343755_R1.main OMA.TriangleProjection.sourceLines_finite_card OMA.LineShear.unbounded_count
