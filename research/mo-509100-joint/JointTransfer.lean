import JointBlocks

/-!
# Joint uniform distribution under vanishing errors

An error modulo an integer can affect a fractional-part threshold only near
0, 1, or the threshold. Marginal equidistribution bounds those exceptional
strips, including for rectangles with a threshold equal to 0 or 1.
-/

namespace OMA.JointBlocks

open Filter Finset
open scoped Topology

/-- For each positive tolerance, all sufficiently late pairs differ by an
integer and an error smaller than that tolerance. -/
def vanishingModOneError (x y : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ k : ℤ, |y n-x n-(k : ℝ)| < ε

private theorem indicator_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  unfold hit
  split <;> norm_num

private theorem indicator_and (P Q : Prop) : hit (P ∧ Q) = hit P*hit Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hit,hP,hQ]

private theorem indicator_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  classical
  by_cases hp : P
  · simp [hit,hp,h hp]
  · simpa [hit,hp] using (indicator_bounds Q).1

private theorem indicator_diff (P Q : Prop) : |hit P-hit Q| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [(indicator_bounds P).1, (indicator_bounds Q).2],
    by linarith [(indicator_bounds P).2, (indicator_bounds Q).1]⟩

private noncomputable def strip (x a δ : ℝ) : ℝ :=
  hit (Int.fract x < δ) + (1-hit (Int.fract x < 1-δ)) +
    (hit (Int.fract x < min 1 (a+δ))-hit (Int.fract x < max 0 (a-δ)))

private theorem thresholds_ordered {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) :
    max 0 (a-δ) ≤ min 1 (a+δ) := by
  apply le_min
  · exact max_le (by norm_num) (by linarith)
  · exact max_le (by linarith) (by linarith)

private theorem strip_nonneg (x : ℝ) {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) :
    0 ≤ strip x a δ := by
  have h := indicator_mono (fun h : Int.fract x < max 0 (a-δ) =>
    h.trans_le (thresholds_ordered ha ha' hδ))
  unfold strip
  linarith [(indicator_bounds (Int.fract x < δ)).1, (indicator_bounds (Int.fract x < 1-δ)).2]

private theorem fract_shift {x y δ : ℝ}
    (h : |y-x| < δ) (hlo : δ ≤ Int.fract x) (hhi : Int.fract x < 1-δ) :
    Int.fract y = Int.fract x +(y-x) := by
  rw [abs_lt] at h
  have hrepr : y = (⌊x⌋ : ℝ) + (Int.fract x+(y-x)) := by
    unfold Int.fract
    ring
  conv_lhs => rw [hrepr, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨by linarith,by linarith⟩]

private theorem threshold_error {x y a δ : ℝ} {k : ℤ}
    (h : |y-x-(k : ℝ)| < δ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |hit (Int.fract y < a)-hit (Int.fract x < a)| ≤ strip x a δ := by
  classical
  have hmarg : |hit (Int.fract y < a)-hit (Int.fract x < a)| ≤ 1 := indicator_diff _ _
  have hbetween := indicator_mono (fun h : Int.fract x < max 0 (a-δ) =>
    h.trans_le (thresholds_ordered ha ha' hδ))
  by_contra! hbad
  have hs : strip x a δ < 1 := hbad.trans_le hmarg
  have h0 : δ ≤ Int.fract x := by
    by_contra! hx
    simp only [strip, hit, hx, if_true] at hs
    have hi := (indicator_bounds (Int.fract x < 1-δ)).2
    unfold hit at hi hbetween
    linarith
  have h1 : Int.fract x < 1-δ := by
    by_contra! hx
    have hnx : ¬ Int.fract x < 1-δ := not_lt_of_ge hx
    simp only [strip, hit, hnx, if_false, sub_zero] at hs
    have hi := (indicator_bounds (Int.fract x < δ)).1
    unfold hit at hi hbetween
    linarith
  have hy : Int.fract y = Int.fract x+(y-x-(k : ℝ)) := by
    have hw : |(y-(k : ℝ))-x| < δ := by
      rw [show (y-(k : ℝ))-x = y-x-(k : ℝ) by ring]
      exact h
    have he := fract_shift hw h0 h1
    rw [Int.fract_sub_intCast, show y-(k : ℝ)-x = y-x-(k : ℝ) by ring] at he
    exact he
  rw [abs_lt] at h
  have hsame : hit (Int.fract y < a) = hit (Int.fract x < a) := by
    by_cases hlo : Int.fract x < max 0 (a-δ)
    · have hx : Int.fract x < a-δ := by
        rcases lt_max_iff.mp hlo with hf | hf
        · exact (not_lt_of_ge (Int.fract_nonneg x) hf).elim
        · exact hf
      have hxa : Int.fract x < a := by linarith
      have hya : Int.fract y < a := by rw [hy]; linarith
      simp [hit,hxa,hya]
    · have hhi : ¬ Int.fract x < min 1 (a+δ) := by
        intro hh
        simp only [strip, hit, hh, hlo, if_true, if_false, sub_zero] at hs
        have hleft := (indicator_bounds (Int.fract x < δ)).1
        have hright := (indicator_bounds (Int.fract x < 1-δ)).2
        unfold hit at hleft hright
        linarith
      have hx : a+δ ≤ Int.fract x := by
        by_contra! hx
        exact hhi (lt_min (Int.fract_lt_one x) hx)
      have hxa : ¬ Int.fract x < a := by linarith
      have hya : ¬ Int.fract y < a := by rw [hy]; linarith
      simp [hit,hxa,hya]
  rw [hsame, sub_self, abs_zero] at hbad
  exact (not_lt_of_ge (strip_nonneg x ha ha' hδ)) hbad

private theorem rectangle_error {x y x' y' a b δ : ℝ} {k l : ℤ}
    (hx : |x'-x-(k : ℝ)| < δ) (hy : |y'-y-(l : ℝ)| < δ)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |hit (Int.fract x' < a ∧ Int.fract y' < b)-hit (Int.fract x < a ∧ Int.fract y < b)| ≤
      strip x a δ + strip y b δ := by
  let i := hit (Int.fract x < a)
  let j := hit (Int.fract y < b)
  let i' := hit (Int.fract x' < a)
  let j' := hit (Int.fract y' < b)
  have hi := indicator_bounds (Int.fract x < a)
  have hj' := indicator_bounds (Int.fract y' < b)
  rw [indicator_and, indicator_and]
  change |i'*j'-i*j| ≤ _
  rw [show i'*j'-i*j = (i'-i)*j'+i*(j'-j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hi.1, abs_of_nonneg hj'.1]
  have h₁ : |i'-i| * j' ≤ |i'-i| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj'.2 (abs_nonneg (i'-i))
  have h₂ : i * |j'-j| ≤ |j'-j| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi.2 (abs_nonneg (j'-j))
  exact (add_le_add h₁ h₂).trans
    (add_le_add (threshold_error hx hδ ha ha') (threshold_error hy hδ hb hb'))

private noncomputable def average (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, f i)/(N : ℝ)

private theorem average_add (f g : ℕ → ℝ) (N : ℕ) :
    average (fun n => f n+g n) N = average f N + average g N := by
  simp only [average, sum_add_distrib, add_div]

private theorem average_sub (f g : ℕ → ℝ) (N : ℕ) :
    average (fun n => f n-g n) N = average f N - average g N := by
  simp only [average, sum_sub_distrib, sub_div]

private theorem average_one :
    Tendsto (average (fun _ => 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hr : (N : ℝ) ≠ 0 := by positivity
  simp [average,hr]

private theorem marginalL {x y : ℕ → ℝ} (h : jointlyUniformModOne x y)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (average (fun i => hit (Int.fract (x i) < a))) atTop (𝓝 a) := by
  change Tendsto (fun N => average (fun i => hit (Int.fract (x i) < a)) N) atTop (𝓝 a)
  simpa [average,Int.fract_lt_one] using h a 1 ha ha' zero_le_one le_rfl

private theorem marginalR {x y : ℕ → ℝ} (h : jointlyUniformModOne x y)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Tendsto (average (fun i => hit (Int.fract (y i) < b))) atTop (𝓝 b) := by
  change Tendsto (fun N => average (fun i => hit (Int.fract (y i) < b)) N) atTop (𝓝 b)
  simpa [average,Int.fract_lt_one] using h 1 b zero_le_one le_rfl hb hb'

private noncomputable def stripMass (a δ : ℝ) : ℝ :=
  2*δ + (min 1 (a+δ)-max 0 (a-δ))

private theorem strip_mass_le (a δ : ℝ) : stripMass a δ ≤ 4*δ := by
  unfold stripMass
  linarith [min_le_right (1 : ℝ) (a+δ), le_max_right (0 : ℝ) (a-δ)]

private theorem strip_limit {x : ℕ → ℝ}
    (hx : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Tendsto (average (fun i => hit (Int.fract (x i) < a))) atTop (𝓝 a))
    {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Tendsto (average (fun i => strip (x i) a δ)) atTop (𝓝 (stripMass a δ)) := by
  have hδlo := hx δ hδ hδ'
  have hδhi := hx (1-δ) (by linarith) (by linarith)
  have hhi := hx (min 1 (a+δ)) (le_min zero_le_one (by linarith)) (min_le_left _ _)
  have hlo := hx (max 0 (a-δ)) (le_max_left _ _) (max_le zero_le_one (by linarith))
  have H := (hδlo.add (average_one.sub hδhi)).add (hhi.sub hlo)
  rw [show δ+(1-(1-δ))+(min 1 (a+δ)-max 0 (a-δ)) = stripMass a δ by unfold stripMass; ring] at H
  have heq : average (fun i => strip (x i) a δ) =
      fun N => average (fun i => hit (Int.fract (x i) < δ)) N +
        (average (fun _ => 1) N - average (fun i => hit (Int.fract (x i) < 1-δ)) N) +
        (average (fun i => hit (Int.fract (x i) < min 1 (a+δ))) N -
          average (fun i => hit (Int.fract (x i) < max 0 (a-δ))) N) := by
    funext N
    simp only [strip,average_add,average_sub]
  exact heq ▸ H

private theorem sum_initial_indicator (M N : ℕ) (hN : M ≤ N) :
    (∑ i ∈ range N, (if i < M then 1 else 0 : ℝ)) = (M : ℝ) := by
  rw [← Nat.add_sub_of_le hN, sum_range_add]
  have hl : (∑ i ∈ range M, (if i < M then 1 else 0 : ℝ)) = (M : ℝ) := by
    calc
      _ = ∑ _ ∈ range M, (1 : ℝ) := by
        exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
      _ = _ := by simp
  have hr : (∑ i ∈ range (N-M), (if M+i < M then 1 else 0 : ℝ)) = 0 := by
    exact sum_eq_zero fun i _ => if_neg (by omega)
  rw [hl,hr,add_zero]

private theorem average_abs_diff_le {f g e : ℕ → ℝ} {M N : ℕ} (hN : M ≤ N) (hN0 : 0 < N)
    (h : ∀ i : ℕ, |f i-g i| ≤ (if i < M then 1 else 0 : ℝ) + e i) :
    |average f N-average g N| ≤ (M : ℝ)/(N : ℝ) + average e N := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN0
  rw [← average_sub, average, abs_div, abs_of_pos hNreal, average, ← add_div]
  apply div_le_div_of_nonneg_right _ hNreal.le
  calc
    _ ≤ ∑ i ∈ range N, |f i-g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, ((if i < M then 1 else 0 : ℝ) + e i) :=
      sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_add_distrib, sum_initial_indicator M N hN]

/-- Joint uniformity is preserved by errors going to zero modulo one in both
coordinates. The integer part of each coordinate may vary arbitrarily. -/
theorem jointlyUniform_of_vanishingModOneError {x y x' y' : ℕ → ℝ}
    (h : jointlyUniformModOne x y) (hx : vanishingModOneError x x')
    (hy : vanishingModOneError y y') : jointlyUniformModOne x' y' := by
  intro a b ha ha' hb hb'
  let f := fun i => hit (Int.fract (x i) < a ∧ Int.fract (y i) < b)
  let g := fun i => hit (Int.fract (x' i) < a ∧ Int.fract (y' i) < b)
  change Tendsto (average g) atTop (𝓝 (a*b))
  have hf : Tendsto (average f) atTop (𝓝 (a*b)) := h a b ha ha' hb hb'
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1/2) (ε/32)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδbig : δ ≤ ε/32 := min_le_right _ _
  let e := fun i => strip (x i) a δ+strip (y i) b δ
  have he : Tendsto (average e) atTop (𝓝 (stripMass a δ+stripMass b δ)) := by
    have hL := strip_limit (fun _ => marginalL h) ha ha' hδ.le hδ'
    have hR := strip_limit (fun _ => marginalR h) hb hb' hδ.le hδ'
    change Tendsto (fun N => average e N) atTop (𝓝 (stripMass a δ+stripMass b δ))
    simpa only [e,average_add] using hL.add hR
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hx δ hδ).and (hy δ hδ))
  have herr : ∀ i : ℕ, |g i-f i| ≤ (if i < M then 1 else 0 : ℝ) + e i := by
    intro i
    by_cases hi : i < M
    · rw [if_pos hi]
      have hpos : 0 ≤ e i :=
        add_nonneg (strip_nonneg _ ha ha' hδ.le) (strip_nonneg _ hb hb' hδ.le)
      exact (indicator_diff _ _).trans (le_add_of_nonneg_right hpos)
    · rw [if_neg hi, zero_add]
      obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := hM i (le_of_not_gt hi)
      exact rectangle_error hk hl hδ.le ha ha' hb hb'
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(M : ℝ)/ε+1)
  obtain ⟨F,hF⟩ := (Metric.tendsto_atTop.1 hf) (ε/4) (by positivity)
  obtain ⟨E,hE⟩ := (Metric.tendsto_atTop.1 he) (ε/4) (by positivity)
  refine ⟨max M (max K (max F E)), ?_⟩
  intro N hN
  have hNM : M ≤ N := by omega
  have hNK : K ≤ N := by omega
  have hNF : F ≤ N := by omega
  have hNE : E ≤ N := by omega
  have hKc : (K : ℝ) ≤ N := by exact_mod_cast hNK
  have hNreal : 0 < (N : ℝ) := by
    have hnon : 0 ≤ 4*(M : ℝ)/ε := by positivity
    linarith
  have hNpos : 0 < N := by exact_mod_cast hNreal
  have hratio : (M : ℝ)/(N : ℝ) < ε/4 := by
    apply (div_lt_iff₀ hNreal).2
    have hq : 4*(M : ℝ)/ε < (N : ℝ) := by linarith
    have := (div_lt_iff₀ hε).1 hq
    linarith
  have hfa := hF N hNF
  have hea := hE N hNE
  rw [Real.dist_eq] at hfa hea ⊢
  have heBound : average e N < ε/2 := by
    have hlim := (abs_lt.mp hea).2
    linarith [strip_mass_le a δ, strip_mass_le b δ]
  have hd := average_abs_diff_le hNM hNpos herr
  rw [show average g N-a*b = (average g N-average f N)+(average f N-a*b) by ring]
  refine ((abs_add_le _ _).trans (add_le_add hd (le_of_lt hfa))).trans_lt ?_
  linarith only [hratio, heBound, hfa]

/-- A real error tending to zero also tends to zero modulo one. -/
theorem vanishingModOneError_of_real {x x' : ℕ → ℝ}
    (h : Tendsto (fun i => x' i-x i) atTop (𝓝 0)) : vanishingModOneError x x' := by
  intro ε hε
  obtain ⟨M,hM⟩ := (Metric.tendsto_atTop.1 h) ε hε
  refine eventually_atTop.2 ⟨M,fun i hi => ⟨0,?_⟩⟩
  simpa [Real.dist_eq] using hM i hi

/-- Joint uniformity is preserved by independent real errors tending to zero
in the two coordinates. -/
theorem jointlyUniform_of_vanishingRealError {x y x' y' : ℕ → ℝ}
    (h : jointlyUniformModOne x y)
    (hx : Tendsto (fun i => x' i-x i) atTop (𝓝 0))
    (hy : Tendsto (fun i => y' i-y i) atTop (𝓝 0)) : jointlyUniformModOne x' y' :=
  jointlyUniform_of_vanishingModOneError h (vanishingModOneError_of_real hx)
    (vanishingModOneError_of_real hy)

end OMA.JointBlocks

#print axioms OMA.JointBlocks.jointlyUniform_of_vanishingModOneError
#print axioms OMA.JointBlocks.jointlyUniform_of_vanishingRealError
