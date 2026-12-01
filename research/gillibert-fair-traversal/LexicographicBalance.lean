import Mathlib

/-! Arithmetic bounds and marginal identities for the regular lexicographic product construction. -/

namespace OMA.LexicographicBalance

theorem edge_marginal {b d δ : ℚ} (hb : 0 < b) (hd : 0 < d) (hδ : 0 ≤ δ) :
    2 * (b - b * δ / (b * d + δ)) / (d * b ^ 2) = 2 / (b * d + δ) := by
  have hsum : 0 < b*d+δ := add_pos_of_pos_of_nonneg (mul_pos hb hd) hδ
  field_simp [hb.ne', hd.ne', hsum.ne']
  ring

theorem internal_count_le {b d δ : ℚ} (hd : 1 ≤ d) (hb : d+1 ≤ b)
    (hδ : 0 ≤ δ) (hδb : δ ≤ b) :
    b*δ/(b*d+δ) ≤ b-d := by
  have hd0 : 0 < d := by linarith
  have hb0 : 0 < b := by linarith
  have hs : 0 < b*d+δ := add_pos_of_pos_of_nonneg (mul_pos hb0 hd0) hδ
  have hd1 : 0 < d+1 := by linarith
  calc
    b*δ/(b*d+δ) ≤ b/(d+1) := by
      apply (div_le_div_iff₀ hs hd1).2
      nlinarith only [mul_nonneg (mul_nonneg hb0.le hd0.le) (sub_nonneg.mpr hδb)]
    _ ≤ b-d := by
      apply (div_le_iff₀ hd1).2
      nlinarith only [mul_nonneg hd0.le (sub_nonneg.mpr hb)]

theorem small_fiber_internal_lt_one {b d δ : ℚ} (hb : 0 < b) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδb : δ < b) (hbd : b ≤ d) :
    b*δ/(b*d+δ) < 1 := by
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hb hd) hδ)).2
  have hδd : δ < d := hδb.trans_le hbd
  nlinarith only [mul_pos hb (sub_pos.mpr hδd), hδ]

private theorem concave_nonneg {a c e l u x : ℚ} (ha : 0 ≤ a) (hlu : l < u)
    (hlx : l ≤ x) (hxu : x ≤ u)
    (hl : 0 ≤ -a*l*l+c*l+e) (hu : 0 ≤ -a*u*u+c*u+e) :
    0 ≤ -a*x*x+c*x+e := by
  apply (mul_nonneg_iff_of_pos_left (sub_pos.mpr hlu)).1
  calc
    0 ≤ (u-x)*(-a*l*l+c*l+e) + (x-l)*(-a*u*u+c*u+e) +
        a*(u-l)*(x-l)*(u-x) := by
      have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hxu) hl)
        (mul_nonneg (sub_nonneg.mpr hlx) hu)
      exact add_nonneg h (mul_nonneg
        (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hlu.le)) (sub_nonneg.mpr hlx))
        (sub_nonneg.mpr hxu))
    _ = (u-l)*(-a*x*x+c*x+e) := by ring

private theorem gap_of_polynomial {b d δ : ℚ} (hb : 0 < b) (hd : 0 < d) (hδ : 0 ≤ δ)
    (h : 0 ≤ b*δ*(b*d-δ-2)-2*(δ+1)*(δ+b*d)) :
    b*δ/(δ+b*d) + 1 ≤ b*δ/(2*(δ+1)) := by
  have ha : 0 < 2*(δ+1) := by positivity
  have hx : 0 < δ+b*d := add_pos_of_nonneg_of_pos hδ (mul_pos hb hd)
  apply (le_div_iff₀ ha).2
  refine le_of_mul_le_mul_right ?_ hx
  calc
    _ = (b*δ+(δ+b*d))*(2*(δ+1)) := by field_simp [hx.ne']
    _ ≤ _ := by nlinarith only [h]

theorem equitable_gap_large_base {b δ : ℚ} (hb : 8 ≤ b)
    (hδ : 1 ≤ δ) (hδb : δ ≤ b-1) :
    b*δ/(δ+2*b) + 1 ≤ b*δ/(2*(δ+1)) := by
  rw [mul_comm (2 : ℚ) b]
  apply gap_of_polynomial (by linarith : 0 < b) (by norm_num : (0:ℚ)<2) (by linarith)
  have h₁ : 0 ≤ -(b+2)*1*1 + (2*b^2-6*b-2)*1 - 4*b := by
    nlinarith only [sq_nonneg (b-8), hb]
  have h₂ : 0 ≤ -(b+2)*(b-1)*(b-1) + (2*b^2-6*b-2)*(b-1) - 4*b := by
    have hpoly : 0 ≤ b*b-8*b+3 := by
      nlinarith only [mul_nonneg (show 0≤b by linarith) (show 0≤b-8 by linarith)]
    nlinarith only [mul_nonneg (show 0≤b by linarith) hpoly]
  have hx := concave_nonneg (a:=b+2) (c:=2*b^2-6*b-2) (e:= -4*b)
    (by linarith) (by linarith) hδ hδb (by simpa [sub_eq_add_neg] using h₁)
    (by simpa [sub_eq_add_neg] using h₂)
  nlinarith only [hx]

theorem equitable_gap_sparse_degree_one {b δ : ℚ} (hb : 10 ≤ b)
    (hδ : 1 ≤ δ) (hδb : δ ≤ b/2-1) :
    b*δ/(δ+b) + 1 ≤ b*δ/(2*(δ+1)) := by
  suffices b*δ/(δ+b*1) + 1 ≤ b*δ/(2*(δ+1)) by simpa
  apply gap_of_polynomial (by linarith : 0 < b) (by norm_num : (0:ℚ)<1) (by linarith)
  have h₁ : 0 ≤ -(b+2)*1*1 + (b^2-4*b-2)*1 - 2*b := by
    nlinarith only [sq_nonneg (b-10), hb]
  have h₂ : 0 ≤ -(b+2)*(b/2-1)*(b/2-1) + (b^2-4*b-2)*(b/2-1) - 2*b := by
    have hpoly : 0 ≤ b^2/4-5*b/2+2 := by
      nlinarith only [mul_nonneg (show 0≤b by linarith) (show 0≤b-10 by linarith)]
    nlinarith only [mul_nonneg (show 0≤b by linarith) hpoly]
  have hx := concave_nonneg (a:=b+2) (c:=b^2-4*b-2) (e:= -2*b)
    (by linarith) (by linarith) hδ hδb (by simpa [sub_eq_add_neg] using h₁)
    (by simpa [sub_eq_add_neg] using h₂)
  nlinarith only [hx]

theorem uniform_endpoint {b r : ℚ} (hb : 0 < b) (hr : r < b) :
    (1 - (1/2)*(2*r/b))/(b-r) = 1/b := by
  have hne : b-r ≠ 0 := (sub_pos.mpr hr).ne'
  field_simp [hb.ne', hne]

theorem small_base_ge_two :
    ∀ (b δ d : Fin 8), 2 ≤ d.val → d.val < b.val →
      1 ≤ δ.val → δ.val < b.val → (b.val*δ.val)%2=0 →
      (b.val ≠ 4 ∨ δ.val ≠ 3 ∨ d.val ≠ 2) →
      ⌈(b.val : ℚ)*δ.val / ((δ.val : ℚ)+b.val*d.val)⌉ ≤
        ⌊(b.val : ℚ)*δ.val/(2*((δ.val : ℚ)+1))⌋ := by
  decide +kernel

theorem small_sparse_degree_one :
    ∀ (b δ : Fin 10), 2 ≤ b.val → 1 ≤ δ.val →
      δ.val < b.val/2 → (b.val*δ.val)%2=0 →
      ⌈(b.val : ℚ)*δ.val / ((δ.val : ℚ)+b.val)⌉ ≤
        ⌊(b.val : ℚ)*δ.val/(2*((δ.val : ℚ)+1))⌋ := by
  decide +kernel

end OMA.LexicographicBalance

#print axioms OMA.LexicographicBalance.edge_marginal
#print axioms OMA.LexicographicBalance.equitable_gap_large_base
#print axioms OMA.LexicographicBalance.equitable_gap_sparse_degree_one
#print axioms OMA.LexicographicBalance.small_base_ge_two
#print axioms OMA.LexicographicBalance.small_sparse_degree_one
#print axioms OMA.LexicographicBalance.internal_count_le
#print axioms OMA.LexicographicBalance.small_fiber_internal_lt_one
#print axioms OMA.LexicographicBalance.uniform_endpoint
