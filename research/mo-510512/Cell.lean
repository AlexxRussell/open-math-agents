import Mathlib

namespace OMA.PositiveEquidCell

noncomputable def low (t : ℝ) : ℝ := 1 - Real.sqrt (1 - t)

private theorem sqrt_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Real.sqrt (1 - t) ∧ Real.sqrt (1 - t) < 1 := by
  have hpos : 0 < 1 - t := by linarith
  have hroot := Real.sqrt_pos.2 hpos
  have hsquare := Real.sq_sqrt hpos.le
  exact ⟨hroot, by nlinarith⟩

theorem low_pos_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < low t ∧ low t < 1 := by
  obtain ⟨h0, h1⟩ := sqrt_bounds ht0 ht1
  constructor <;> unfold low <;> linarith

theorem low_pos_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < low t ∧ low t < 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  exact ⟨h0, by linarith⟩

theorem high_pos_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 2 - low t ∧ 2 - low t < 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  constructor <;> linarith

theorem fract_t {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : Int.fract t = t :=
  Int.fract_eq_self.2 ⟨ht0.le, ht1⟩

theorem fract_low_lt {t a : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Int.fract (low t) < a ↔ t < 2 * a - a ^ 2 := by
  obtain ⟨h0, h1⟩ := low_pos_lt_one ht0 ht1
  have hr := (sqrt_bounds ht0 ht1).1
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  rw [fract_t h0 h1]
  have hnon : 0 ≤ 1-a := by linarith
  have e : 1-a < Real.sqrt (1-t) ↔ (1-a)^2 < Real.sqrt (1-t)^2 :=
    (sq_lt_sq₀ hnon hr.le).symm
  unfold low
  constructor
  · intro h
    have := e.mp (by linarith)
    nlinarith
  · intro h
    have := e.mpr (by nlinarith)
    linarith

theorem fract_high_lt {t a : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) : Int.fract (2 - low t) < a ↔ 1 - a ^ 2 < t := by
  obtain ⟨hr, hr1⟩ := sqrt_bounds ht0 ht1
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  have hrep : 2 - low t = Real.sqrt (1-t) + 1 := by unfold low; ring
  rw [hrep, Int.fract_add_one, fract_t hr hr1]
  rw [← sq_lt_sq₀ hr.le ha0, hs]
  constructor <;> intro h <;> linarith

theorem product {t : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) :
    low t * (2 - low t) = t := by
  have hs := Real.sq_sqrt (show 0 ≤ 1-t by linarith)
  unfold low
  nlinarith

end OMA.PositiveEquidCell
