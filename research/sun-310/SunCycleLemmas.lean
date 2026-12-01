import SunCycleBase

namespace SunFive

variable {K : Type*} [Field K]

theorem fixedCycle (x : Fin 5 → K) (ok : Admissible x)
    (h0 : ¬ (Bad x 0 1 2 3))
    (h2 : ¬ (Bad x 0 1 3 4))
    (h12 : ¬ (Bad x 1 2 3 4))
    (h9 : ¬ (Bad x 0 4 1 2))
    (h11 : ¬ (Bad x 0 4 2 3))
    : Rainbow x := by
  constructor
  · intro i j heq
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change x 0 + x 1 = x 1 + x 2 at heq
      have hn := ok.injective.ne (by decide : (0 : Fin 5) ≠ 2)
      apply hn
      linear_combination heq
    · exfalso
      change x 0 + x 1 = x 2 + x 3 at heq
      apply h0
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 0 + x 1 = x 3 + x 4 at heq
      apply h2
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 0 + x 1 = x 4 + x 0 at heq
      have hn := ok.injective.ne (by decide : (1 : Fin 5) ≠ 4)
      apply hn
      linear_combination heq
    · exfalso
      change x 1 + x 2 = x 0 + x 1 at heq
      have hn := ok.injective.ne (by decide : (2 : Fin 5) ≠ 0)
      apply hn
      linear_combination heq
    · rfl
    · exfalso
      change x 1 + x 2 = x 2 + x 3 at heq
      have hn := ok.injective.ne (by decide : (1 : Fin 5) ≠ 3)
      apply hn
      linear_combination heq
    · exfalso
      change x 1 + x 2 = x 3 + x 4 at heq
      apply h12
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 1 + x 2 = x 4 + x 0 at heq
      apply h9
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 2 + x 3 = x 0 + x 1 at heq
      apply h0
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 2 + x 3 = x 1 + x 2 at heq
      have hn := ok.injective.ne (by decide : (3 : Fin 5) ≠ 1)
      apply hn
      linear_combination heq
    · rfl
    · exfalso
      change x 2 + x 3 = x 3 + x 4 at heq
      have hn := ok.injective.ne (by decide : (2 : Fin 5) ≠ 4)
      apply hn
      linear_combination heq
    · exfalso
      change x 2 + x 3 = x 4 + x 0 at heq
      apply h11
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 + x 4 = x 0 + x 1 at heq
      apply h2
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 + x 4 = x 1 + x 2 at heq
      apply h12
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 + x 4 = x 2 + x 3 at heq
      have hn := ok.injective.ne (by decide : (4 : Fin 5) ≠ 2)
      apply hn
      linear_combination heq
    · rfl
    · exfalso
      change x 3 + x 4 = x 4 + x 0 at heq
      have hn := ok.injective.ne (by decide : (3 : Fin 5) ≠ 0)
      apply hn
      linear_combination heq
    · exfalso
      change x 4 + x 0 = x 0 + x 1 at heq
      have hn := ok.injective.ne (by decide : (4 : Fin 5) ≠ 1)
      apply hn
      linear_combination heq
    · exfalso
      change x 4 + x 0 = x 1 + x 2 at heq
      apply h9
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 4 + x 0 = x 2 + x 3 at heq
      apply h11
      apply Or.inl
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 4 + x 0 = x 3 + x 4 at heq
      have hn := ok.injective.ne (by decide : (0 : Fin 5) ≠ 3)
      apply hn
      linear_combination heq
    · rfl
  · intro i j heq
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      change x 0 * x 1 = x 1 * x 2 at heq
      have hn := ok.injective.ne (by decide : (0 : Fin 5) ≠ 2)
      apply mul_ne_zero (ok.nonzero 1) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 0 * x 1 = x 2 * x 3 at heq
      apply h0
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 0 * x 1 = x 3 * x 4 at heq
      apply h2
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 0 * x 1 = x 4 * x 0 at heq
      have hn := ok.injective.ne (by decide : (1 : Fin 5) ≠ 4)
      apply mul_ne_zero (ok.nonzero 0) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 1 * x 2 = x 0 * x 1 at heq
      have hn := ok.injective.ne (by decide : (2 : Fin 5) ≠ 0)
      apply mul_ne_zero (ok.nonzero 1) (sub_ne_zero.mpr hn)
      linear_combination heq
    · rfl
    · exfalso
      change x 1 * x 2 = x 2 * x 3 at heq
      have hn := ok.injective.ne (by decide : (1 : Fin 5) ≠ 3)
      apply mul_ne_zero (ok.nonzero 2) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 1 * x 2 = x 3 * x 4 at heq
      apply h12
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 1 * x 2 = x 4 * x 0 at heq
      apply h9
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 2 * x 3 = x 0 * x 1 at heq
      apply h0
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 2 * x 3 = x 1 * x 2 at heq
      have hn := ok.injective.ne (by decide : (3 : Fin 5) ≠ 1)
      apply mul_ne_zero (ok.nonzero 2) (sub_ne_zero.mpr hn)
      linear_combination heq
    · rfl
    · exfalso
      change x 2 * x 3 = x 3 * x 4 at heq
      have hn := ok.injective.ne (by decide : (2 : Fin 5) ≠ 4)
      apply mul_ne_zero (ok.nonzero 3) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 2 * x 3 = x 4 * x 0 at heq
      apply h11
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 * x 4 = x 0 * x 1 at heq
      apply h2
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 * x 4 = x 1 * x 2 at heq
      apply h12
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 3 * x 4 = x 2 * x 3 at heq
      have hn := ok.injective.ne (by decide : (4 : Fin 5) ≠ 2)
      apply mul_ne_zero (ok.nonzero 3) (sub_ne_zero.mpr hn)
      linear_combination heq
    · rfl
    · exfalso
      change x 3 * x 4 = x 4 * x 0 at heq
      have hn := ok.injective.ne (by decide : (3 : Fin 5) ≠ 0)
      apply mul_ne_zero (ok.nonzero 4) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 4 * x 0 = x 0 * x 1 at heq
      have hn := ok.injective.ne (by decide : (4 : Fin 5) ≠ 1)
      apply mul_ne_zero (ok.nonzero 0) (sub_ne_zero.mpr hn)
      linear_combination heq
    · exfalso
      change x 4 * x 0 = x 1 * x 2 at heq
      apply h9
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 4 * x 0 = x 2 * x 3 at heq
      apply h11
      apply Or.inr
      simpa only [add_comm, mul_comm, eq_comm] using heq
    · exfalso
      change x 4 * x 0 = x 3 * x 4 at heq
      have hn := ok.injective.ne (by decide : (0 : Fin 5) ≠ 3)
      apply mul_ne_zero (ok.nonzero 4) (sub_ne_zero.mpr hn)
      linear_combination heq
    · rfl

theorem failed (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x) :
    Bad x 0 1 2 3 ∨ Bad x 0 1 3 4 ∨ Bad x 1 2 3 4 ∨ Bad x 0 4 1 2 ∨ Bad x 0 4 2 3 := by
  by_contra h
  simp only [not_or] at h
  apply no id Function.bijective_id
  apply fixedCycle x ok
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

end SunFive
