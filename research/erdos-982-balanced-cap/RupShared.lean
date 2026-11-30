import RupLogic
import RupData

/-! Shared logical replay checks. -/

namespace OMAProof.BalancedCaps982
open Data
def checkRow : Nat → Bool := rowOK clause hints

def Checked (f : Nat → Bool) (a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → f j = true

theorem join {f : Nat → Bool} {a b c : Nat} (hl : Checked f a b) (hr : Checked f b c) :
    Checked f a c := by
  intro j h₁ h₂
  by_cases hj : j < b
  · exact hl j h₁ hj
  · exact hr j (by omega) h₂

theorem checkRange {f : Nat → Bool} (a n : Nat) (h : rangeOK f n a = true) :
    Checked f a (a+n) := rangeOK_sound h

end OMAProof.BalancedCaps982
