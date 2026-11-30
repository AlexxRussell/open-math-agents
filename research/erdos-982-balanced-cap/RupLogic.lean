import Mathlib.Data.Nat.Bitwise

/-! A sound checker for ordered RUP additions. -/

namespace OMAProof.BalancedCaps982

def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def opposite (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1

private def add (taken : Nat) (l : Nat) : Nat :=
  let p := 2 ^ l
  if taken / p % 2 = 0 then taken + p else taken

private def bit (taken l : Nat) : Bool := taken / 2 ^ l % 2 == 1

private theorem bit_eq (m j : Nat) : bit m j = m.testBit j := by
  apply Bool.eq_iff_iff.mpr
  simp [bit, Nat.testBit_eq_decide_div_mod_eq]

private theorem add_eq (m l : Nat) : add m l = m ||| 2 ^ l := by
  unfold add
  dsimp only
  split_ifs with hm
  · let p := 2^l
    let q := m / p
    let r := m % p
    have hq : q % 2 = 0 := hm
    have hr : r < p := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h : m = q * 2^l + r := (Nat.div_add_mod' _ _).symm
    have h' : m + 2^l = (q+1) * 2^l + r := by rw [h, Nat.add_mul, Nat.one_mul]; omega
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    rw [h', h]
    rw [Nat.mul_comm (q+1), Nat.mul_comm q]
    rw [Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr]
    by_cases hj : j < l
    · simp [hj, show l ≠ j by omega]
    · simp only [hj, ↓reduceIte]
      by_cases he : j = l
      · subst j
        have : (q+1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hq, this]
      · have hs : j-l = (j-l-1)+1 := by omega
        have hdiv : (q+1)/2 = q/2 := by omega
        rw [hs, ← Nat.testBit_div_two, hdiv, Nat.testBit_div_two]
        simp [show l ≠ j by omega]
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : l = j
    · subst j
      have : m / 2 ^ l % 2 = 1 := by omega
      simp [Nat.testBit_eq_decide_div_mod_eq, this]
    · simp [hj]

private theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

def evalLit (a : Nat → Bool) (l : Nat) : Bool := a (l/2) == (l % 2 == 0)

private theorem eval_opposite (a : Nat → Bool) (l : Nat) : evalLit a (opposite l) = !evalLit a l := by
  unfold opposite evalLit
  split_ifs with h
  · have h1 : (l+1)/2 = l/2 := by omega
    have h2 : (l+1)%2 = 1 := by omega
    cases hv : a (l/2) <;> simp_all

  · have h1 : (l-1)/2 = l/2 := by omega
    have h2 : (l-1)%2 = 0 := by omega
    cases hv : a (l/2) <;> simp_all


def evalClause (a : Nat → Bool) (xs : List Nat) : Bool := xs.any (evalLit a)

private def Rejects (a : Nat → Bool) (taken : Nat) : Prop :=
  ∀ l, bit taken l = true → evalLit a l = false

private theorem rejects_zero (a : Nat → Bool) : Rejects a 0 := by simp [Rejects, bit]

private theorem rejects_add {a : Nat → Bool} {taken l : Nat} (h : Rejects a taken)
    (hl : evalLit a l = false) : Rejects a (add taken l) := by
  intro j hj
  rw [bit_eq, add_eq, Nat.testBit_or, ← bit_eq, Nat.testBit_two_pow] at hj
  rcases Bool.or_eq_true_iff.mp hj with hj|hj
  · exact h _ hj
  · simpa [of_decide_eq_true hj] using hl

private def litFalse (taken : Nat) (l : Nat) : Bool := bit taken l

private inductive State where
  | conflict | unit (l : Nat) | unknown

private def inspect (taken : Nat) : List Nat → State
  | [] => .conflict
  | l :: rest =>
    if litFalse taken l then inspect taken rest
    else if rest.all (litFalse taken) then .unit l
    else .unknown

private theorem inspect_sound {a : Nat → Bool} {taken : Nat} (hr : Rejects a taken) :
    ∀ xs, match inspect taken xs with
    | .conflict => evalClause a xs = false
    | .unit l => evalClause a xs = evalLit a l
    | .unknown => True := by
  intro xs
  induction xs with
  | nil => rfl
  | cons l rest ih =>
    rw [inspect]
    split_ifs with h h'
    · have he : evalClause a (l :: rest) = evalClause a rest := by
        show (evalLit a l || evalClause a rest) = _
        rw [hr l h, Bool.false_or]
      rw [he]
      exact ih
    · have ha : evalClause a rest = false := by
        unfold evalClause
        rw [List.any_eq_false]
        intro u hu
        rw [hr u (List.all_eq_true.mp h' u hu)]
        decide
      show (evalLit a l || evalClause a rest) = _
      simp [ha]
    · trivial

private def run (cs : Nat → List Nat) (i : Nat) (taken : Nat) : List Nat → Bool
  | [] => false
  | j :: rest => j < i && match inspect taken (cs j) with
    | .conflict => true
    | .unit l => forceNat (add taken (opposite l)) fun next => run cs i next rest
    | .unknown => false

private theorem run_sound {cs : Nat → List Nat} {a : Nat → Bool} {i : Nat}
    (prev : ∀ j < i, evalClause a (cs j) = true) (hints : List Nat) :
    ∀ taken, Rejects a taken → run cs i taken hints = true → False := by
  induction hints with
  | nil => simp [run]
  | cons j rest ih =>
    intro taken ht h
    have hj : j < i := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hs := inspect_sound ht (cs j)
    have hv := prev j hj
    have hc := (Bool.and_eq_true_iff.mp h).2
    cases h' : inspect taken (cs j) with
    | conflict =>
      rw [h'] at hs
      rw [hv] at hs
      contradiction
    | unit l =>
      rw [h'] at hs hc
      have hl : evalLit a (opposite l) = false := by
        rw [eval_opposite, ← hs, hv]
        rfl
      change forceNat (add taken (opposite l)) (fun next => run cs i next rest) = true at hc
      rw [forceNat_eq] at hc
      exact ih _ (rejects_add ht hl) hc
    | unknown =>
      rw [h'] at hc
      contradiction

private theorem rejects_fold {a : Nat → Bool} (xs : List Nat) (t : Nat) (h : Rejects a t)
    (hs : ∀ l ∈ xs, evalLit a l = false) : Rejects a (xs.foldl add t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons l rest ih =>
    exact ih _ (rejects_add h (hs l (by simp))) (fun j hj => hs j (by simp [hj]))

def rowOK (cs : Nat → List Nat) (hs : Nat → List Nat) (i : Nat) : Bool :=
  run cs i ((cs i).foldl add 0) (hs i)

theorem rowOK_sound {cs : Nat → List Nat} {hs : Nat → List Nat} {a : Nat → Bool} {i : Nat}
    (prev : ∀ j < i, evalClause a (cs j) = true) (h : rowOK cs hs i = true) :
    evalClause a (cs i) = true := by
  cases hval : evalClause a (cs i)
  · exfalso
    have hs' : ∀ l ∈ cs i, evalLit a l = false := by
      intro l hl
      exact Bool.eq_false_of_not_eq_true (List.any_eq_false.mp hval l hl)
    exact run_sound prev _ _ (rejects_fold _ _ (rejects_zero a) hs') h
  · rfl

def rangeOK (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && rangeOK f n (i+1)

theorem rangeOK_sound {f : Nat → Bool} {n i : Nat} (h : rangeOK f n i = true) :
    ∀ j, i ≤ j → j < i+n → f j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro j hj hj'
    have ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : j = i
    · simpa [he] using h₀
    · exact ih h₁ j (by omega) (by omega)

end OMAProof.BalancedCaps982
