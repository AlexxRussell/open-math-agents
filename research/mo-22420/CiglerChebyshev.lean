import Mathlib

/-!
# Polynomial identities for Cigler's matrices

The polynomials are the monic Chebyshev polynomials of the second kind,
evaluated at an arbitrary element of a commutative ring.  The identities here
control the folded columns and the determinant in the twice-shifted case.
-/

namespace Cigler

variable {R : Type*} [CommRing R]

def U (x : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | n + 2 => x * U x (n + 1) - U x n

@[simp] theorem U_zero (x : R) : U x 0 = 1 := rfl
@[simp] theorem U_one (x : R) : U x 1 = x := rfl

theorem add_indices (x : R) (a b : ℕ) :
    U x (a+b+2) = U x (a+1)*U x (b+1) - U x a*U x b := by
  induction b using Nat.twoStepInduction with
  | zero => simp [U]; ring
  | one => simp [U]; ring
  | more b ih ih' =>
    rw [show a+(b+2)+2 = (a+b+2)+2 by omega, U,
        show a+b+2+1 = a+(b+1)+2 by omega, ih', ih]
    change _ = U x (a+1) * (x * U x (b+2) - U x (b+1)) - U x a * U x (b+2)
    rw [show U x (b + 2) = x * U x (b+1) - U x b from rfl]
    ring

theorem cassini (x : R) (n : ℕ) :
    U x (n+1)^2 - U x n * U x (n+2) = 1 := by
  induction n with
  | zero => simp [U]; ring
  | succ n ih =>
    change (x * U x (n+1) - U x n)^2 -
      U x (n+1) * (x * (x * U x (n+1) - U x n) - U x (n+1)) = 1
    change U x (n+1)^2 - U x n * (x * U x (n+1) - U x n) = 1 at ih
    calc
      _ = U x (n+1)^2 - U x n * (x * U x (n+1) - U x n) := by ring
      _ = 1 := ih

def V (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n+2 => x*V x (n+1)-V x n

/-- The column sum at equal distances on the two sides of a zero residue. -/
theorem symmetric_indices (x : R) (b a : ℕ) :
    U x (b+a+a) + U x b = V x a * U x (b+a) := by
  induction a using Nat.twoStepInduction generalizing b with
  | zero => simp [V]; ring
  | one => simp [V,U]
  | more a ih ih' =>
    have h₁ := ih' (b+1)
    have h₀ := ih (b+2)
    rw [show b+1+(a+1)+(a+1) = b+a+a+3 by omega,
        show b+1+(a+1) = b+a+2 by omega] at h₁
    rw [show b+2+a+a = b+a+a+2 by omega, show b+2+a = b+a+2 by omega] at h₀
    rw [show b+(a+2)+(a+2) = (b+a+a+2)+2 by omega,
        show b+(a+2) = b+a+2 by omega, V]
    have hhigh : U x ((b+a+a+2)+2) = x * U x (b+a+a+3) - U x (b+a+a+2) := rfl
    have hlow : U x (b+2) = x * U x (b+1) - U x b := rfl
    linear_combination hhigh + x*h₁ - h₀ + hlow

/-- The multiplication table giving Cigler's unshifted entries. -/
theorem fusion (x : R) (a b : ℕ) :
    U x a * U x (a+b) = ∑ j ∈ Finset.range (a+1), U x (b+2*j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := add_indices x a (a+b)
    rw [show a+(a+b)+2=b+2*(a+1) by omega] at h
    rw [show a+1+b=a+b+1 by omega]
    linear_combination -h

theorem V_eq_difference (x : R) (n : ℕ) : V x (n+2) = U x (n+2) - U x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U,V]; ring
  | one => simp [U,V]; ring
  | more n ih ih' =>
    change x * V x (n+1+2) - V x (n+2) =
      (x * U x (n+1+2) - U x (n+2)) - U x (n+2)
    rw [ih', ih]
    have h : U x (n+2) = x*U x (n+1)-U x n := rfl
    linear_combination h

theorem double_odd (x : R) (l : ℕ) : U x ((l+1)+(l+1)-1) = U x l * V x (l+1) := by
  cases l with
  | zero => simp [U,V]
  | succ a =>
    have h := add_indices x a (a+1)
    rw [show a+1+1+(a+1+1)-1 = a+(a+1)+2 by omega, h, V_eq_difference]
    ring

/-- The quotient that survives folding is another Chebyshev polynomial. -/
theorem multiple_angle (x : R) (l q : ℕ) :
    U x ((q+1)*(l+1)-1) = U x l * U (V x (l+1)) q := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1+1)*(l+1)-1 = (l+1)+(l+1)-1 by omega, double_odd, U_one]
  | more q ih ih' =>
    let b := (q+1)*(l+1)-1
    have hb : b+(l+1) = (q+1+1)*(l+1)-1 := by
      dsimp [b]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hc : b+(l+1)+(l+1) = (q+2+1)*(l+1)-1 := by
      dsimp [b]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
      omega
    have h := symmetric_indices x b (l+1)
    rw [hc, hb, ih'] at h
    change U x ((q+1)*(l+1)-1) = _ at ih
    change U x b = _ at ih
    rw [ih] at h
    change _ = U x l * (V x (l+1)* U (V x (l+1)) (q+1) - U (V x (l+1)) q)
    linear_combination h

open Polynomial

/-- Christoffel-Darboux at equal arguments, with positive integer specializations. -/
theorem wronskian (n : ℕ) :
    derivative (U (X : ℤ[X]) (n+1)) * U X n -
      U X (n+1) * derivative (U X n) =
      ∑ i ∈ Finset.range (n+1), U X i ^ 2 := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change derivative (X*U X (n+1) - U X n) * U X (n+1) -
      (X*U X (n+1) - U X n) * derivative (U X (n+1)) = _
    rw [map_sub, derivative_mul, derivative_X, one_mul, ← ih]
    ring

end Cigler

#print axioms Cigler.multiple_angle
#print axioms Cigler.fusion
#print axioms Cigler.symmetric_indices
#print axioms Cigler.wronskian
#print axioms Cigler.cassini
