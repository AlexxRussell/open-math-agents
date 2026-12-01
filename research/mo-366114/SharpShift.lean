import Mathlib

/-!
# A first-moment obstruction to low-degree binary modular shifts

The finite-field degree result applies to an enumeration whose two halves
differ by a fixed nonzero field element. A binary basis provides such an
enumeration, with the highest basis vector as the difference.
-/

namespace SharpShift

open scoped BigOperators

private theorem sum_evals_eq_zero {K : Type*} [Field K] [Fintype K]
    (p : Polynomial K) (hp : p.natDegree < Fintype.card K - 1) :
    (∑ x : K, p.eval x) = 0 := by
  classical
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one K i, mul_zero]
  exact (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hp

private theorem sum_top_power {K : Type*} [Field K] [Fintype K]
    (hq : 1 < Fintype.card K) : (∑ x : K, x^(Fintype.card K-1)) = -1 := by
  classical
  have hn : Fintype.card K - 1 ≠ 0 := by omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)), zero_pow hn, add_zero]
  have units (x : K) (hx : x ∈ Finset.univ.erase 0) : x^(Fintype.card K-1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one x (Finset.ne_of_mem_erase hx)
  rw [Finset.sum_congr rfl units, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
    Finset.card_univ, nsmul_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one,
    FiniteField.cast_card_eq_zero, zero_sub]

private theorem sum_evals_eq_neg_coeff {K : Type*} [Field K] [Fintype K]
    (p : Polynomial K) (hq : 1 < Fintype.card K) (hp : p.natDegree < Fintype.card K) :
    (∑ x : K, p.eval x) = -p.coeff (Fintype.card K-1) := by
  classical
  by_cases lt : p.natDegree < Fintype.card K - 1
  · rw [sum_evals_eq_zero p lt, Polynomial.coeff_eq_zero_of_natDegree_lt lt, neg_zero]
  have deg : p.natDegree = Fintype.card K - 1 := by omega
  simp_rw [Polynomial.eval_eq_sum_range, deg]
  rw [Finset.sum_comm, Finset.sum_range_succ]
  simp_rw [← Finset.mul_sum]
  have init : (∑ i ∈ Finset.range (Fintype.card K-1),
      p.coeff i * (∑ x : K, x^i)) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by
      rw [FiniteField.sum_pow_lt_card_sub_one K i (Finset.mem_range.mp hi), mul_zero]
  rw [init, zero_add, sum_top_power hq, mul_neg_one]

private theorem window_shift {K : Type*} [Field K] [CharP K 2]
    (e : ℕ → K) (h : ℕ) (b : K) (half : ∀ i, e (i + h) = e i + b) (y : ℕ) :
    (∑ i ∈ Finset.range h, e (i + y)) = (∑ i ∈ Finset.range h, e i) + y • b := by
  let S (j : ℕ) := ∑ i ∈ Finset.range h, e (i + j)
  have step (j : ℕ) : S (j+1) = S j + b := by
    have first : (∑ i ∈ Finset.range (h+1), e (i + j)) = S (j+1) + e j := by
      rw [Finset.sum_range_succ']
      simp [S, Nat.add_assoc, Nat.add_comm 1 j]
    have last : (∑ i ∈ Finset.range (h+1), e (i + j)) = S j + e j + b := by
      rw [Finset.sum_range_succ, Nat.add_comm h j, half]
      simp only [S, add_assoc]
    rw [first] at last
    linear_combination last
  change S y = S 0 + y • b
  induction y with
  | zero => simp
  | succ y ih => rw [step, ih, succ_nsmul, add_assoc]

private theorem sum_eq_range {K A : Type*} [Fintype K] [AddCommMonoid A]
    (q : ℕ) (e : ℕ → K) (card : Fintype.card K = q)
    (hinj : Set.InjOn e (Set.Iio q)) (f : K → A) :
    (∑ i ∈ Finset.range q, f (e i)) = ∑ x : K, f x := by
  let en (i : Fin q) := e i.val
  have bij : Function.Bijective en := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j eq => Fin.ext (hinj i.isLt j.isLt eq), ?_⟩
    simpa using card.symm
  let E := Equiv.ofBijective en bij
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv E _ _ fun _ => rfl

private theorem shift_moment {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (h y : ℕ) (e : ℕ → K) (b : K) (P : Polynomial K)
    (card : Fintype.card K = 2*h) (hinj : Set.InjOn e (Set.Iio (2*h)))
    (half : ∀ i, e (i+h) = e i+b) (odd : Odd y)
    (eval_shift : ∀ i < 2*h, P.eval (e i) = e (i+y)) :
    (∑ x : K, x * (P.eval x + x)) = b*b := by
  classical
  let f (x : K) := x * (P.eval x + x)
  rcases odd with ⟨k, hk⟩
  have odd_smul : y • b = b := by
    rw [hk, add_nsmul, two_mul, add_nsmul, ← two_nsmul, CharTwo.two_nsmul, zero_add, one_nsmul]
  change (∑ x : K, f x) = b*b
  rw [← sum_eq_range (2*h) e card hinj f, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have pair (i : ℕ) (hi : i ∈ Finset.range h) :
      f (e i) + f (e (h+i)) = b * (e (i+y) + e i) := by
    have ih := Finset.mem_range.mp hi
    rw [Nat.add_comm h i]
    simp only [f, eval_shift i (by omega), eval_shift (i+h) (by omega)]
    rw [show i+h+y = (i+y)+h by omega, half (i+y), half i]
    have cancel : e (i+y) + b + (e i + b) = e (i+y) + e i := by
      calc
        _ = (e (i+y) + e i) + (b+b) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [cancel, ← add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [Finset.sum_congr rfl pair, ← Finset.mul_sum, Finset.sum_add_distrib, window_shift e h b half y,
    odd_smul]
  have zero := CharTwo.add_self_eq_zero (∑ i ∈ Finset.range h, e i)
  linear_combination b * zero

/-- An odd shift of a half-periodic enumeration has degree at least `q - 2`. -/
theorem natDegree_odd_shift {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (h y : ℕ) (e : ℕ → K) (b : K) (P : Polynomial K)
    (card : Fintype.card K = 2*h) (hh : 2 ≤ h)
    (hinj : Set.InjOn e (Set.Iio (2*h))) (hb : b ≠ 0)
    (half : ∀ i, e (i+h) = e i+b) (odd : Odd y)
    (eval_shift : ∀ i < 2*h, P.eval (e i) = e (i+y)) :
    2*h - 2 ≤ P.natDegree := by
  classical
  by_contra! hP
  let R := Polynomial.X * P + (Polynomial.X ^ 2 : Polynomial K)
  have hR : R.natDegree < Fintype.card K - 1 := by
    have hmul : (Polynomial.X * P).natDegree ≤ 1 + P.natDegree := by
      simpa using (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := P))
    have hpow : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by simp
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [card]; omega
    · rw [hpow, card]; omega
  have heval (x : K) : R.eval x = x * (P.eval x + x) := by
    simp [R]
    ring
  have vanish := sum_evals_eq_zero R hR
  simp_rw [heval, shift_moment h y e b P card hinj half odd eval_shift] at vanish
  exact (mul_ne_zero hb hb) vanish

/-- The reduced polynomial of an odd shift has degree `q - 2` and its leading
coefficient is the square of the difference between the two halves. -/
theorem exact_degree_odd_shift {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (h y : ℕ) (e : ℕ → K) (b : K) (P : Polynomial K)
    (card : Fintype.card K = 2*h) (hh : 2 ≤ h) (even : Even h)
    (hinj : Set.InjOn e (Set.Iio (2*h))) (hb : b ≠ 0)
    (half : ∀ i, e (i+h) = e i+b) (odd : Odd y)
    (eval_shift : ∀ i < 2*h, P.eval (e i) = e (i+y))
    (reduced : P.natDegree < 2*h) :
    P.natDegree = 2*h - 2 ∧ P.leadingCoeff = b^2 := by
  classical
  have hq : 1 < Fintype.card K := by rw [card]; omega
  have sum_eval : (∑ x : K, P.eval x) = 0 := by
    rw [← sum_eq_range (2*h) e card hinj P.eval, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    have pair (i : ℕ) (hi : i ∈ Finset.range h) : P.eval (e i) + P.eval (e (h+i)) = b := by
      have ih := Finset.mem_range.mp hi
      rw [eval_shift i (by omega), eval_shift (h+i) (by omega),
        show h+i+y = (i+y)+h by omega, half, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [Finset.sum_congr rfl pair, Finset.sum_const, Finset.card_range]
    obtain ⟨k, hk⟩ := even
    rw [hk, add_nsmul, CharTwo.add_self_eq_zero]
  have coeff_zero : P.coeff (2*h-1) = 0 := by
    have formula := sum_evals_eq_neg_coeff P hq (by simpa [card] using reduced)
    rw [sum_eval, card] at formula
    exact neg_eq_zero.mp formula.symm
  have lower := natDegree_odd_shift h y e b P card hh hinj hb half odd eval_shift
  have deg : P.natDegree = 2*h-2 := by
    by_contra ne
    have too_large : P.natDegree = 2*h-1 := by omega
    have nonzero : P ≠ 0 := by
      intro zero
      rw [zero, Polynomial.natDegree_zero] at too_large
      omega
    apply (Polynomial.leadingCoeff_ne_zero.mpr nonzero)
    simpa only [Polynomial.leadingCoeff, too_large] using coeff_zero
  refine ⟨deg, ?_⟩
  let R := Polynomial.X * P + (Polynomial.X ^ 2 : Polynomial K)
  have hR : R.natDegree < Fintype.card K := by
    have hmul : (Polynomial.X * P).natDegree ≤ 1 + P.natDegree := by
      simpa using (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := P))
    have hpow : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by simp
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [card, deg] at *; omega
    · rw [hpow, card]; omega
  have heval (x : K) : R.eval x = x * (P.eval x + x) := by
    simp [R]
    ring
  have hcoeff : R.coeff (Fintype.card K-1) = P.leadingCoeff := by
    change (Polynomial.X * P + Polynomial.X^2).coeff (Fintype.card K-1) = P.coeff P.natDegree
    rw [Polynomial.coeff_add, card, show 2*h-1 = 2*h-2+1 by omega, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_pow, if_neg (by omega), add_zero, deg]
  have formula := sum_evals_eq_neg_coeff R hq hR
  simp_rw [heval, shift_moment h y e b P card hinj half odd eval_shift, hcoeff, CharTwo.neg_eq] at formula
  simpa [pow_two] using formula.symm

/- The encoding is the definition in the merged mo-366114 statement. -/
noncomputable def encode {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) : K :=
  ∑ i, (if x.testBit i.val then (1 : ZMod 2) else 0) • b i

private theorem repr_encode {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) (i : Fin (n+1)) :
    b.repr (encode b x) i = if x.testBit i.val then 1 else 0 := by
  classical
  rw [encode, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem encode_injOn {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) :
    Set.InjOn (encode b) (Set.Iio (2^(n+1))) := by
  intro x hx y hy equal
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k < n+1
  · let i : Fin (n+1) := ⟨k, small⟩
    have coeq := congrArg (fun z => b.repr z i) equal
    simp only [repr_encode] at coeq
    change (if x.testBit k then 1 else 0 : ZMod 2) = (if y.testBit k then 1 else 0) at coeq
    cases hx' : x.testBit k <;> cases hy' : y.testBit k <;> simp_all
  · have le : 2^(n+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx le)).trans
      (Nat.testBit_lt_two_pow (lt_of_lt_of_le hy le)).symm

private theorem encode_half {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) :
    encode b (x+2^n) = encode b x + b (Fin.last n) := by
  apply b.repr.injective
  ext i
  simp only [map_add, Finsupp.add_apply, repr_encode, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [Fin.val_last, if_true]
    have flip (t : Bool) : (if !t then 1 else 0 : ZMod 2) = (if t then 1 else 0) + 1 := by
      cases t <;> decide
    simpa only [Nat.add_comm x (2^n), Nat.testBit_two_pow_add_eq] using flip (x.testBit n)
  · rw [if_neg (Ne.symm hi), add_zero, Nat.add_comm x (2^n), Nat.testBit_two_pow_add_gt]
    have hn := i.isLt
    have hv : i.val ≠ n := fun eq => hi (Fin.ext eq)
    omega

/-- Specializing an encoded modular addition polynomial at any odd second
argument leaves a polynomial of degree at least `2^(n+1) - 2`. -/
theorem modular_addition_degree {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (hn : 0 < n) (b : Module.Basis (Fin (n+1)) (ZMod 2) K)
    (P : Polynomial K) (y : ℕ) (hy : Odd y)
    (eval_shift : ∀ x < 2^(n+1), P.eval (encode b x) = encode b (x+y)) :
    2^(n+1) - 2 ≤ P.natDegree := by
  classical
  let _ : Fintype K := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have card : Fintype.card K = 2 * 2^n := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [ZMod.card, pow_succ, mul_comm]
  have htwo : 2 ≤ 2^n := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  rw [pow_succ, mul_comm]
  exact natDegree_odd_shift (2^n) y (encode b) (b (Fin.last n)) P card htwo
    (by simpa only [pow_succ, mul_comm] using encode_injOn b) (b.ne_zero (Fin.last n))
    (encode_half b) hy (by simpa only [pow_succ, mul_comm] using eval_shift)

/-- For any odd shift and any binary basis, the reduced representative exists
and attains the bound, with leading coefficient equal to the square of the
last basis vector. -/
theorem exact_modular_addition_degree {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (hn : 0 < n) (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (y : ℕ) (hy : Odd y) :
    ∃ P : Polynomial K, (∀ x < 2^(n+1), P.eval (encode b x) = encode b (x+y)) ∧
      P.natDegree = 2^(n+1) - 2 ∧ P.leadingCoeff = (b (Fin.last n))^2 := by
  classical
  let q := 2^(n+1)
  let P := Lagrange.interpolate (Finset.range q) (encode b) (fun i => encode b (i+y))
  have inj : Set.InjOn (encode b) ↑(Finset.range q) := by
    simpa only [Finset.coe_range] using encode_injOn b
  have eval_shift : ∀ x < q, P.eval (encode b x) = encode b (x+y) :=
    fun _ hx => Lagrange.eval_interpolate_at_node (fun i => encode b (i+y)) inj (Finset.mem_range.mpr hx)
  refine ⟨P, eval_shift, ?_⟩
  have hP : P.natDegree < q := by
    by_cases z : P = 0
    · rw [z, Polynomial.natDegree_zero]; positivity
    rw [Polynomial.natDegree_lt_iff_degree_lt z]
    simpa only [Finset.card_range] using Lagrange.degree_interpolate_lt inj (r := fun i => encode b (i+y))
  let _ : Fintype K := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have card : Fintype.card K = 2 * 2^n := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [ZMod.card, pow_succ, mul_comm]
  have htwo : 2 ≤ 2^n := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hEven : Even (2^n) := Even.pow_of_ne_zero (by decide : Even 2) hn.ne'
  rw [pow_succ, mul_comm]
  exact exact_degree_odd_shift (2^n) y (encode b) (b (Fin.last n)) P card htwo hEven
    (by simpa only [pow_succ, mul_comm] using encode_injOn b) (b.ne_zero (Fin.last n))
    (encode_half b) hy (by simpa only [q, pow_succ, mul_comm] using eval_shift)
    (by simpa only [q, pow_succ, mul_comm] using hP)

end SharpShift

#print axioms SharpShift.natDegree_odd_shift
#print axioms SharpShift.exact_degree_odd_shift
#print axioms SharpShift.modular_addition_degree
#print axioms SharpShift.exact_modular_addition_degree
