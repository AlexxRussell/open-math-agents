import OMAStatements.S_mo_354324

private theorem reducePow {M : Type*} [Monoid M] {a : M} {n : ℕ}
    (h : a ^ n = 1) (k : ℕ) : a ^ (k % n) = a ^ k := by
  nth_rw 2 [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_354324.main := by
  refine ⟨by norm_num, ?_⟩
  intro x y _ hy h
  have reduced (m : ℕ) : (343 : ZMod m) * (7^x - 1) = 243 * (3^y - 1) := by
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      using congrArg (fun z : ℤ => (z : ZMod m)) h
  have ho : orderOf (7 : ZMod 243) = 81 := by
    refine (orderOf_eq_iff (by decide)).2 ⟨by decide +kernel, ?_⟩
    have hmin : ∀ k : Fin 81, 0 < k.val → (7 : ZMod 243)^k.val ≠ 1 := by decide +kernel
    exact fun k hk hk' => hmin ⟨k, hk⟩ hk'
  have hu : IsUnit (343 : ZMod 243) := (ZMod.isUnit_iff_coprime 343 243).2 (by decide)
  have hx : 81 ∣ x := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero, ← hu.mul_right_inj, mul_zero]
    simpa only [show (243 : ZMod 243) = 0 by decide, zero_mul] using reduced 243
  obtain ⟨k, rfl⟩ := hx
  -- Modulo 17497, the two bases 7^81 and 3 have periods 18 and 729.
  -- The certificate checks that only residue 0 for k can produce a power of 3.
  have hc : ((1 : ZMod 17497) + 10298 * (((7 : ZMod 17497)^81)^k - 1))^729 = 1 := by
    have eq := reduced 17497
    rw [pow_mul] at eq
    have hr : 1 + (10298 : ZMod 17497) * ((7^81)^k - 1) = 3^y := by
      rw [show (10298 : ZMod 17497) = 17425 * 343 by decide, mul_assoc, eq,
        ← mul_assoc, show (17425 : ZMod 17497) * 243 = 1 by decide, one_mul]
      abel
    rw [hr, ← pow_mul, Nat.mul_comm, pow_mul,
      show (3 : ZMod 17497)^729 = 1 by decide +kernel, one_pow]
  rw [← reducePow (by decide +kernel : ((7 : ZMod 17497)^81)^18 = 1) k] at hc
  have certificate : ∀ r : Fin 18,
      ((1 : ZMod 17497) + 10298 * (((7 : ZMod 17497)^81)^r.val - 1))^729 = 1 →
      r.val = 0 := by decide +kernel
  have hk : k % 18 = 0 := certificate ⟨k % 18, Nat.mod_lt _ (by decide)⟩ hc
  obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
  have eq := reduced 729
  rw [← Nat.mul_assoc, pow_mul, show (7 : ZMod 729)^1458 = 1 by decide +kernel,
    one_pow, sub_self, mul_zero, mul_sub, mul_one] at eq
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  rw [pow_succ', ← mul_assoc, show (243 : ZMod 729)*3 = 0 by decide, zero_mul] at eq
  exact (by decide : (0 : ZMod 729) ≠ 0 - 243) eq
