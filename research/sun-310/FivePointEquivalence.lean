import SunFivePoints

namespace SunFive

variable {K : Type*} [Field K]

private abbrev samePair (a b i j : Fin 5) :=
  (a = i ∧ b = j) ∨ (a = j ∧ b = i)
private abbrev sameMatching (a b c d i j k l : Fin 5) :=
  (samePair a b i j ∧ samePair c d k l) ∨ (samePair a b k l ∧ samePair c d i j)

private theorem oppositeSum (x : Fin 5 → K) {a b i j : Fin 5}
    (p : samePair a b i j) (h : x i + x j = 0) : x a + x b = 0 := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · simpa only [add_comm] using h

private theorem transportSums (x : Fin 5 → K) {a b c d i j k l : Fin 5}
    (matching : sameMatching a b c d i j k l) (h1 : x i + x j = 0)
    (h2 : x k + x l = 0) : x a + x b = 0 ∧ x c + x d = 0 := by
  rcases matching with ⟨pa, pb⟩ | ⟨pa, pb⟩
  · exact ⟨oppositeSum x pa h1, oppositeSum x pb h2⟩
  · exact ⟨oppositeSum x pa h2, oppositeSum x pb h1⟩

private theorem matchingProduct {a b c d : K}
    (hac : a + c = 0) (hbd : b + d = 0) : a*b = c*d := by
  linear_combination b * hac - c * hbd

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
private theorem endEdges : ∀ i j k l : Fin 5, [i,j,k,l].Nodup →
    ∃ p q : Fin 5, p ≠ q ∧
      (sameMatching p (p+1) q (q+1) i j k l ∨
       sameMatching p q (p+1) (q+1) i j k l ∨
       sameMatching p (q+1) (p+1) q i j k l) := by
  unfold sameMatching samePair
  decide

private theorem fails_of_opposites (x : Fin 5 → K)
    (i j k l : Fin 5) (four : [i,j,k,l].Nodup)
    (h1 : x i + x j = 0) (h2 : x k + x l = 0) : ¬ Rainbow x := by
  intro hr
  obtain ⟨p,q,hn,h | h | h⟩ := endEdges i j k l four
  · obtain ⟨ha,hb⟩ := transportSums x h h1 h2
    exact hn (hr.1 (ha.trans hb.symm))
  · obtain ⟨ha,hb⟩ := transportSums x h h1 h2
    exact hn (hr.2 (matchingProduct ha hb))
  · obtain ⟨ha,hb⟩ := transportSums x h h1 h2
    exact hn (hr.2 ((matchingProduct ha hb).trans (mul_comm _ _)))

/-- A five-point set fails precisely when it contains two disjoint opposite pairs. -/
theorem five_points_iff [CharZero K] (x : Fin 5 → K)
    (nonzero : ∀ i, x i ≠ 0) (inj : Function.Injective x) :
    (∃ p : Fin 5 → Fin 5, Function.Bijective p ∧ Rainbow (x ∘ p)) ↔
    ¬ ∃ i j k l : Fin 5, [i,j,k,l].Nodup ∧ x i + x j = 0 ∧ x k + x l = 0 := by
  constructor
  · rintro ⟨p, hp, rainbow⟩ ⟨i,j,k,l,hd,h1,h2⟩
    let e := Equiv.ofBijective p hp
    have distinct : [e.symm i,e.symm j,e.symm k,e.symm l].Nodup :=
      List.Nodup.map e.symm.injective hd
    apply fails_of_opposites (x ∘ p) _ _ _ _ distinct _ _ rainbow
    · change x (e (e.symm i)) + x (e (e.symm j)) = 0
      simpa only [Equiv.apply_symm_apply] using h1
    · change x (e (e.symm k)) + x (e (e.symm l)) = 0
      simpa only [Equiv.apply_symm_apply] using h2
  · intro h
    exact five_points x ⟨nonzero, inj, fun i j k l hd h1 h2 => h ⟨i,j,k,l,hd,h1,h2⟩⟩

end SunFive

#print axioms SunFive.five_points_iff
