import Mathlib

namespace PalindromicCubes

/-- In a fixed-width palindrome, normalization of symmetric nonnegative columns produces no carries. The carry indexed by i enters column i. -/
theorem zero_carries {D : ℕ} (c digit carry : ℕ → ℕ) (h₀ : carry 0 = 0)
    (h₁ : carry (D+1) = 0) (hc : ∀ i ≤ D, c i = c (D-i))
    (hd : ∀ i ≤ D, digit i = digit (D-i))
    (hrec : ∀ i ≤ D, digit i + 10*carry (i+1) = c i + carry i) :
    ∀ i ≤ D+1, carry i = 0 := by
  have pairs (i : ℕ) (hi : i ≤ D+1) : carry i = 0 ∧ carry (D+1-i) = 0 := by
    induction i with
    | zero => simpa using And.intro h₀ h₁
    | succ i ih =>
      have h : i ≤ D := by omega
      obtain ⟨l,r⟩ := ih (by omega)
      have hl := hrec i h
      have hr := hrec (D-i) (by omega)
      rw [← hc i h, ← hd i h, show D-i+1 = D+1-i by omega, r] at hr
      rw [l] at hl
      rw [show D+1-(i+1) = D-i by omega]
      constructor <;> omega
  exact fun i hi => (pairs i hi).1

/-- Ordered zero-one triple sums at exponent d are indexed by the position of zero and the first nonzero exponent. -/
def triples (s : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (s ×ˢ (s ×ˢ s)).filter fun t => t.1 + t.2.1 + t.2.2 = d

theorem large_support_carries {s : Finset ℕ} {d : ℕ} (hd : 0 < d) (hz : 0 ∈ s)
    (hb : ∀ x ∈ s, x ≤ d) (hs : ∀ x ∈ s, d-x ∈ s) (large : 5 ≤ s.card) :
    10 ≤ (triples s d).card := by
  let interior := (s.erase 0).erase d
  have dmem : d ∈ s := by simpa using hs 0 hz
  have hi (x : ℕ) (hx : x ∈ interior) : x ∈ s ∧ 0 < x ∧ x < d := by
    simp only [interior, Finset.mem_erase] at hx
    have := hb x hx.2.2
    exact ⟨hx.2.2, by omega, by omega⟩
  let f (p : Fin 3 × ℕ) : ℕ × ℕ × ℕ :=
    if p.1 = 0 then (0,p.2,d-p.2) else if p.1 = 1 then (p.2,0,d-p.2) else (p.2,d-p.2,0)
  let w := insert d interior
  have hw (x : ℕ) (hx : x ∈ w) : x ∈ s ∧ 0 < x ∧ x ≤ d := by
    rcases Finset.mem_insert.mp hx with rfl | b
    · exact ⟨dmem,hd,le_rfl⟩
    · obtain ⟨a,b,c⟩ := hi x b; exact ⟨a,b,c.le⟩
  -- For endpoint d, use the three cyclic positions of the only nonzero digit.
  let g (p : Fin 3 × ℕ) : ℕ × ℕ × ℕ :=
    if p.2 = d then (if p.1 = 0 then (d,0,0) else if p.1 = 1 then (0,d,0) else (0,0,d))
    else f p
  have contain : (Finset.univ ×ˢ w).image g ⊆ triples s d := by
    intro t ht
    obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,hpos,hle⟩ := hw x (Finset.mem_product.mp hp).2
    have hxc := hs x hx
    by_cases e : x = d
    · subst x
      fin_cases i <;> simp [g,triples,hz,dmem]
    · have sum : x + (d-x) = d := by omega
      fin_cases i <;> simp [g,f,e,triples,hz,hx,hxc,sum]
  let decode (t : ℕ × ℕ × ℕ) : Fin 3 × ℕ :=
    if t.1 = d then (0,d) else if t.2.1 = d then (1,d) else if t.2.2 = d then (2,d)
    else if t.1 = 0 then (0,t.2.1) else if t.2.1 = 0 then (1,t.1) else (2,t.1)
  have inverse (p : Fin 3 × ℕ) (mem : p ∈ Finset.univ ×ˢ w) : decode (g p) = p := by
    obtain ⟨i,x⟩ := p
    obtain ⟨_,px,bx⟩ := hw x (Finset.mem_product.mp mem).2
    by_cases e : x = d
    · subst x
      fin_cases i <;> simp [g,decode, Nat.ne_of_lt hd]
    · have ng : d-x ≠ d := by omega
      have nz : d-x ≠ 0 := by omega
      fin_cases i <;> simp [g,f,decode,e,ng,nz,Nat.ne_of_lt hd,Nat.ne_of_gt px]
  have inj : Set.InjOn g (↑((Finset.univ : Finset (Fin 3)) ×ˢ w) : Set (Fin 3 × ℕ)) := by
    intro p hp q hq eq
    simpa only [inverse p hp, inverse q hq] using congrArg decode eq
  have ht := Finset.card_le_card contain
  rw [Finset.card_image_of_injOn inj, Finset.card_product] at ht
  have eq : w = s.erase 0 := by
    dsimp [w,interior]
    apply Finset.insert_erase
    exact Finset.mem_erase.mpr ⟨by omega, dmem⟩
  rw [eq,Finset.card_erase_of_mem hz] at ht
  simp at ht
  omega

/-- Each row of the four-by-four coefficient array is a translate of (1,3,3,1). -/
def row (a n shift : ℕ) : ℕ :=
    (if n = shift then 1 else 0) + (if n = a+shift then 3 else 0) +
    (if n = 2*a+shift then 3 else 0) + (if n = 3*a+shift then 1 else 0)

def boxCube (a b n : ℕ) : ℕ :=
  row a n 0 + 3 * row a n b + 3 * row a n (2*b) + row a n (3*b)

private theorem edge_bound {n b : ℕ} (s : ℕ) (hb : 0 < b) :
    (if n = s then 1 else 0) + 3 * (if n = s+b then 1 else 0) +
    3 * (if n = s+2*b then 1 else 0) + (if n = s+3*b then 1 else 0) ≤ 3 := by
  split_ifs <;> omega

set_option maxHeartbeats 1400000 in
theorem box_no_carry_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∀ n, boxCube a b n ≤ 9) ↔ b ≠ 2*a := by
  constructor
  · intro all e
    have bad := all (3*a)
    subst b
    simp (disch := omega) only [boxCube, row, if_pos, if_neg] at bad
    omega
  · intro h n
    -- An interior exponent can differ from another exponent by at most 2a
    -- in the first factor. Since b > a and b ≠ 2a, it cannot coincide with one.
    by_cases interior : ∃ j : Fin 4, n = a+j.val*b ∨ n = 2*a+j.val*b
    · obtain ⟨j, h₁ | h₂⟩ := interior
      all_goals subst n
      all_goals fin_cases j <;>
        simp (disch := omega) only [boxCube, row, if_pos, if_neg, if_true] <;> omega
    · push Not at interior
      have away (j : Fin 4) : n ≠ a+j.val*b ∧ n ≠ 2*a+j.val*b := interior j
      have at0 : n ≠ a ∧ n ≠ 2*a := by simpa using away 0
      have at1 : n ≠ a+b ∧ n ≠ 2*a+b := by simpa using away 1
      have at2 : n ≠ a+2*b ∧ n ≠ 2*a+2*b := by simpa using away 2
      have at3 : n ≠ a+3*b ∧ n ≠ 2*a+3*b := by simpa using away 3
      -- The two outer exponents each contribute at most 3.
      have left := edge_bound (n := n) 0 (show 0 < b by omega)
      have right := edge_bound (n := n) (3*a) (show 0 < b by omega)
      simp only [Nat.zero_add] at left
      simp only [boxCube,row,at0.1,at0.2,at1.1,at1.2,at2.1,at2.2,at3.1,at3.2,
        if_false,Nat.add_zero]
      omega

#print axioms zero_carries
#print axioms large_support_carries
#print axioms box_no_carry_iff

end PalindromicCubes
