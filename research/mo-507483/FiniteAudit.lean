import FiniteExtensions

open OMA.S_mo_507483

example {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : |f 5 x| ≤ 1 :=
  OMA.Mo507483Finite.bound_5 hx hx1

example {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : |f 6 x| ≤ 1 :=
  OMA.Mo507483Finite.bound_6 hx hx1

#print axioms OMA.Mo507483Finite.bound_5
#print axioms OMA.Mo507483Finite.bound_6
