import SunFivePoints
#print axioms SunFive.five_points
example (x : Fin 5 → ℂ) (h : SunFive.Admissible x) :
    ∃ p : Fin 5 → Fin 5, Function.Bijective p ∧
      Function.Injective (fun i => x (p i) + x (p (i + 1))) ∧
      Function.Injective (fun i => x (p i) * x (p (i + 1))) :=
  SunFive.five_points x h
