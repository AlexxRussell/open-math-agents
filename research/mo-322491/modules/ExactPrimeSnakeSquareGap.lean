import HoheiselPart7
import ExactHoheiselBridge

/-- The quadratic term in the prime snake-product is summable. -/
theorem exact_prime_snake_square_gap : OMA.R_mo_322491_R1.H1 :=
  GeneralGapTelescoping.square_gap_leaf_of_hoheisel OMAHoheisel.hoheisel

example : _root_.OMA.R_mo_322491_R1.H1 := _root_.exact_prime_snake_square_gap
#print axioms _root_.exact_prime_snake_square_gap
