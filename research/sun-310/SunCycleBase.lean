import FivePointCases

namespace SunFive

variable {K : Type*} [Field K]

/-- A collision between the two edges ij and kl. -/
def Bad (x : Fin 5 → K) (i j k l : Fin 5) : Prop :=
  x i + x j = x k + x l ∨ x i * x j = x k * x l

/-- The sums and the products read around the given order are separately distinct. -/
def Rainbow (x : Fin 5 → K) : Prop :=
  Function.Injective (fun i : Fin 5 => x i + x (i + 1)) ∧
  Function.Injective (fun i : Fin 5 => x i * x (i + 1))

def NoCycle (x : Fin 5 → K) : Prop :=
  ∀ p : Fin 5 → Fin 5, Function.Bijective p → ¬ Rainbow (x ∘ p)

theorem reindexOk {x : Fin 5 → K} (ok : Admissible x) (p : Fin 5 → Fin 5)
    (hp : Function.Injective p) : Admissible (x ∘ p) where
  nonzero i := ok.nonzero (p i)
  injective := ok.injective.comp hp
  noPairs i j k l h := ok.noPairs (p i) (p j) (p k) (p l) (List.Nodup.map hp h)

theorem reindexNo {x : Fin 5 → K} (h : NoCycle x) (p : Fin 5 → Fin 5)
    (hp : Function.Bijective p) : NoCycle (x ∘ p) :=
  fun q hq => h (p ∘ q) (hp.comp hq)

end SunFive
