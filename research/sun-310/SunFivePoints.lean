import SunForbiddenCovers

set_option linter.unusedVariables false

namespace SunFive

variable {K : Type*} [Field K] [CharZero K]

private theorem case0 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h6 : Bad x 0 3 1 2)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case1 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h6 : Bad x 0 3 1 2)
    (h7 : Bad x 0 3 1 4)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case2 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 3 4 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 4 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 1 3 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case3 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h7 : Bad x 0 3 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 1 3 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h13

private theorem case4 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h7 : Bad x 0 3 1 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case5 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h6 : Bad x 0 3 1 2)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case6 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case1 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case5 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7

private theorem case7 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h6 : Bad x 0 3 1 2)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case8 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h13 : Bad x 1 3 2 4)
    (h14 : Bad x 1 4 2 3)
    : False := by
  apply forbiddenCover0 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 2 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 1 3 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 1 4 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h14

private theorem case9 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case7 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 3 2 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case8 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 4 3 2 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case7 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 4 2 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 2 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13

private theorem case10 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case0 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case6 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case9 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case6 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case0 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case11 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h6 : Bad x 0 3 1 2)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case12 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 3 4 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 4 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 1 3 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case13 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h8 : Bad x 0 3 2 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 2, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 2 3 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 4 2 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0

private theorem case14 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h8 : Bad x 0 3 2 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case1 (x ∘ (![0, 2, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 2 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case12 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 2 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case12 (x ∘ (![2, 4, 0, 3, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 0 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 4 3 2 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case1 (x ∘ (![2, 0, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case13 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case15 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h6 : Bad x 0 3 1 2)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case16 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 1 3 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h13

private theorem case17 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h9 : Bad x 0 4 1 2)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 2, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 2 3 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 2 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case18 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case15 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case16 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 3 2 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![3, 2, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 3 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 3 2 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 3 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 3 1 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 3 4 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 3 2 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case2 (x ∘ (![2, 0, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 4 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case17 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13

private theorem case19 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h6 : Bad x 0 3 1 2)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case20 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case21 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h10 : Bad x 0 4 1 3)
    (h14 : Bad x 1 4 2 3)
    : False := by
  apply forbiddenCover1 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 2 3 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 1 4 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h14

private theorem case22 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  have collision := failed (x ∘ (![0, 3, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case19 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case20 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 3 2 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case21 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 4 3 2 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![2, 0, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 4 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case12 (x ∘ (![0, 4, 1, 2, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 0 1 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case23 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 2, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 2 3 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 2 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case24 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case11 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case14 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case18 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case22 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case23 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case25 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    (h12 : Bad x 1 2 3 4)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 3 4 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 4 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 1 3 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case26 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case27 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h9 : Bad x 0 4 1 2)
    (h11 : Bad x 0 4 2 3)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case28 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h8 : Bad x 0 3 2 4)
    (h12 : Bad x 1 2 3 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case15 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case25 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 3 2 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case26 (x ∘ (![2, 3, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 4 3 2 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case27 (x ∘ (![2, 3, 0, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case20 (x ∘ (![2, 1, 4, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 1 4 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 2 1 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 0 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0

private theorem case29 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h8 : Bad x 0 3 2 4)
    (h11 : Bad x 0 4 2 3)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case4 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
  · change Bad x 0 2 4 3 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case1 (x ∘ (![2, 0, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 2 1 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case27 (x ∘ (![2, 3, 0, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case7 (x ∘ (![3, 0, 2, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 3 0 2 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 3 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 3 2 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 3 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 3 1 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case17 (x ∘ (![3, 2, 0, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 3 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 3 2 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 3 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 3 0 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 3 1 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1

private theorem case30 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h6 : Bad x 0 3 1 2)
    (h7 : Bad x 0 3 1 4)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case31 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case32 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case30 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case12 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case16 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case20 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case31 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case33 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h12 : Bad x 1 2 3 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case11 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case28 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case29 (x ∘ (![2, 4, 1, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 1 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 0 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case32 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case23 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case34 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h6 : Bad x 0 3 1 2)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case35 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 3 4 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 4 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 1 3 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case36 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  apply forbiddenCover3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 1 3 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h13

private theorem case37 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  apply forbiddenCover2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case38 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case11 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case35 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case36 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case23 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case37 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case39 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case10 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 0 2 4 3 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case24 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 2 1 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case33 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case34 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case38 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7

private theorem case40 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h9 : Bad x 0 4 1 2)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case0 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 2 4 3 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case23 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 2 1 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case23 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case0 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case37 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case41 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case42 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h6 : Bad x 0 3 1 2)
    (h11 : Bad x 0 4 2 3)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case43 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  have collision := failed (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 2 4 at choice
    have h1 : Bad x 0 1 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case37 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 1 4 3 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case37 (x ∘ (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 1 2 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case41 (x ∘ (![1, 2, 4, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 2 4 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 3 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case42 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case41 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case44 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h7 : Bad x 0 3 1 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 2 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 3 1 4
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case45 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 2 4 at choice
    have h1 : Bad x 0 1 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case38 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 1 4 3 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case40 (x ∘ (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 1 2 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case43 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case34 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case44 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case46 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h3 : Bad x 0 2 1 3)
    (h6 : Bad x 0 3 1 2)
    : False := by
  apply forbiddenCover5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 1 2 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 1 3
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 1 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h6

private theorem case47 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h3 : Bad x 0 2 1 3)
    : False := by
  have collision := failed (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 2 4 at choice
    have h1 : Bad x 0 1 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case39 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 1 4 3 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case39 (x ∘ (![1, 0, 3, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 1 2 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case45 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case46 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case45 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8

private theorem case48 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h8 : Bad x 0 3 2 4)
    (h14 : Bad x 1 4 2 3)
    : False := by
  apply forbiddenCover4 (x ∘ (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
  · change Bad x 0 3 4 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 3 4 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 1 3 2
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 1
    simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case49 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    (h14 : Bad x 1 4 2 3)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case16 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 3 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case48 (x ∘ (![2, 4, 0, 3, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 0 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 3 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 4 1 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case16 (x ∘ (![4, 2, 1, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 4 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 4 2 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 4 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 4 1 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 4 3 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case25 (x ∘ (![1, 4, 3, 0, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 1 3 4 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 1 0 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 4 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case25 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 0 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5

private theorem case50 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h5 : Bad x 0 2 3 4)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 2, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 3 1 at choice
    have h3 : Bad x 0 2 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case32 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case22 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 2 3 1 4 at choice
    have h14 : Bad x 1 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case49 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 4 2 3 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case28 (x ∘ (![2, 3, 0, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 3 0 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case41 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case51 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h7 : Bad x 0 3 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 3 at choice
    have h3 : Bad x 0 2 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case38 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 2 3 4 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case50 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 2 1 3 4 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case50 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case38 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
  · change Bad x 0 4 1 3 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case44 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 4 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case52 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h8 : Bad x 0 3 2 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case5 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 4 2 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 2 4 3 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case13 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 2 1 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case20 (x ∘ (![2, 1, 4, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 1 4 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 2 1 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 0 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case7 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case26 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9

private theorem case53 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h14 : Bad x 1 4 2 3)
    : False := by
  have collision := failed (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case15 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 3 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 3 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case48 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 0 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 3 1 2 4 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case3 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 3 1 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 3 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 3 2 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 3 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 3 0 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 0 4 3 1 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case12 (x ∘ (![1, 4, 3, 0, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 1 3 4 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 0 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case26 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
    · change Bad x 1 4 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3

private theorem case54 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h14 : Bad x 1 4 2 3)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 4 at choice
    have h4 : Bad x 0 2 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case9 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 2 4 3 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case22 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 2 4 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
  · change Bad x 2 1 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case52 (x ∘ (![2, 3, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 4 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 2 0 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 3 2 1 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case42 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 0 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 3 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14
  · change Bad x 0 3 1 4 at choice
    have h7 : Bad x 0 3 1 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case53 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 3 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h7
    · change Bad x 1 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h14

private theorem case55 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h4 : Bad x 0 2 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  have collision := failed (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 2 4 at choice
    have h1 : Bad x 0 1 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case54 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 1 4 3 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case50 (x ∘ (![1, 0, 3, 4, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 3 4 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 1 4 0 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 1 2 4 3 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case43 (x ∘ (![1, 2, 3, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 1 4 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 3 1 2 at choice
    have h6 : Bad x 0 3 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case43 (x ∘ (![1, 2, 0, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 2 0 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h6
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 1 4 2 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 0 3 2 4 at choice
    have h8 : Bad x 0 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case50 (x ∘ (![2, 4, 3, 0, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 4 3 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h8
    · change Bad x 2 4 3 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 2 0 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4

private theorem case56 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    (h4 : Bad x 0 2 1 4)
    : False := by
  have collision := failed (x ∘ (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 3 4 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case51 (x ∘ (![0, 1, 3, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 0 1 4 2 at choice
    have h1 : Bad x 0 1 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case39 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h1
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
  · change Bad x 1 3 4 2 at choice
    have h13 : Bad x 1 3 2 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case55 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 1 3 2 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h13
  · change Bad x 0 2 1 3 at choice
    have h3 : Bad x 0 2 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case39 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
    · change Bad x 0 2 1 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 2 3 4 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case51 (x ∘ (![0, 2, 4, 1, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 2 4 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h4
    · change Bad x 0 2 4 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0

private theorem case57 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    (h0 : Bad x 0 1 2 3)
    : False := by
  have collision := failed (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 2 1 3 at choice
    have h3 : Bad x 0 2 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case47 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 0 2 1 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h3
  · change Bad x 0 2 3 4 at choice
    have h5 : Bad x 0 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case56 (x ∘ (![2, 0, 3, 4, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 0 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h5
    · change Bad x 2 3 0 1
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 2 1 3 4 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case56 (x ∘ (![2, 1, 3, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 2 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
    · change Bad x 2 3 1 0
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 4 2 1 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case56 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 2 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 4 1 3 at choice
    have h10 : Bad x 0 4 1 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case56 (x ∘ (![1, 0, 3, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 0 3 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
    · change Bad x 1 3 0 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h10

private theorem case58 (x : Fin 5 → K) (ok : Admissible x) (no : NoCycle x)
    : False := by
  have collision := failed (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
  rcases collision with choice | choice | choice | choice | choice
  · change Bad x 0 1 2 3 at choice
    have h0 : Bad x 0 1 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case57 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h0
  · change Bad x 0 1 3 4 at choice
    have h2 : Bad x 0 1 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case57 (x ∘ (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 1 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h2
  · change Bad x 1 2 3 4 at choice
    have h12 : Bad x 1 2 3 4 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case57 (x ∘ (![1, 2, 3, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 1 2 3 4
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h12
  · change Bad x 0 4 1 2 at choice
    have h9 : Bad x 0 4 1 2 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case57 (x ∘ (![0, 4, 1, 2, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 4 1 2
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h9
  · change Bad x 0 4 2 3 at choice
    have h11 : Bad x 0 4 2 3 := by simpa only [Bad, add_comm, mul_comm, eq_comm] using choice
    apply case57 (x ∘ (![0, 4, 2, 3, 1] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide)) (reindexNo no _ (by constructor <;> decide))
    · change Bad x 0 4 2 3
      simpa only [Bad, add_comm, mul_comm, eq_comm] using h11

/-- Sun’s simultaneous sum/product conjecture for five points over any characteristic-zero field. -/
theorem five_points (x : Fin 5 → K) (ok : Admissible x) :
    ∃ p : Fin 5 → Fin 5, Function.Bijective p ∧ Rainbow (x ∘ p) := by
  by_contra h
  apply case58 x ok
  intro p hp hc
  exact h ⟨p, hp, hc⟩

end SunFive
