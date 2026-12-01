import SunCycleLemmas

namespace SunFive

variable {K : Type*} [Field K] [CharZero K]

theorem forbiddenCover0 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h4 : Bad x 0 2 1 4)
    (h13 : Bad x 1 3 2 4)
    (h14 : Bad x 1 4 2 3)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction0 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction1 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction1 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction2 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction1 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction3 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction4 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction5 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction1 (x ∘ (![4, 1, 2, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 + x 0 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
            ·
              apply obstruction4 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction3 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction5 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction3 (x ∘ (![3, 2, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 4 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 0 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction6 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction6 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction7 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
    ·
      rcases h3 with h3 | h3
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction1 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction4 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction3 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction5 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction2 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction5 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 0 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction8 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction4 (x ∘ (![3, 2, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 + x 0 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction9 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 3 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction6 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 + x 0 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction10 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![3, 2, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 0 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction10 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction7 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 0 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction11 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction1 (x ∘ (![4, 1, 2, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 3 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
            ·
              apply obstruction3 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction4 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction5 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction4 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction6 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction9 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction10 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction2 (x ∘ (![4, 1, 2, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
            ·
              apply obstruction5 (x ∘ (![4, 2, 1, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 0 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 3 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![4, 1, 2, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
            ·
              apply obstruction8 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![4, 2, 1, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 2 * x 3 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 0 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
            ·
              apply obstruction7 (x ∘ (![4, 2, 1, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 0 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 3 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction10 (x ∘ (![4, 1, 2, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
            ·
              apply obstruction11 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
    ·
      rcases h3 with h3 | h3
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction3 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction6 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction6 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
            ·
              apply obstruction7 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction7 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction10 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction11 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
      ·
        rcases h4 with h4 | h4
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction5 (x ∘ (![4, 1, 2, 3, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 4 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
            ·
              apply obstruction10 (x ∘ (![4, 1, 2, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction7 (x ∘ (![4, 1, 2, 0, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 4 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 4 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 4 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 4 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 0 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 3 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
            ·
              apply obstruction11 (x ∘ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h13 with h13 | h13
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction8 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction11 (x ∘ (![3, 1, 2, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction11 (x ∘ (![3, 2, 1, 4, 0] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 2 * x 0 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
            ·
              apply obstruction12 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h4
              · change x 1 * x 3 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h13
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14

theorem forbiddenCover1 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h5 : Bad x 0 2 3 4)
    (h10 : Bad x 0 4 1 3)
    (h14 : Bad x 1 4 2 3)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction13 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction14 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction14 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 + x 3 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 + x 4 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction15 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction14 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 0 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction15 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 0 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction16 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction17 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction18 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction19 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction20 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction21 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction20 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 + x 4 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction22 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction23 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction24 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
    ·
      rcases h3 with h3 | h3
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction14 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction16 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 0 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 4 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction15 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 + x 3 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction17 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 + x 3 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction15 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction17 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 0 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction17 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 1 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction25 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 2 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction19 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction26 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction22 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction27 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction21 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction27 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 * x 2 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction24 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 + x 2 - (x 1 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction28 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 + x 1 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction18 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 4 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction20 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 4 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction19 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 + x 4 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction22 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 + x 4 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction19 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction21 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction26 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 3 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction27 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 3 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction29 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction30 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 + x 4 - (x 1 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction30 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 * x 0 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 + x 4 - (x 0 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction31 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 + x 2 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction30 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 * x 3 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction31 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 * x 3 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 + x 0 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction32 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 + x 4 - (x 2 + x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
            ·
              apply obstruction33 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 + x 1 - (x 2 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
    ·
      rcases h3 with h3 | h3
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction20 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 + x 4 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction23 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 4 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction21 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction24 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction22 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 + x 4 - (x 3 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
            ·
              apply obstruction24 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction27 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 + x 0 - (x 3 + x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 * x 0 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction28 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 + x 3 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 * x 3 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
      ·
        rcases h5 with h5 | h5
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction30 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 + x 4 - (x 2 + x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction32 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 * x 3 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 + x 4 - (x 0 + x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction31 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 * x 0 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 + x 3 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
            ·
              apply obstruction33 (x ∘ (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 2 * x 0 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 2 + x 0 - (x 3 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 3 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 2 * x 3 - (x 1 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 2 * x 4 - (x 0 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 4 - (x 3 * x 1) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          rcases h10 with h10 | h10
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction31 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 + x 1 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction33 (x ∘ (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 1 * x 3 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 1 + x 3 - (x 0 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 0 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 1 * x 0 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 1 * x 4 - (x 3 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 4 - (x 0 * x 2) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
          ·
            rcases h14 with h14 | h14
            ·
              apply obstruction33 (x ∘ (![3, 2, 1, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 3 * x 2 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 3 + x 2 - (x 1 + x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14
              · change x 3 * x 1 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 3 * x 1 - (x 0 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 3 * x 4 - (x 2 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 2 * x 4 - (x 1 * x 0) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
            ·
              apply obstruction34 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
              · change x 0 * x 1 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h0
              · change x 0 * x 1 - (x 2 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h1
              · change x 0 * x 2 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h3
              · change x 0 * x 2 - (x 3 * x 4) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h5
              · change x 0 * x 4 - (x 1 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h10
              · change x 1 * x 4 - (x 2 * x 3) = 0
                apply sub_eq_zero.mpr
                simpa only [add_comm, mul_comm, eq_comm] using h14

theorem forbiddenCover2 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h9 : Bad x 0 4 1 2)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction35 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction36 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction37 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction38 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction36 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 + x 0 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction39 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction38 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 + x 0 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction40 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction41 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction42 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction43 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction44 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction45 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction46 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction47 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction48 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction41 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 0 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction45 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 * x 2 - (x 0 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 0 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction43 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 0 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction47 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 * x 2 - (x 0 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 0 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction42 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction46 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 * x 2 - (x 0 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction44 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction48 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 * x 2 - (x 0 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction49 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction50 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction51 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 + x 4 - (x 1 + x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
          ·
            apply obstruction52 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
      ·
        rcases h7 with h7 | h7
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction50 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 + x 4 - (x 0 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction53 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
        ·
          rcases h9 with h9 | h9
          ·
            apply obstruction52 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 1 * x 0 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 1 + x 2 - (x 0 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9
            · change x 1 * x 4 - (x 0 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 0 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
          ·
            apply obstruction54 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 0 * x 4 - (x 1 * x 2) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h9

theorem forbiddenCover3 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h3 : Bad x 0 2 1 3)
    (h7 : Bad x 0 3 1 4)
    (h13 : Bad x 1 3 2 4)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction55 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction56 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction57 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction58 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction59 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction60 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction61 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction62 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction56 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 + x 2 - (x 1 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction63 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction58 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 + x 2 - (x 1 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction64 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 + x 2 - (x 1 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction65 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction66 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction67 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction68 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 + x 1 - (x 2 + x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
  ·
    rcases h1 with h1 | h1
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction59 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction65 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction61 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction67 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 0 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction69 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction70 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction71 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 + x 3 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
          ·
            apply obstruction72 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
    ·
      rcases h3 with h3 | h3
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction60 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction66 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction62 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction68 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 + x 1 - (x 2 + x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
      ·
        rcases h7 with h7 | h7
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction70 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 * x 1 - (x 2 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 + x 0 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction73 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 + x 3 - (x 1 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
        ·
          rcases h13 with h13 | h13
          ·
            apply obstruction72 (x ∘ (![3, 1, 2, 0, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 3 * x 1 - (x 2 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 3 + x 1 - (x 2 + x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13
            · change x 3 * x 2 - (x 1 * x 0) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 3 * x 0 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 0 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
          ·
            apply obstruction74 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
            · change x 0 * x 1 - (x 2 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h0
            · change x 0 * x 1 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h1
            · change x 0 * x 2 - (x 1 * x 3) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h3
            · change x 0 * x 3 - (x 1 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h7
            · change x 1 * x 3 - (x 2 * x 4) = 0
              apply sub_eq_zero.mpr
              simpa only [add_comm, mul_comm, eq_comm] using h13

theorem forbiddenCover4 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h1 : Bad x 0 1 2 4)
    (h7 : Bad x 0 3 1 4)
    (h10 : Bad x 0 4 1 3)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h1 with h1 | h1
    ·
      rcases h7 with h7 | h7
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction75 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          apply obstruction76 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction76 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
        ·
          apply obstruction77 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
    ·
      rcases h7 with h7 | h7
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction78 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          apply obstruction79 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction79 (x ∘ (![1, 0, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 1 + x 0 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 1 * x 0 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 1 + x 3 - (x 0 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 1 * x 4 - (x 0 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
        ·
          apply obstruction80 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
  ·
    rcases h1 with h1 | h1
    ·
      rcases h7 with h7 | h7
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction78 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
        ·
          apply obstruction79 (x ∘ (![1, 0, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 1 + x 0 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 1 * x 0 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 1 + x 4 - (x 0 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 1 * x 3 - (x 0 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction79 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
        ·
          apply obstruction80 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 + x 1 - (x 2 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
    ·
      rcases h7 with h7 | h7
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction81 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
        ·
          apply obstruction82 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 + x 3 - (x 1 + x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
      ·
        rcases h10 with h10 | h10
        ·
          apply obstruction82 (x ∘ (![0, 1, 2, 4, 3] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 + x 4 - (x 1 + x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
        ·
          apply obstruction83 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
          · change x 0 * x 1 - (x 2 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h0
          · change x 0 * x 1 - (x 2 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h1
          · change x 0 * x 3 - (x 1 * x 4) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h7
          · change x 0 * x 4 - (x 1 * x 3) = 0
            apply sub_eq_zero.mpr
            simpa only [add_comm, mul_comm, eq_comm] using h10

theorem forbiddenCover5 (x : Fin 5 → K) (ok : Admissible x)
    (h0 : Bad x 0 1 2 3)
    (h3 : Bad x 0 2 1 3)
    (h6 : Bad x 0 3 1 2)
    : False := by
  rcases h0 with h0 | h0
  ·
    rcases h3 with h3 | h3
    ·
      rcases h6 with h6 | h6
      ·
        apply obstruction84 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 1 - (x 2 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 + x 2 - (x 1 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 + x 3 - (x 1 + x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
      ·
        apply obstruction85 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 1 - (x 2 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 + x 2 - (x 1 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 * x 3 - (x 1 * x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
    ·
      rcases h6 with h6 | h6
      ·
        apply obstruction85 (x ∘ (![0, 1, 3, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 1 - (x 3 + x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 + x 3 - (x 1 + x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
        · change x 0 * x 2 - (x 1 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
      ·
        apply obstruction86 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 1 - (x 2 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 * x 2 - (x 1 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 * x 3 - (x 1 * x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
  ·
    rcases h3 with h3 | h3
    ·
      rcases h6 with h6 | h6
      ·
        apply obstruction85 (x ∘ (![0, 2, 3, 1, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 2 - (x 3 + x 1) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 + x 3 - (x 2 + x 1) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
        · change x 0 * x 1 - (x 2 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
      ·
        apply obstruction86 (x ∘ (![0, 2, 1, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 2 - (x 1 + x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 * x 1 - (x 2 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 * x 3 - (x 2 * x 1) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
    ·
      rcases h6 with h6 | h6
      ·
        apply obstruction86 (x ∘ (![0, 3, 1, 2, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 + x 3 - (x 1 + x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6
        · change x 0 * x 1 - (x 3 * x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 * x 2 - (x 3 * x 1) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
      ·
        apply obstruction87 (x ∘ (![0, 1, 2, 3, 4] : Fin 5 → Fin 5)) (reindexOk ok _ (by decide))
        · change x 0 * x 1 - (x 2 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h0
        · change x 0 * x 2 - (x 1 * x 3) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h3
        · change x 0 * x 3 - (x 1 * x 2) = 0
          apply sub_eq_zero.mpr
          simpa only [add_comm, mul_comm, eq_comm] using h6


end SunFive
