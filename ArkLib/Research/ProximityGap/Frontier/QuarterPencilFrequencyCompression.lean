/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Frequency compression for three fibers of an arbitrary polynomial pencil
(`quarter-pencil-frequency-compression.md`)

Standalone Mathlib-only formalization of the coset summation bound, the `9 N / 16` three-head
score bound, the exact dyadic torus-packing cutoffs for support sizes `5..8`, and the
eleven-degree necessity at the first named quarter-rate successor (`447,392,428` errors) from
`docs/research/proximity-gap/quarter-pencil-frequency-compression.md`
(`scripts/probes/probe_quarter_pencil_frequency_compression.py`):

1. **`coset_sum_bound`:** over `ℚ`, for `0 < N`, `3 * W < N`, `K <= 2 * m`, and
   `r <= K + 3 * W * (1 - K / N)`, proves `r <= 2 * m + 3 * W * (1 - 2 * m / N)`.
2. **`score_under_nine_sixteenths`:** over `ℚ`, for `0 < N`, `4 * m < N`, `r <= 3 * m`,
   and `(3 * N / 16 < m → W < N / 10 ∧ r <= 2 * m + 3 * W * (1 - 2 * m / N))`, proves the
   intermediate chain
   `2 * r - 3 * m <= m + 6 * W * (1 - 2 * m / N) < 3 * N / 5 - m / 5 < 9 * N / 16`
   for `m > 3 * N / 16`, and `2 * r - 3 * m <= 9 * N / 16` in all cases.
3. **`torus_packing_cutoffs`:** verifies that the smallest sufficient dyadic grid sizes `2^e` with
   `2^e * s > 20^(s - 1)` for `s = 5, 6, 7, 8` are exactly `2^15, 2^20, 2^24, 2^28` (checking both
   `2^(e-1) * s <= 20^(s-1)` and `20^(s-1) < 2^e * s`).
4. **`eleven_degree_necessity`:** verifies at `n = 2^30`, `D = n / 4 - 2`, `¬ (4 ∣ D)`,
   `2^29 * s > (1201 / 100)^(s - 1)` for all `2 <= s <= 10`, and
   `200 / 1201 < D / (3 * (n - 2 * D))`, and proves that
   `3 * m <= 2 * m + 3 * W * (1 - 2 * m / N)` with `0 < N`, `2 * m < N` forces
   `m / (3 * (1 - 2 * m / N)) <= W` (contradicting `W / N < 200 / 1201` when `m / N = D / n`).

This file does NOT formalize the Bézout coprimality reduction, the constant-coset minor bound
`K <= 2 m`, the torus volume packing lemma itself, the half-rate successor application, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterPencilFrequencyCompression

/-! ### 1. Coset summation bound `r <= 2 m + 3 W (1 - 2 m / N)` -/

theorem coset_sum_bound (N W m K r : ℚ)
    (hN : 0 < N) (hW : 3 * W < N) (hKm : K ≤ 2 * m)
    (hr : r ≤ K + 3 * W * (1 - K / N)) :
    r ≤ 2 * m + 3 * W * (1 - 2 * m / N) := by
  have hdiff : (2 * m + 3 * W * (1 - 2 * m / N)) - (K + 3 * W * (1 - K / N)) =
      (2 * m - K) * (N - 3 * W) / N := by
    field_simp [ne_of_gt hN]
    ring
  have hnn : 0 ≤ (2 * m - K) * (N - 3 * W) / N :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hN.le
  linarith

/-! ### 2. Three-head score bound `2 r - 3 m <= 9 N / 16` -/

theorem score_under_nine_sixteenths (N W m r : ℚ)
    (hN : 0 < N) (hmN : 4 * m < N) (hrm : r ≤ 3 * m)
    (hbig : 3 * N / 16 < m → W < N / 10 ∧ r ≤ 2 * m + 3 * W * (1 - 2 * m / N)) :
    2 * r - 3 * m ≤ 9 * N / 16 ∧
    (3 * N / 16 < m →
      2 * r - 3 * m ≤ m + 6 * W * (1 - 2 * m / N) ∧
      m + 6 * W * (1 - 2 * m / N) < 3 * N / 5 - m / 5 ∧
      3 * N / 5 - m / 5 < 9 * N / 16) := by
  have hmid : 3 * N / 16 < m →
      2 * r - 3 * m ≤ m + 6 * W * (1 - 2 * m / N) ∧
      m + 6 * W * (1 - 2 * m / N) < 3 * N / 5 - m / 5 ∧
      3 * N / 5 - m / 5 < 9 * N / 16 := by
    intro hm
    obtain ⟨hW, hr⟩ := hbig hm
    have hpos : 0 < 1 - 2 * m / N := by
      have : 2 * m / N < 1 := (div_lt_one hN).mpr (by linarith)
      linarith
    have h2 : 6 * W * (1 - 2 * m / N) < 6 * (N / 10) * (1 - 2 * m / N) := by
      nlinarith
    have h3 : m + 6 * (N / 10) * (1 - 2 * m / N) = 3 * N / 5 - m / 5 := by
      field_simp [ne_of_gt hN]
      ring
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨?_, hmid⟩
  by_cases hm : 3 * N / 16 < m
  · obtain ⟨h1, h2, h3⟩ := hmid hm
    linarith
  · linarith

/-! ### 3. Minimal dyadic grid sizes for support sizes `5, 6, 7, 8` -/

theorem torus_packing_cutoffs :
    (2 ^ 14 * 5 ≤ 20 ^ 4 ∧ 20 ^ 4 < 2 ^ 15 * 5) ∧
    (2 ^ 19 * 6 ≤ 20 ^ 5 ∧ 20 ^ 5 < 2 ^ 20 * 6) ∧
    (2 ^ 23 * 7 ≤ 20 ^ 6 ∧ 20 ^ 6 < 2 ^ 24 * 7) ∧
    (2 ^ 27 * 8 ≤ 20 ^ 7 ∧ 20 ^ 7 < 2 ^ 28 * 8) := by
  norm_num

/-! ### 4. Eleven-degree necessity at the first named quarter-rate successor -/

theorem eleven_degree_necessity (N W m : ℚ)
    (hN : 0 < N) (h2m : 2 * m < N)
    (hfull : 3 * m ≤ 2 * m + 3 * W * (1 - 2 * m / N)) :
    let n : ℕ := 2 ^ 30
    let D : ℕ := n / 4 - 2
    m / (3 * (1 - 2 * m / N)) ≤ W ∧
    ¬ (4 ∣ D) ∧
    (200 : ℚ) / 1201 < (D : ℚ) / (3 * ((n : ℚ) - 2 * (D : ℚ))) ∧
    (∀ s : ℕ, 2 ≤ s → s ≤ 10 → ((1201 : ℚ) / 100) ^ (s - 1) < (2 ^ 29 * s : ℕ)) := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · have hpos : 0 < 3 * (1 - 2 * m / N) := by
      have : 2 * m / N < 1 := (div_lt_one hN).mpr h2m
      linarith
    exact (div_le_iff₀ hpos).mpr (by linarith)
  · intro s hs1 hs2
    interval_cases s <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterPencilFrequencyCompression
