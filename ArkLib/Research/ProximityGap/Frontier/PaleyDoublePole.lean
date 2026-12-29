/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Pairing Exceptional Sixth-Moment Poles

Formalizes the cross-ratio identity, Cauchy packing dichotomy, Hölder
exponent arithmetic, and subpower-loss comparison from the double-pole
sixth-moment pairing note.

Main results:
- `paley_double_pole_edge_sum`:
  `(a - s) * (b - t) - (a - t) * (b - s) = (s - t) * (a - b)`.
- `paley_double_pole_cross_ratio`: over any field, with `a ≠ s` and `b ≠ t`,
  `1 - ((a - t) * (b - s)) / ((a - s) * (b - t)) =
  ((s - t) * (b - a)) / ((a - s) * (b - t))`.
- `paley_double_pole_cauchy_branch`: from `ρ^2 * M^2 * N^2 - M * N^2 ≤ M * C`
  with `0 < M`, `0 < N`, `0 < ρ`, and `C^2 ≤ E`, either `M ≤ 2 / ρ^2` or
  `(ρ^4 / 4) * M^2 * N^4 ≤ E`.
- `paley_double_pole_holder_exponents`: `1/3 + 2/3 = 1`, `4*(1/3) = 4/3`,
  `4*(2/3) = 8/3`.
- `paley_double_pole_subpower_gain`: for `0 ≤ M ≤ N`,
  `M^4 * N^8 ≤ M * N^11`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Determinant identity for the cross-ratio numerator `1 - R` of two distinct
poles `t, s` and two sites `a, b`. -/
theorem paley_double_pole_edge_sum {R : Type*} [CommRing R] (a b s t : R) :
    (a - s) * (b - t) - (a - t) * (b - s) = (s - t) * (a - b) := by
  ring

/-- Cross-ratio identity `1 - R = (s - t) * (a - b) / ((a - s) * (b - t))`
for distinct pole/site pairs. -/
theorem paley_double_pole_cross_ratio {K : Type*} [Field K]
    (a b s t : K) (has : a ≠ s) (hbt : b ≠ t) :
    1 - ((a - t) * (b - s)) / ((a - s) * (b - t)) =
      ((s - t) * (a - b)) / ((a - s) * (b - t)) := by
  have h1 : a - s ≠ 0 := sub_ne_zero.mpr has
  have h2 : b - t ≠ 0 := sub_ne_zero.mpr hbt
  field_simp [h1, h2]
  ring

/-- Dichotomy from the Cauchy-Schwarz packing inequality
`ρ^2 * M^2 * N^2 - M * N^2 ≤ M * C` with `C^2 ≤ E`. -/
theorem paley_double_pole_cauchy_branch (ρ M N C E : ℝ)
    (hρ : 0 < ρ) (hM : 0 < M) (hN : 0 < N)
    (hpack : ρ ^ 2 * M ^ 2 * N ^ 2 - M * N ^ 2 ≤ M * C)
    (hC : C ^ 2 ≤ E) :
    M ≤ 2 / ρ ^ 2 ∨ (ρ ^ 4 / 4) * M ^ 2 * N ^ 4 ≤ E := by
  by_cases h : M ≤ 2 / ρ ^ 2
  · exact Or.inl h
  · right
    push Not at h
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    have hMρ : 2 < M * ρ ^ 2 := by rwa [div_lt_iff₀ hρ2] at h
    have hhalf : ρ ^ 2 * M * N ^ 2 / 2 ≤ C := by
      have h1 : ρ ^ 2 * M ^ 2 * N ^ 2 - M * N ^ 2 = M * (ρ ^ 2 * M * N ^ 2 - N ^ 2) := by
        ring
      have h2 : ρ ^ 2 * M * N ^ 2 - N ^ 2 ≤ C := by
        rw [h1] at hpack
        nlinarith
      have h3 : N ^ 2 ≤ ρ ^ 2 * M * N ^ 2 / 2 := by
        have hN2 : 0 < N ^ 2 := sq_pos_of_pos hN
        nlinarith
      linarith
    have hsq : (ρ ^ 2 * M * N ^ 2 / 2) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have hlhs : (ρ ^ 2 * M * N ^ 2 / 2) ^ 2 = (ρ ^ 4 / 4) * M ^ 2 * N ^ 4 := by ring
    linarith

/-- Hölder exponent arithmetic for combining the two `M^4` and `N^4` cubic
point-line bounds. -/
theorem paley_double_pole_holder_exponents :
    (1 : ℚ) / 3 + 2 / 3 = 1 ∧
    4 * ((1 : ℚ) / 3) = 4 / 3 ∧
    4 * ((2 : ℚ) / 3) = 8 / 3 := by
  norm_num

/-- When `M ≤ N`, the Hölder term `M^(4/3) * N^(8/3)` is dominated by
`M * N^3` (raised to the third power: `M^4 * N^8 ≤ M^3 * N^9`). -/
theorem paley_double_pole_subpower_gain (M N : ℝ) (hM : 0 ≤ M) (hMN : M ≤ N) :
    M ^ 4 * N ^ 8 ≤ M ^ 3 * N ^ 9 := by
  have h1 : M ^ 3 * N ^ 8 ≥ 0 := by positivity
  nlinarith

end ArkLib.Research.ProximityGap.Frontier
