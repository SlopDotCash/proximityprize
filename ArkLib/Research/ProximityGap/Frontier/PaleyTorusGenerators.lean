/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Paley discrepancy on short arcs for almost every torus generator (`paley-torus-generators.md`)

Standalone Mathlib-only formalization of the bracket factorization, the unique-order divisibility
obstruction for smaller distances `e < d`, and the generator-average exponent window from
`docs/research/proximity-gap/paley-torus-generators.md`:

1. **`torus_bracket_factorization`:** over any commutative ring `R`, for `a b u1 u2 : R` and
   `i j : ℕ` with `j ≤ i`, proves
   `a ^ i * b ^ j * u2 - b ^ i * a ^ j * u1 = (a * b) ^ j * (a ^ (i - j) * u2 - b ^ (i - j) * u1)`,
   and at `i = j`, proves `a ^ i * b ^ i * u2 - b ^ i * a ^ i * u1 = (a * b) ^ i * (u2 - u1)`.
2. **`smaller_distance_gcd_obstruction`:** for `d s e : ℕ` with `1 ≤ d`, `1 ≤ e`, and `e < d`,
   proves `Nat.gcd (d * s) e ≠ d` (so no smaller positive distance `e < d` can hit an element of
   exact order `d * s` with target order `s`).
3. **`torus_exponent_window`:** for `r : ℕ` and `ε κ δ : ℝ` with `2 ≤ r`, `0 < ε`, `0 < κ`,
   putting `b = min ((r - 1 : ℝ) * ε) κ`, if `0 < δ` and `δ < b / (2 * (r : ℝ))`, proves
   `0 < b` and `0 < b - 2 * (r : ℝ) * δ`.
4. **`torus_offset_union_window`:** for `b r δ σ : ℝ` with `0 < r`, proves
   `σ + 2 * r * δ < b ↔ 0 < b - σ - 2 * r * δ`.

This file does NOT formalize the trace expansion of `(P_A P_A^*)^r`, the Weil/Hasse-Weil curve
bound for odd-multiplicity zeros, the `m / φ(m) = m^{o(1)}` estimate, Markov's inequality, or
`scripts/probes/probe_paley_torus_generators.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTorusGenerators

/-! ### 1. Torus determinant bracket factorization -/

theorem torus_bracket_factorization {R : Type*} [CommRing R] (a b u1 u2 : R) (i j : ℕ)
    (hji : j ≤ i) :
    (a ^ i * b ^ j * u2 - b ^ i * a ^ j * u1 =
      (a * b) ^ j * (a ^ (i - j) * u2 - b ^ (i - j) * u1)) ∧
    (a ^ i * b ^ i * u2 - b ^ i * a ^ i * u1 = (a * b) ^ i * (u2 - u1)) := by
  constructor
  · have hi : a ^ i = a ^ (i - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hji]
    have hbi : b ^ i = b ^ (i - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hji]
    rw [hi, hbi, mul_pow]
    ring
  · rw [mul_pow]
    ring

/-! ### 2. Smaller distances cannot satisfy `gcd(d * s, e) = d` -/

theorem smaller_distance_gcd_obstruction (d s e : ℕ) (he1 : 1 ≤ e) (hed : e < d) :
    Nat.gcd (d * s) e ≠ d := by
  intro hg
  have hdvd : d ∣ e := hg ▸ Nat.gcd_dvd_right (d * s) e
  have hle : d ≤ e := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### 3. Exponent windows for the generator Markov bound -/

theorem torus_exponent_window (r : ℕ) (ε κ δ : ℝ)
    (hr : 2 ≤ r) (hε : 0 < ε) (hκ : 0 < κ)
    (hδ : δ < min (((r : ℝ) - 1) * ε) κ / (2 * (r : ℝ))) :
    0 < min (((r : ℝ) - 1) * ε) κ ∧
    0 < min (((r : ℝ) - 1) * ε) κ - 2 * (r : ℝ) * δ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hb_pos : 0 < min (((r : ℝ) - 1) * ε) κ :=
    lt_min (mul_pos (by linarith) hε) hκ
  have hmul : 2 * (r : ℝ) * δ < min (((r : ℝ) - 1) * ε) κ := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (r : ℝ))).mp hδ
    linarith
  exact ⟨hb_pos, by linarith⟩

theorem torus_offset_union_window (b r δ σ : ℝ) :
    σ + 2 * r * δ < b ↔ 0 < b - σ - 2 * r * δ := by
  constructor <;> intro h <;> linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyTorusGenerators
