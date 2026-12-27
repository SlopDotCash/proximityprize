/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Counting all colliding pairs at the two poles (`mca-balanced-derivative.md`)

Standalone Mathlib-only formalization of the occupancy recurrence, Fourier-factor unit-circle
bound, pair-count convexity step, and exact gain-21 arithmetic from
`docs/research/proximity-gap/mca-balanced-derivative.md`:

1. **`occupancy_F6_6`:** defines `F 0 h = if h = 0 then 1 else 0` and
   `F (d + 1) h = (F d h)^2 + (if 1 ≤ h then (F d (h - 1))^2 else 0) +
   (if 2 ≤ h then (F d (h - 2))^2 else 0)`, and proves `F 6 6 = 2163685631571`.
2. **`pair_count_balanced_step`:** for any `c1 c2 : ℕ` with `c2 + 2 ≤ c1`, proves
   `Nat.choose (c1 - 1) 2 + Nat.choose (c2 + 1) 2 < Nat.choose c1 2 + Nat.choose c2 2`,
   showing balanced classes (`a, a + 1`) minimize colliding pairs.
3. **`unit_circle_pair_product_le_two`:** for any `z : ℂ` with `‖z‖ = 1`, proves
   `‖1 + z‖ * ‖1 - z‖ ≤ 2`.
4. **`mca_balanced_derivative_gain21`:** using the quoted census counts
   `N = 23125839625857636375866681264198123520` and `M = 90141800925247843355251607523557376`,
   verifies:
   - `U = N / 512 + F 6 6 * 2^64 = 45207568474354748899179692027805696` and `U ≤ M`,
   - at `g = 21`, `r = 2^22 / 21`, `L = 2^128 / r = 1703728905916739082469030919208965`,
   - `(2 * r - 1) * M^2 < 2^254`,
   - setting `a = M / L`, `b = M % L`, proves
     `2339635215759621398830758984555029782 ≤ L * Nat.choose a 2 + b * a`,
   - and the resulting exceptional-prime upper bound quotient is `< 2^128`.

This file does NOT formalize the underlying orientation census producing `N, M`, the
two-incident prime-root theorem from `mca-dual-prime.md`, Fourier inversion over
`(Z/512Z) × (Z/4Z)`, or the remaining gains `30, 512, 1000, 1100, 1111` in
`scripts/probes/probe_mca_balanced_derivative.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaBalancedDerivative

/-! ### 1. Occupancy-pattern recurrence `F_6(6)` -/

def F : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, h =>
    (F d h) ^ 2 +
      (if 1 ≤ h then (F d (h - 1)) ^ 2 else 0) +
      (if 2 ≤ h then (F d (h - 2)) ^ 2 else 0)

theorem occupancy_F6_6 : F 6 6 = 2163685631571 := by
  decide

/-! ### 2. Convexity step for colliding pairs -/

theorem pair_count_balanced_step (c1 c2 : ℕ) (h : c2 + 2 ≤ c1) :
    Nat.choose (c1 - 1) 2 + Nat.choose (c2 + 1) 2 < Nat.choose c1 2 + Nat.choose c2 2 := by
  obtain ⟨k, hk⟩ : ∃ k, c1 = k + 1 := ⟨c1 - 1, by omega⟩
  subst hk
  have h1 : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 := Nat.choose_succ_succ k 1
  have h2 : Nat.choose (c2 + 1) 2 = Nat.choose c2 1 + Nat.choose c2 2 := Nat.choose_succ_succ c2 1
  simp only [Nat.add_sub_cancel, Nat.choose_one_right] at h1 h2 ⊢
  omega

/-! ### 3. Unit-circle Fourier-pair bound -/

theorem unit_circle_pair_product_le_two (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ * ‖1 - z‖ ≤ 2 := by
  have hmul : ‖1 + z‖ * ‖1 - z‖ = ‖1 - z ^ 2‖ := by
    rw [← norm_mul]
    congr 1
    ring
  rw [hmul]
  calc
    ‖1 - z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le 1 (z ^ 2)
    _ = 1 + ‖z‖ ^ 2 := by rw [norm_one, norm_pow]
    _ = 2 := by rw [hz]; norm_num

/-! ### 4. Gain-21 arithmetic from the quoted census counts -/

theorem mca_balanced_derivative_gain21 :
    let N : ℕ := 23125839625857636375866681264198123520
    let M : ℕ := 90141800925247843355251607523557376
    let A : ℕ := 2163685631571
    let U : ℕ := N / 512 + A * 2 ^ 64
    let r : ℕ := 2 ^ 22 / 21
    let L : ℕ := 2 ^ 128 / r
    let a : ℕ := M / L
    let b : ℕ := M % L
    U = 45207568474354748899179692027805696 ∧
    U ≤ M ∧
    L = 1703728905916739082469030919208965 ∧
    (2 * r - 1) * M ^ 2 < 2 ^ 254 ∧
    2339635215759621398830758984555029782 ≤ L * Nat.choose a 2 + b * a ∧
    (2 * (Nat.choose U 2 + Nat.choose (M - U) 2)) /
      (128 * (L * Nat.choose a 2 + b * a)) < 2 ^ 128 := by
  dsimp only
  simp only [Nat.choose_two_right]
  norm_num

end ArkLib.Research.ProximityGap.Frontier.McaBalancedDerivative
