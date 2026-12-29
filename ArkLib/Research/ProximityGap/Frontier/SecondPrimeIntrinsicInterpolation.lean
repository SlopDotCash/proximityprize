/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Intrinsic Interpolation Along Received Lines

Formalizes the jet codimension identity, local intersection multiplicity
inequalities, the exact numerical checks for the second prime at `677602242`
errors, and the uniform linear-field-budget margin at rate `1/16`.

Main results:
- `intrinsic_jet_codimension`:
  `C(μ + 1, 2) - C(μ - l + 1, 2) = μ * l - C(l, 2)` for `l ≤ μ`.
- `intrinsic_deriv_order_ineq`: for all `1 ≤ l`, `7 * l - 6 ≤ l * (3 * l - 2)`.
- `intrinsic_binom_two_ineq`: for all `1 ≤ l`, `l - 1 ≤ C(l, 2)`.
- `intrinsic_second_prime_checks`: exact parameter and constraint checks at
  `n = 2^30`, `d = 67108863`, `t = 396139582`, `μ = 160`, `s = 700000000`,
  `E = 256`, `m = 7`, `b = 3`.
- `intrinsic_uniform_sixteenth_margin`: for every multiple `N ≥ 2^30` of `16`,
  the uniform jet-coefficient surplus is strictly positive and the surviving
  labels exceed `3 * s + 26`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Number of independent jet constraints imposed by a local order-`l` factor
in `k(Z)[ε, w] / (ε, w)^μ` is `μ * l - C(l, 2)`. -/
theorem intrinsic_jet_codimension (μ l : ℕ) (hl : l ≤ μ) :
    (μ + 1).choose 2 - (μ - l + 1).choose 2 = μ * l - l.choose 2 := by
  have htri : ∀ a : ℕ, 2 * (a + 1).choose 2 = a * (a + 1) := by
    intro a
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + 1)).two_dvd |> fun h => by
      simpa [mul_comm] using h
  have hc1 := htri μ
  have hc2 := htri (μ - l)
  have hc3 : 2 * l.choose 2 = l * (l - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self l).two_dvd
  have hle1 : (μ - l + 1).choose 2 ≤ (μ + 1).choose 2 := by
    exact Nat.choose_le_choose 2 (by omega)
  have hle2 : l.choose 2 ≤ μ * l := by
    have hlm : l - 1 ≤ μ := by omega
    have hmul : l * (l - 1) ≤ l * μ := Nat.mul_le_mul_left l hlm
    have h2 : 2 * l.choose 2 ≤ 2 * (μ * l) := by linarith
    omega
  zify [hle1, hle2] at hc1 hc2 hc3 ⊢
  have hsub : ((μ - l : ℕ) : ℤ) = (μ : ℤ) - (l : ℤ) := Int.ofNat_sub hl
  by_cases hl0 : l = 0
  · subst hl0; norm_num
  · have hlsub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hsub] at hc2
    rw [hlsub] at hc3
    linarith

/-- Lower bound `l * (3 * l - 2) ≥ 7 * l - 6` used to sum local multiplicities
against the reverse second-derivative resultant. -/
theorem intrinsic_deriv_order_ineq (l : ℤ) (hl : 1 ≤ l) :
    7 * l - 6 ≤ l * (3 * l - 2) := by
  have hfac : l * (3 * l - 2) - (7 * l - 6) = (l - 1) * (3 * l - 6) := by ring
  by_cases h1 : l = 1
  · subst h1; norm_num
  · have h2 : 2 ≤ l := by omega
    nlinarith

/-- For every positive integer `l`, `l - 1 ≤ C(l, 2)`. -/
theorem intrinsic_binom_two_ineq (l : ℕ) (hl : 1 ≤ l) :
    l - 1 ≤ l.choose 2 := by
  have hc : 2 * l.choose 2 = l * (l - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self l).two_dvd
  by_cases h1 : l = 1
  · subst h1; norm_num
  · have h2 : 2 ≤ l := by omega
    nlinarith

/-- Exact arithmetic checks for the second-prime intrinsic interpolation proof
at `n = 2^30`, `d = 67108863`, `t = 396139582`, `μ = 160`, `s = 700000000`,
`E = 256`, `m = 7`, `b = 3`. -/
theorem intrinsic_second_prime_checks :
    let n : ℕ := 1073741824
    let d : ℕ := 67108863
    let W : ℕ := 230220153
    let s : ℕ := 700000000
    let b : ℕ := 3
    let m : ℕ := 7
    7 * 1187719155 ≤ 6 * n + (6 * b - 2) * W - 3 * b ^ 2 * d ∧
    160 * 1187719155 - (1187719155 - 1) ≤ 189921087469 ∧
    132961885083309467447 < 132961885113645549891 ∧
    b * s + (b - 1) * m = 2100000014 ∧
    2100000014 < 2118237741 := by
  norm_num

/-- Uniform rate-`1/16` jet-coefficient surplus and surviving-label count for
every multiple `N ≥ 2^30` of `16`. -/
theorem intrinsic_uniform_sixteenth_margin (N : ℕ) (hN : 2 ^ 30 ≤ N) :
    let s : ℕ := 10000000
    48 * ((s + 1) * 49152 + 256 * (s + 3 + 13 * 2080)) < 458273591 * N ∧
    3 * s + 26 + 13 + 13 * (N / 257) < 2 * N := by
  dsimp only
  constructor
  · omega
  · omega

end ArkLib.Research.ProximityGap.Frontier
