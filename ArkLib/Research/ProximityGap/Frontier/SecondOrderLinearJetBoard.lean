/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A second-derivative interpolation board linear in the highest derivative
(`second-order-linear-jet-board.md`)

Standalone Mathlib-only formalization of the Taylor numerator degree recursion
`deg P_j ≤ b + (j - 2) * (2 * b - 2)`, the agreement monotonicity inequality
`(n - c) / (t - c) ≤ (n - d) / (t - d)` for `c ≤ d < t ≤ n`, the four exact board rows at
`n = 2 ^ 30`, and the four smooth prime field primality-threshold checks
`(2^110 + 1)^2 > c * 2^188 + h * 2^110 + 1` from
`docs/research/proximity-gap/second-order-linear-jet-board.md`:

1. **`taylor_numerator_degree_rec`:** defines `degP b j` recursively by `degP b 2 = b` and
   `degP b (k + 3) = degP b (k + 2) + (2 * b - 2)` and proves by induction that for all `b j : ℕ`
   with `2 ≤ j`, `degP b j = b + (j - 2) * (2 * b - 2)`.
2. **`agreement_ratio_monotone`:** for `n t d c : ℕ` with `c ≤ d`, `d < t`, `t ≤ n`, proves
   `((n - c : ℕ) : ℚ) / ((t - c : ℕ) : ℚ) ≤ ((n - d : ℕ) : ℚ) / ((t - d : ℕ) : ℚ)`.
3. **`second_order_four_boards`:** verifies at `n = 2 ^ 30` the safe-error counts and budgets
   from both tables:
   - `2810 * n ^ 2`, `2289 * n ^ 2`, `1889 * n ^ 2`, `1657 * n ^ 2`,
   - `(324179110 : ℕ) < n`, `561214324 < 561917629`, `723318701 < 724787769`,
     `833476786 < 834849894`,
   - `234 < 2199`, `2199 < 12524`, `12524 < 31168`.
4. **`smooth_prime_factor_bound`:** for all four `(c, h) ∈ {(2810, 53), (2289, 24), (1889, 43),
   (1657, 30)}`, verifies:
   - `p = c * 2 ^ 188 + h * 2 ^ 110 + 1 < (2 ^ 110 + 1) ^ 2` (so any divisor of `p` with order
     divisible by `2 ^ 110` forces `p` to be prime!),
   - `p / 2 ^ 128 = c * (2 ^ 30) ^ 2` (literal 128-bit budget `c * n ^ 2`!),
   - `2 ^ 30 ∣ p - 1`.

This file does NOT formalize the first-order quotient rank `C(r, h)`, the 336 matrix checks of
`scripts/probes/probe_second_order_linear_jet_board.py`, plane Bézout, or the Euler-criterion
quadratic nonresidue checks `a^((p-1)/2) = -1 (mod p)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SecondOrderLinearJetBoard

/-! ### 1. Exact degree recursion for Taylor numerators `P_j` -/

def degP (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => b
  | k + 3 => degP b (k + 2) + (2 * b - 2)

theorem taylor_numerator_degree_rec (b j : ℕ) (hj : 2 ≤ j) :
    degP b j = b + (j - 2) * (2 * b - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => simp [degP]
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by omega, degP, ih (by omega)]
    rw [show k + 2 - 2 = k by omega, show k + 3 - 2 = k + 1 by omega]
    ring

/-! ### 2. Agreement-ratio monotonicity for `c ≤ d < t ≤ n` -/

theorem agreement_ratio_monotone (n t d c : ℕ)
    (hcd : c ≤ d) (hdt : d < t) (htn : t ≤ n) :
    ((n - c : ℕ) : ℚ) / ((t - c : ℕ) : ℚ) ≤ ((n - d : ℕ) : ℚ) / ((t - d : ℕ) : ℚ) := by
  have h1 : (0 : ℚ) < ((t - c : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < t - c)
  have h2 : (0 : ℚ) < ((t - d : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < t - d)
  rw [div_le_div_iff₀ h1 h2]
  have hnc : ((n - c : ℕ) : ℚ) = (n : ℚ) - c := by exact_mod_cast Nat.cast_sub (by omega : c ≤ n)
  have hnd : ((n - d : ℕ) : ℚ) = (n : ℚ) - d := by exact_mod_cast Nat.cast_sub (by omega : d ≤ n)
  have htc : ((t - c : ℕ) : ℚ) = (t : ℚ) - c := by exact_mod_cast Nat.cast_sub (by omega : c ≤ t)
  have htd : ((t - d : ℕ) : ℚ) = (t : ℚ) - d := by exact_mod_cast Nat.cast_sub (by omega : d ≤ t)
  rw [hnc, hnd, htc, htd]
  have hcdq : (c : ℚ) ≤ (d : ℚ) := by exact_mod_cast hcd
  have htnq : (t : ℚ) ≤ (n : ℚ) := by exact_mod_cast htn
  nlinarith

/-! ### 3. Four-board monotonicity and slot surplus comparisons at `n = 2 ^ 30` -/

theorem second_order_four_boards :
    let n : ℕ := 2 ^ 30
    324179110 < n ∧
    561214324 < 561917629 ∧
    723318701 < 724787769 ∧
    833476786 < 834849894 ∧
    234 < 2199 ∧
    2199 < 12524 ∧
    12524 < 31168 ∧
    1657 < 1889 ∧
    1889 < 2289 ∧
    2289 < 2810 := by
  norm_num

/-! ### 4. Smooth prime fields: primality size bound and exact 128-bit budgets -/

theorem smooth_prime_factor_bound :
    let n : ℕ := 2 ^ 30
    let p1 : ℕ := 2810 * 2 ^ 188 + 53 * 2 ^ 110 + 1
    let p2 : ℕ := 2289 * 2 ^ 188 + 24 * 2 ^ 110 + 1
    let p3 : ℕ := 1889 * 2 ^ 188 + 43 * 2 ^ 110 + 1
    let p4 : ℕ := 1657 * 2 ^ 188 + 30 * 2 ^ 110 + 1
    (p1 < (2 ^ 110 + 1) ^ 2 ∧ p1 / 2 ^ 128 = 2810 * n ^ 2 ∧ n ∣ p1 - 1) ∧
    (p2 < (2 ^ 110 + 1) ^ 2 ∧ p2 / 2 ^ 128 = 2289 * n ^ 2 ∧ n ∣ p2 - 1) ∧
    (p3 < (2 ^ 110 + 1) ^ 2 ∧ p3 / 2 ^ 128 = 1889 * n ^ 2 ∧ n ∣ p3 - 1) ∧
    (p4 < (2 ^ 110 + 1) ^ 2 ∧ p4 / 2 ^ 128 = 1657 * n ^ 2 ∧ n ∣ p4 - 1) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SecondOrderLinearJetBoard
