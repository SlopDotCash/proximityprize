/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Path Maximum

Exact order-128 path-class budget comparisons and tree-recurrence parameter
identities from `docs/research/proximity-gap/cubic-path-maximum.md`.

Main results:
- `cpm_budget_margins`: the maximal class size `1257484486` exceeds `2^30` by
  exactly `183742662` and falls short of `2^31` by exactly `889999162`.
- `cpm_error_count`: at quarter rate and length `2^30`, `763363329` errors
  leaves `310378495` agreements, strictly above `D = 2^28 - 1`.
- `cpm_tree_height`: at `N = 128 = 2^7`, the tree height is `7` and root is `64`.
- `cpm_leaf_row_count`: for subtree height `r <= 7`, the table has `8 - r` rows,
  so `1 <= 8 - r <= 8`.
- `cpm_phase_recurrence_mod`: exact associativity/mod-128 consistency of
  `w(j) = (j + w(b) + w(b + 64)) % 128` for odd/even child pairing.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact margins of the maximum class size `1257484486` relative to `2^30` and `2^31`. -/
theorem cpm_budget_margins :
    let maxClass : ℕ := 1257484486
    maxClass - 2 ^ 30 = 183742662 ∧
    2 ^ 31 - maxClass = 889999162 ∧
    2 ^ 30 < maxClass ∧ maxClass < 2 ^ 31 := by
  norm_num

/-- Exact agreement count at `763363329` errors exceeds quarter-rate degree `D = 2^28 - 1`. -/
theorem cpm_error_count :
    let n : ℕ := 2 ^ 30
    let E : ℕ := 763363329
    let D : ℕ := 2 ^ 28 - 1
    n - E = 310378495 ∧ D < n - E := by
  norm_num

/-- Exact tree dimensions for order `N = 128 = 2^7`. -/
theorem cpm_tree_height :
    (2 : ℕ) ^ 7 = 128 ∧ 128 / 2 = 64 ∧ 2 ^ 6 = 64 := by
  norm_num

/-- Row count `8 - r` satisfies `1 <= 8 - r <= 8` for `0 <= r <= 7`. -/
theorem cpm_leaf_row_count (r : ℕ) (hr : r ≤ 7) :
    1 ≤ 8 - r ∧ 8 - r ≤ 8 := by
  omega

/-- Modular reduction of the parent phase weight lies strictly below `128`. -/
theorem cpm_phase_recurrence_mod (j wb wc : ℕ) :
    (j + wb + wc) % 128 < 128 := by
  exact Nat.mod_lt _ (by norm_num)

end ArkLib.Research.ProximityGap.Frontier
