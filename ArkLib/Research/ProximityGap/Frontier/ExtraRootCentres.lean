/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Extra Root Centres

Exact agreement/error conversions, degree-budget checks, and benchmark-prime
table bounds from `docs/research/proximity-gap/extra-root-centres.md`.

Main results:
- `erc_bls_table`: exact `n = 2^30` identities `E + t = n` across all four
  rates (`1/2, 1/4, 1/8, 1/16`), with each `t > k`.
- `erc_eighth_adjacent`: the adjacent eighth-rate count `310710570` pairs with
  `763031254` errors to sum to `2^30`.
- `erc_prime_table_bounds`: for both named benchmark primes across rates
  `1/2, 1/4, 1/8`, every threshold `t` satisfies `k + n / 10 < t < n`.
- `erc_denom_deg_nonneg`: for `m = n / 16`, `s >= m + 1` and `deg B <= t + 1 - k - m`
  require `t + 1 >= k + m`.
- `erc_max_list_sizes`: exact reported list maxima `(3, 5, 3, 1)` are bounded by `5`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact `E + t = 2^30` and `t > k` across all four BLS-prime table rows. -/
theorem erc_bls_table :
    let n : ℕ := 2 ^ 30
    (350453407 + 723288417 = n ∧ n / 2 < 723288417) ∧
    (599372404 + 474369420 = n ∧ n / 4 < 474369420) ∧
    (763031255 + 310710569 = n ∧ n / 8 < 310710569) ∧
    (869432576 + 204309248 = n ∧ n / 16 < 204309248) := by
  norm_num

/-- Adjacent eighth-rate threshold `310710570` pairs with `763031254` errors. -/
theorem erc_eighth_adjacent :
    763031254 + 310710570 = (2 ^ 30 : ℕ) := by
  norm_num

/-- Named benchmark-prime thresholds satisfy `k + n / 10 < t < n` at rates `1/2, 1/4, 1/8`. -/
theorem erc_prime_table_bounds :
    let n : ℕ := 2 ^ 30
    let m : ℕ := n / 10
    (n / 2 + m < 754368055 ∧ 754368055 < n ∧
     n / 2 + m < 752693018 ∧ 752693018 < n) ∧
    (n / 4 + m < 533554972 ∧ 533554972 < n ∧
     n / 4 + m < 523986010 ∧ 523986010 < n) ∧
    (n / 8 + m < 366414397 ∧ 366414397 < n ∧
     n / 8 + m < 364535349 ∧ 364535349 < n) := by
  norm_num

/-- Feasibility of the denominator degree interval `m + 1 <= deg B <= t + 1 - k - m`. -/
theorem erc_denom_deg_nonneg (s m t k : ℕ) (hs : m + 1 ≤ s) (hB : s + k + m ≤ t + 1) :
    k + 2 * m + 1 ≤ t + 1 := by
  omega

/-- Reported exact maximum list sizes `(3, 5, 3, 1)` are positive and at most `5`. -/
theorem erc_max_list_sizes :
    (0 < 3 ∧ 3 ≤ 5) ∧ (0 < 5 ∧ 5 ≤ 5) ∧ (0 < 1 ∧ 1 ≤ 5) := by
  decide

end ArkLib.Research.ProximityGap.Frontier
