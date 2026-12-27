/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Differential cuts at rate one sixteenth (`sixteenth-cuts.md`)

Standalone Mathlib-only formalization of the primary cutoff and differential-cut applicability
bounds, the early-stage boundary dominance, the compressed-cap identities, and the exact 39-digit
ceiling-vs-budget margin from `docs/research/proximity-gap/sixteenth-cuts.md`
(`scripts/probes/fourth_order_lists/sixteenth_cuts.py`):

1. **`sixteenth_cuts_primary_and_applicability`:** verifies `n = 2^30`, `k = 2^26`, `D = k - 1`,
   `A = 204,347,883`, `gamma = A - D + 4`, `L = 398,861,940,503`,
   `1962 * A - L - 15 * gamma = 10,020,583`, initial caps `(371, 175, 25)`, first failure
   `869,393,942 = 869,328,491 + 65,451`, late-support `D * 730,800 <= 240,000 * (A - 1)`, and
   differential-cut applicability bounds (`10^4 < k`, `k < A < n`, `n <= 6 A`, `n <= 10 (A - k)`,
   `730,800 < k - 2,600`).
2. **`sixteenth_cuts_early_boundary`:** proves that for any `d, w, q : ℕ` with `q >= 1` and
   `4 * q <= w <= 4 * d`, if `¬ (d <= 160 ∧ w <= 41)`, then either `(161, 4, 1)` or `(11, 42, 1)`
   is dominated componentwise.
3. **`sixteenth_cuts_compressed_caps`:** for all `d <= 133`, `w <= 34`, verifies
   `(5943 - 16 * d) / 8 = 742 - 2 * d`, `(2813 - 16 * w) / 8 = 351 - 2 * w`,
   `(351 - 2 * w) + 1 <= 742 - 2 * d`, and `175 - w + 1 <= 371 - d`.
4. **`sixteenth_cuts_budget_margin`:** verifies the reported ceiling
   `153915181328042013279513480825577897958` lies below
   `154095187621958656428822154526901524485` with exact slack
   `180006293916643149308673701323626527`.

This file does NOT formalize the four rank evaluations, the 169 quotient tests (including the
32 late `CUTS` triples not listed in the prose), the 254,144 cofactor inequalities, the 8,526-case
partition maximization, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SixteenthCuts

/-! ### 1. Primary cutoff, late-support inequality, and applicability bounds -/

theorem sixteenth_cuts_primary_and_applicability :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 26
    let D : ℕ := k - 1
    let A : ℕ := 204347883
    let gamma : ℕ := A - D + 4
    let m : ℕ := 1962
    let W : ℕ := 2813
    let v : ℕ := 5943
    let c : ℕ := 414
    let ell : ℕ := 16
    let L : ℕ := 398861940503
    m * A - L - (ell - 1) * gamma = 10020583 ∧
    v / ell = 371 ∧ W / ell = 175 ∧ c / ell = 25 ∧
    n - A + 1 = 869393942 ∧
    869393942 - 869328491 = 65451 ∧
    D * 730800 ≤ 240000 * (A - 1) ∧
    10000 < k ∧ k < A ∧ A < n ∧
    n ≤ 6 * A ∧ n ≤ 10 * (A - k) ∧
    730800 < k - 2600 := by
  norm_num

/-! ### 2. Early-stage boundary dominance -/

theorem sixteenth_cuts_early_boundary (d w q : ℕ)
    (hq : 1 ≤ q) (hlo : 4 * q ≤ w) (hhi : w ≤ 4 * d)
    (hout : ¬ (d ≤ 160 ∧ w ≤ 41)) :
    (161 ≤ d ∧ 4 ≤ w ∧ 1 ≤ q) ∨ (11 ≤ d ∧ 42 ≤ w ∧ 1 ≤ q) := by
  by_cases hd : 161 ≤ d
  · left; exact ⟨hd, by omega, hq⟩
  · right; exact ⟨by omega, by omega, hq⟩

/-! ### 3. Residual and compressed cap identities -/

theorem sixteenth_cuts_compressed_caps (d w : ℕ) (hd : d ≤ 133) (hw : w ≤ 34) :
    (5943 - 16 * d) / 8 = 742 - 2 * d ∧
    (2813 - 16 * w) / 8 = 351 - 2 * w ∧
    (351 - 2 * w) + 1 ≤ 742 - 2 * d ∧
    175 - w + 1 ≤ 371 - d := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ### 4. Exact 39-digit ceiling-vs-budget margin -/

theorem sixteenth_cuts_budget_margin :
    let ceiling : ℕ := 153915181328042013279513480825577897958
    let budget : ℕ := 154095187621958656428822154526901524485
    ceiling < budget ∧
    budget - ceiling = 180006293916643149308673701323626527 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SixteenthCuts
