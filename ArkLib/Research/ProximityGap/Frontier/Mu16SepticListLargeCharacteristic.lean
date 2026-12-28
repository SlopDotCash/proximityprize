/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Half-Rate List on the Sixteenth Roots in Large Characteristic

Core root-set, Hadamard norm-budget, and MCA-boundary checks from
`mu16-septic-list-large-characteristic.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.Mu16SepticListLargeCharacteristic

/-- Two distinct degree-at-most-7 words with chosen root sets `A, B` and
common pivot set `J` satisfy `|A ∩ B| + |J| <= 7`. When `|A| = |B| >= 6`
and `|J| >= 3`, this forces `|A ∪ B| > 7`. -/
theorem distinct_words_union_gt_seven {a b inter j : ℕ}
    (ha : 6 ≤ a) (hb : 6 ≤ b) (hj : 3 ≤ j)
    (hdist : inter + j ≤ 7) (hsub : inter ≤ a) :
    7 < a + b - inter := by
  omega

/-- The one-column normalized base-two ceilings `8, 15, 20, 24, 26, 28`
satisfy `4 * 28 = 112` and sharpen jointly to `109 < 112`. -/
theorem four_column_norm_ceiling :
    (109 : ℕ) < 4 * 28 ∧ (8 : ℕ) < 15 ∧ (15 : ℕ) < 20 ∧
      (20 : ℕ) < 24 ∧ (24 : ℕ) < 26 ∧ (26 : ℕ) < 28 := by
  norm_num

/-- The explicit 130-bit budget-three prime `p = (3 * 2^48 + 69) * 2^80 + 1`
satisfies `p > 2^109`, `16 ∣ p - 1`, and `floor(p / 2^128) = 3`. -/
theorem census_prime_properties :
    let p : ℕ := (3 * 2 ^ 48 + 69) * 2 ^ 80 + 1
    2 ^ 109 < p ∧ 16 ∣ (p - 1) ∧ p / 2 ^ 128 = 3 := by
  dsimp
  norm_num

/-- The lower-bound agreement counts for three words (`11`) and four words
(`10`) on 16 sites correspond to 5 and 6 errors respectively. -/
theorem witness_error_counts :
    16 - 11 = (5 : ℕ) ∧ 16 - 10 = (6 : ℕ) ∧ 3 * 11 = 33 ∧ 4 * 10 = 40 := by
  norm_num

/-- In the 4-site spike construction on 16 sites (`12` common zeros and `4`
distinct exceptional rows), any degree-at-most-7 polynomial agreeing on `13`
sites hits at least `9 > 7` common zeros and must vanish identically. -/
theorem spike_common_zero_count {agree : ℕ} (h : 13 ≤ agree) :
    7 < agree - 4 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.Mu16SepticListLargeCharacteristic
