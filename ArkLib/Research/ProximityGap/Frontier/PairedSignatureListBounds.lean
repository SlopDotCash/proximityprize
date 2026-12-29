/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Counting Both Locator Signatures at the Named Production Primes

Exact allocation, overlap, and ceiling arithmetic from
`paired-signature-list-bounds.md` at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PairedSignatureListBounds

/-- Maximal uniform allocation formula `g = min (floor(h / k_*)) (floor(((R-1)*h + 1) / K))`
and resulting error ceilings `n - (18 * h - 1 + g)` for all four top-table rows. -/
theorem distributed_anchor_allocations :
    let n : ℕ := 2 ^ 30
    let h4 := n / 64
    let h8 := n / 128
    min (h4 / 599) ((3 * h4 + 1) / 2396) = 21006 ∧
      n - (18 * h4 - 1 + 21006) = 771730931 ∧
      min (h4 / 1351) ((3 * h4 + 1) / 5404) = 9313 ∧
      n - (18 * h4 - 1 + 9313) = 771742624 ∧
      min (h8 / 5) ((7 * h8 + 1) / 40) = 1468006 ∧
      n - (18 * h8 - 1 + 1468006) = 921278875 ∧
      min (h8 / 11) ((7 * h8 + 1) / 83) = 707472 ∧
      n - (18 * h8 - 1 + 707472) = 922039409 := by
  norm_num

/-- All four distributed-anchor word counts strictly exceed their budgets. -/
theorem distributed_words_beat_budgets :
    (2 : ℕ) ^ 30 < 1074183095 ∧
      (2 : ℕ) ^ 31 < 2148490550 ∧
      (2 : ℕ) ^ 30 < 1077148233 ∧
      (2 : ℕ) ^ 31 < 2147582240 := by
  norm_num

/-- Exact intersection sum for the second eighth-rate row:
`317856 + 254592 + 328626 + 532480 = 1433554`, and the word count exceeds
`2^31` by `98592`. -/
theorem second_eighth_intersections_and_margin :
    317856 + 254592 + 328626 + 532480 = (1433554 : ℕ) ∧
      2147582240 - (2 : ℕ) ^ 31 = 98592 := by
  norm_num

/-- Earlier dedicated-common-fiber table: `total_before - overlap > budget`
and all four ceilings improve over the previous serving-fiber ceilings. -/
theorem earlier_table_checks :
    1083833129 - 8986568 = (1074846561 : ℕ) ∧ (771731452 : ℕ) < 771733023 ∧
      2174783832 - 26852064 = (2147931768 : ℕ) ∧ (771743163 : ℕ) < 771745290 ∧
      1096999372 - 381996 = (1096617376 : ℕ) ∧ (921348780 : ℕ) < 921698305 ∧
      2166459824 - 1297200 = (2165162624 : ℕ) ∧ (922047831 : ℕ) < 922253434 := by
  norm_num

/-- The distributed-anchor ceilings strictly improve all four earlier
dedicated-common-fiber ceilings. -/
theorem distributed_improves_earlier :
    (771730931 : ℕ) < 771731452 ∧
      771742624 < 771743163 ∧
      921278875 < 921348780 ∧
      922039409 < 922047831 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PairedSignatureListBounds
