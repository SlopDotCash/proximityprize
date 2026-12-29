-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-persistent-dispersion.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListPersistentDispersion

/-!
# Dispersion Under Replacement of a Physical Hit

Standalone parameter and threshold verification from
`list-persistent-dispersion.md` (`n = 256h = 2^30`, `k = 32h`, `t = 34h`).
-/

/-- Block size `h = 2^22`. -/
def blockH : ℕ := 2 ^ 22

/-- Exact block length, dimension, and marked agreement count. -/
theorem lpd_params :
    256 * blockH = 2 ^ 30 ∧
    32 * blockH = 2 ^ 27 ∧
    34 * blockH = 142606336 := by
  norm_num [blockH]

/-- Dispersion index threshold `⌊32h / 37⌋` satisfies `37 * q ≤ 32h < 37 * (q + 1)`. -/
theorem lpd_dispersion_cutoff :
    32 * blockH / 37 = 3627506 ∧
    37 * 3627506 ≤ 32 * blockH ∧
    32 * blockH < 37 * 3627507 := by
  norm_num [blockH]

/-- Sampling threshold `I = 2^69` is strictly positive and below `2^128`. -/
theorem lpd_I_bounds : (0 : ℕ) < 2 ^ 69 ∧ (2 ^ 69 : ℕ) < 2 ^ 128 := by
  norm_num

/-- Set size `32` physical sites is strictly less than one block `h = 2^22`. -/
theorem lpd_sample_lt_block : (32 : ℕ) < blockH := by
  norm_num [blockH]

/-- Adding unmarked hits preserves monotonicity: `|S_F| ≤ |L_hits(F)|`. -/
theorem lpd_all_hits_mono {α : Type*} (S T : Finset α) (h : S ⊆ T) :
    S.card ≤ T.card :=
  Finset.card_le_card h

end ArkLib.Research.ProximityGap.Frontier.ListPersistentDispersion
