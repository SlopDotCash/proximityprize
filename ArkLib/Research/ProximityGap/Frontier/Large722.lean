/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Field-Independent List Ceiling at 722 Million Agreements

Exact ceiling, charge, and safe-error arithmetic from `large-722.md` at
`n = 2^30`, `k = 2^29`, and `A = 722000000`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.Large722

/-- Agreement count `722000000` and safe error count `351741824` partition
`n = 2^30`. -/
theorem agreement_error_partition :
    722000000 + 351741824 = (2 : ℕ) ^ 30 := by
  norm_num

/-- Exact ceiling equation: `L = C + floor((k + 4)^4 * 1027299 / 4)` where
`k = 2^29` and `C` is the sum of initial and additional deletion charges. -/
theorem ceiling_equals_charges_plus_ladder :
    let L : ℕ := 21343501361839496933251847219279510502666
    let C : ℕ := 6480995765648818804262219516799435850 +
      854248302679247313960229538420326400
    let k : ℕ := 2 ^ 29
    L - C = ((k + 4) ^ 4 * 1027299) / 4 := by
  norm_num

/-- Ordering of the maximum multipliers across `q = 1, 2, 3`:
`113832 < 220608 < 1027299 / 4`. -/
theorem multiplier_ordering :
    (113832 : ℚ) < 220608 ∧ (220608 : ℚ) < 1027299 / 4 := by
  norm_num

/-- For every prime `p >= 2^262`, the ceiling `L` is at most
`floor(p / 2^128)`, since `2^128 * L <= 2^262`. -/
theorem ceiling_fits_262_bit_prime {p : ℕ} (hp : 2 ^ 262 ≤ p) :
    (21343501361839496933251847219279510502666 : ℕ) ≤ p / 2 ^ 128 := by
  have hpow : (2 : ℕ) ^ 262 = 2 ^ 131 * 2 ^ 131 := by
    rw [← pow_add]
  have h1 : 2 ^ 128 * (21343501361839496933251847219279510502666 : ℕ) ≤ 2 ^ 131 * 2 ^ 131 := by
    norm_num
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [← hpow] at h1; exact le_trans h1 hp)

/-- The ladder fraction `1027299 / 4` expressed over the common denominator
`576` is `147931056 / 576`. -/
theorem common_denom_576 :
    (1027299 : ℕ) * 144 = 147931056 ∧ (4 : ℕ) * 144 = 576 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Large722
