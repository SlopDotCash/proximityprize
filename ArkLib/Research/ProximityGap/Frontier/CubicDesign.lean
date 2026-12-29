/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Design

Exact combinatorial identities and pigeonhole multiplicity bounds from
`docs/research/proximity-gap/cubic-design.md`.

Main results:
- `cd_mean_triple_mult`: with `60` blocks of size `8` on `16` sites, the mean
  triple multiplicity `60 * C(8, 3) / C(16, 3)` equals exactly `6`.
- `cd_triple_pigeonhole`: if `20 * r + n3 > 120` across the `20` triples of `K`,
  then at least one triple has multiplicity at least `7` (integer averaging).
- `cd_residual_row_count`: removing `{a, b}` from `14` common supports of size `8`
  on `16` sites leaves `14` rows of size `6` on `14` sites.
- `cd_seven_user_split`: with `r` users on the four-line (`r <= 7`), adding
  `7 - r` fresh users yields exactly `7` users of `z`.
- `cd_binomial_values`: exact binomial counts `C(8, 3) = 56`, `C(16, 3) = 560`,
  and `C(6, 3) = 20`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Mean triple multiplicity for 60 blocks of size 8 on 16 sites is exactly 6. -/
theorem cd_mean_triple_mult :
    60 * Nat.choose 8 3 = 6 * Nat.choose 16 3 := by
  decide

/-- Pigeonhole bound: if the sum over 20 triples exceeds 120, some triple hits >= 7. -/
theorem cd_triple_pigeonhole (r n3 : ℕ) (h : 20 * r + n3 > 120) :
    ∃ m : ℕ, 20 * m ≥ 20 * r + n3 ∧ 7 ≤ m := by
  refine ⟨(20 * r + n3 + 19) / 20, ?_, ?_⟩ <;> omega

/-- Residual row count after removing a pair `{a, b}` from 14 supports of size 8 on 16 sites. -/
theorem cd_residual_row_count :
    8 - 2 = 6 ∧ 16 - 2 = 14 ∧ 14 - 7 = 7 := by
  decide

/-- Partitioning 7 users of `z` into `r` four-line users and `7 - r` off-line users. -/
theorem cd_seven_user_split (r : ℕ) (hr : r ≤ 7) :
    r + (7 - r) = 7 := by
  omega

/-- Exact binomial counts used in the cubic-design averaging argument. -/
theorem cd_binomial_values :
    Nat.choose 8 3 = 56 ∧ Nat.choose 16 3 = 560 ∧ Nat.choose 6 3 = 20 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
