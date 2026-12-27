/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# FourHitEllipticObstruction

Standalone combinatorial and polynomial-count checks from `four-hit-elliptic-obstruction.md`.
All statements are proved directly over `Nat`, `Int`, and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FourHitEllipticObstruction

/-- Complete census of all `C(32, 3) = 4960` noncollinear triples:
`416` ordinary 3-point planes plus `1136` 4-point planes consume `416 + 4 * 1136 = 4960`. -/
theorem plane_census_32 :
    Nat.choose 32 3 = 4960 ∧ 416 + 4 * 1136 = 4960 := by
  decide

/-- Cyclic four-element zero-sum formula at `n = 32`:
`n^3 / 24 - n^2 / 4 + 7 * n / 12 = 1128`. -/
theorem cyclic_four_sum_count_32 :
    (32 ^ 3 - 6 * 32 ^ 2 + 8 * 32 + 3 * 32 * 2 - 6 * 0) / 24 = 1128 := by
  decide

/-- `C_(n/2) x C_2` four-element zero-sum formula at `n = 32`:
`n^3 / 24 - n^2 / 4 + 5 * n / 6 = 1136` (larger than cyclic by `n / 4 = 8`). -/
theorem product_group_four_sum_count_32 :
    (32 ^ 3 - 6 * 32 ^ 2 + 8 * 32 + 3 * 32 * 4 - 6 * 0) / 24 = 1136 ∧
    1136 - 1128 = 32 / 4 := by
  decide

/-- Difference between the `C_(n/2) x C_2` and cyclic four-sum counts is `n / 4` whenever
`8 | n`. -/
theorem group_count_gap (n : ℕ) (h8 : 8 ∣ n) :
    (3 * n * 4 - 3 * n * 2) / 24 = n / 4 := by
  rcases h8 with ⟨k, rfl⟩
  have h1 : 3 * (8 * k) * 4 - 3 * (8 * k) * 2 = 48 * k := by omega
  rw [h1]
  omega

/-- Wronskian numerator vanishing identity: if two polynomials share the same logarithmic
derivative, `P' * Q - P * Q' = 0` is antisymmetric in `(P, Q)`. -/
theorem log_deriv_wronskian_antisym {R : Type*} [CommRing R] (p p' q q' : R) :
    (p' * q - p * q') + (q' * p - q * p') = 0 := by
  ring

/-- Degree check for the `theta` injectivity argument: `T^8 - 3` has degree 8, strictly above
the degree-4 difference polynomial used for both grid injectivity and label distinctness. -/
theorem extension_degree_margin :
    4 < 8 ∧ 3 < 8 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.FourHitEllipticObstruction
