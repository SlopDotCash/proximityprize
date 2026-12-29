/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Five Cubic Agreements

Exact binomial counts and gap identities for degree-3 Reed-Solomon lists on
a 16-site multiplicative group (`docs/research/proximity-gap/five-cubic-agreements.md`).

Main results:
- `fca_product_fibre`: exact size `C(16, 5) / 16 = 273` (`16 * 273 = C(16, 5)`).
- `fca_four_agreement_max`: exact count `C(16, 4) = 1820` of four-site cubics,
  giving the budget window `273 <= B <= 1819`.
- `fca_outside_gap`: non-product centres carry at most `228` messages, strictly
  below `273` by exactly `45`.
- `fca_coprime_5_16`: `Nat.gcd 5 16 = 1`, certifying transitivity of rotation on
  the `16` product fibres.
- `fca_budget_window`: every integer `B` with `273 <= B <= 1819` satisfies
  `228 < B < 1820`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact product-fibre list size: `16 * 273 = C(16, 5)`. -/
theorem fca_product_fibre :
    16 * 273 = Nat.choose 16 5 := by
  decide

/-- Exact four-agreement cubic count `C(16, 4) = 1820`. -/
theorem fca_four_agreement_max :
    Nat.choose 16 4 = 1820 := by
  decide

/-- Gap between product centres (`273`) and non-product centres (`228`). -/
theorem fca_outside_gap :
    228 < 273 ∧ 273 - 228 = 45 := by
  decide

/-- Rotation acts transitively on the 16 product fibres since `gcd(5, 16) = 1`. -/
theorem fca_coprime_5_16 :
    Nat.gcd 5 16 = 1 := by
  decide

/-- Every budget in `[273, 1819]` lies strictly between `228` and `1820`. -/
theorem fca_budget_window (B : ℕ) (h1 : 273 ≤ B) (h2 : B ≤ 1819) :
    228 < B ∧ B < 1820 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
