/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Resultant Counting at Every Derivative Order

Formalizes the elementary monotonicity, degree-cap, characteristic-cutoff, and
factor-ratio inequalities underlying the general order-`d` resultant list
bound.

Main results:
- `all_order_regular_mono`: for `1 ≤ K` and `ν1 ≤ ν2`,
  `1 + 2 * K * (ν1 - 1) ≤ 1 + 2 * K * (ν2 - 1)`.
- `all_order_singular_cap`: for `1 ≤ c` and `1 ≤ ν`,
  `ν ≤ 2 * c * ν` and `ν - 1 ≤ 2 * c * ν - 1`.
- `all_order_char_cutoff`: `K - 1 ≤ max (K - 1) (2 * c * ν)` and
  `2 * c * ν ≤ max (K - 1) (2 * c * ν)`.
- `all_order_capped_source`: `min t W ≤ t`, `min t W ≤ W`, and
  `W ≤ t → min t W = W`.
- `all_order_factor_mono`: if `k < A1 ≤ A2 ≤ n` and `1 ≤ i`, then
  `(n - k + i) / (A2 - k + i) ≤ (n - k + i) / (A1 - k + i)` in `ℚ`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Monotonicity of the regular-charge factor `1 + 2 * K * (ν - 1)` in the
total jet degree `ν`. -/
theorem all_order_regular_mono (K ν1 ν2 : ℕ) (hν : ν1 ≤ ν2) :
    1 + 2 * K * (ν1 - 1) ≤ 1 + 2 * K * (ν2 - 1) := by
  have hsub : ν1 - 1 ≤ ν2 - 1 := Nat.sub_le_sub_right hν 1
  have hmul : 2 * K * (ν1 - 1) ≤ 2 * K * (ν2 - 1) := Nat.mul_le_mul_left (2 * K) hsub
  omega

/-- For positive highest-jet degree `c` and jet degree `ν`, the derivative
resultant cap `2 * c * ν` dominates `ν`. -/
theorem all_order_singular_cap (c ν : ℕ) (hc : 1 ≤ c) :
    ν ≤ 2 * c * ν ∧ ν - 1 ≤ 2 * c * ν - 1 := by
  have h : ν ≤ 2 * c * ν := by
    calc ν = 1 * ν := by ring
      _ ≤ (2 * c) * ν := Nat.mul_le_mul_right ν (by omega)
  exact ⟨h, Nat.sub_le_sub_right h 1⟩

/-- The combined characteristic cutoff `max (K - 1) (2 * c * ν)` dominates both
the message-degree bound and the resultant jet-degree cap. -/
theorem all_order_char_cutoff (K c ν : ℕ) :
    K - 1 ≤ max (K - 1) (2 * c * ν) ∧ 2 * c * ν ≤ max (K - 1) (2 * c * ν) :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- Capping the total degree at `min t W` never exceeds either bound and equals
`W` whenever `W ≤ t`. -/
theorem all_order_capped_source (t W : ℕ) :
    min t W ≤ t ∧ min t W ≤ W ∧ (W ≤ t → min t W = W) :=
  ⟨min_le_left _ _, min_le_right _ _, fun h => min_eq_right h⟩

/-- Each product factor `(n - k + i) / (A - k + i)` is antitone in the
agreement threshold `A`. -/
theorem all_order_factor_mono (n k A1 A2 i : ℚ)
    (hkA1 : k < A1) (hA : A1 ≤ A2) (hA2n : A2 ≤ n) (hi : 0 ≤ i) :
    (n - k + i) / (A2 - k + i) ≤ (n - k + i) / (A1 - k + i) := by
  have hden1 : 0 < A1 - k + i := by linarith
  have hden2 : 0 < A2 - k + i := by linarith
  have hnum : 0 ≤ n - k + i := by linarith
  exact div_le_div_of_nonneg_left hnum hden1 (by linarith)

end ArkLib.Research.ProximityGap.Frontier
