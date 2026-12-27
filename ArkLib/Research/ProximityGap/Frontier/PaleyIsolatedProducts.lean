/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Isolated product equalities forced by arbitrary Paley bias (`paley-isolated-products.md`)

Standalone Mathlib-only formalization of the exponent inequalities controlling
the conditioned deletion losses (`k / (2 * r - 2) ≤ β / 3`, `-5 * β / 12 < -β / 4`), the
second-relation exponent bound `(2 * r + 1) * β / (8 * r) - β + (1 - β) / (r - 1) ≤ -β / 4`, and
the Holder interpolation exponent identities from
`docs/research/proximity-gap/paley-isolated-products.md`:

1. **`deletion_exponent_bound`:** for `r : ℕ`, `k : ℕ`, and `β : ℝ` with `4 ≤ r`, `0 < β`,
   and `(k : ℝ) ≤ β * (r : ℝ) / 2`, proves:
   - `(k : ℝ) / (2 * (r : ℝ) - 2) ≤ β / 3`,
   - `β / 4 + β / 3 - β = -5 * β / 12` and `-5 * β / 12 < -β / 4`.
2. **`second_relation_exponent_bound`:** for `r : ℕ` and `β : ℝ` with `4 ≤ r`, `0 < β`,
   and `1 / (r : ℝ) ≤ β / 4`, proves:
   - `(1 - β) / ((r : ℝ) - 1) ≤ β / 3`,
   - `(2 * (r : ℝ) + 1) * β / (8 * (r : ℝ)) - β + (1 - β) / ((r : ℝ) - 1) ≤ -β / 4`.
3. **`holder_ratio_exponent_check`:** for `r k : ℚ` with `r ≠ 1`, verifies the exact
   Holder interpolation exponent identities:
   `(2 * r - k) / (2 * r - 2) + k / (2 * r - 2) = r / (r - 1)` and
   `((k - 2) / (2 * r - 2) + (2 * r - k - 2) / (2 * r - 2)) - 1 = -1 / (r - 1)`.
4. **`single_sample_cost_check`:** for `r : ℕ` and `β : ℝ` with `4 ≤ r` and `0 < β`,
   proves `β / (8 * (r : ℝ)) + β / 3 - β < -β / 4`.

This file does NOT formalize multiplicative character orthogonality, Fourier inversion, the
polynomial zero bound on product sets, or Holder's inequality on `S_j`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyIsolatedProducts

/-! ### 1. First deletion-loss exponent bound -/

theorem deletion_exponent_bound (r k : ℕ) (β : ℝ)
    (hr : 4 ≤ r) (hβ0 : 0 < β) (hk : (k : ℝ) ≤ β * (r : ℝ) / 2) :
    (k : ℝ) / (2 * (r : ℝ) - 2) ≤ β / 3 ∧
    β / 4 + β / 3 - β = -5 * β / 12 ∧
    -5 * β / 12 < -β / 4 := by
  have hrq : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hden : 0 < 2 * (r : ℝ) - 2 := by linarith
  refine ⟨?_, by ring, by linarith⟩
  rw [div_le_iff₀ hden]
  nlinarith

/-! ### 2. Second-relation deletion-loss exponent bound -/

theorem second_relation_exponent_bound (r : ℕ) (β : ℝ)
    (hr : 4 ≤ r) (hβ0 : 0 < β) (hinv : 1 / (r : ℝ) ≤ β / 4) :
    (1 - β) / ((r : ℝ) - 1) ≤ β / 3 ∧
    (2 * (r : ℝ) + 1) * β / (8 * (r : ℝ)) - β + (1 - β) / ((r : ℝ) - 1) ≤ -β / 4 := by
  have hrq : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : 0 < (r : ℝ) - 1 := by linarith
  have hrb : 4 ≤ β * (r : ℝ) := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < (r : ℝ))).mp hinv
    linarith
  have hterm : (1 - β) / ((r : ℝ) - 1) ≤ β / 3 := by
    rw [div_le_iff₀ hr1]
    nlinarith
  have hfirst : (2 * (r : ℝ) + 1) * β / (8 * (r : ℝ)) ≤ 9 * β / 32 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * (r : ℝ))]
    nlinarith
  exact ⟨hterm, by linarith⟩

/-! ### 3. Holder interpolation exponent identity for `S_k * S_{2r-k} / S_{2r}` -/

theorem holder_ratio_exponent_check (r k : ℚ) (hr : r ≠ 1) :
    ((2 * r - k) / (2 * r - 2) + k / (2 * r - 2) = r / (r - 1)) ∧
    (((k - 2) / (2 * r - 2) + (2 * r - k - 2) / (2 * r - 2)) - 1 = -1 / (r - 1)) := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h2 : 2 * r - 2 ≠ 0 := by intro h; exact h1 (by linarith)
  constructor <;> (field_simp [h1, h2]; ring)

/-! ### 4. Single-sample (`k = 1`) deletion cost exponent -/

theorem single_sample_cost_check (r : ℕ) (β : ℝ) (hr : 4 ≤ r) (hβ0 : 0 < β) :
    β / (8 * (r : ℝ)) + β / 3 - β < -β / 4 := by
  have hrq : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : β / (8 * (r : ℝ)) ≤ β / 32 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * (r : ℝ))]
    nlinarith
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyIsolatedProducts
