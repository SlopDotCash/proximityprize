/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A quantitative gap between critical divisors of two partitions (`shared-critical-pencil.md`)

Standalone Mathlib-only formalization of the Wronskian critical-divisor gap inequality
`3 * (2 * m - 2 - g) ≤ 4 * m - 12 → 2 * m + 6 ≤ 3 * g`, the quarter-rate successor numbers
(`m = 268435454`, `g ≥ 178956972`, common degree `≥ 357913935`), the plane-image pullback
identity `2 * δ - 2 + δ * (b - 2) = m - 2`, and the zero-sum cubic identity for
`(P + Q, P - 2 * Q, Q - 2 * P)` from `docs/research/proximity-gap/shared-critical-pencil.md`:

1. **`shared_critical_gap_bound`:** for `m g : ℕ` with `3 ≤ m` and
   `3 * (2 * m - 2 - g) ≤ 4 * m - 12`, proves `2 * m + 6 ≤ 3 * g`, and for `6 ≤ m`, proves
   `min m ((2 * m + 8) / 3) = (2 * m + 8) / 3`.
2. **`shared_critical_wronskian_weight`:** verifies `0 + 1 + 2 + 3 = 6`, and at
   `m = 268435454`: `2 * m - 2 = 536870906`, `(2 * m + 8) / 3 = 178956972`,
   `2 * m - 2 - 178956971 = 357913935`, and `3 * m = 805306362`.
3. **`shared_critical_plane_case`:** for `b δ m : ℕ` with `2 ≤ b`, `1 ≤ δ`, and `m = b * δ`,
   proves `2 * δ - 2 + δ * (b - 2) = m - 2` and `2 * m - 2 - (m - 2) = m`.
4. **`shared_critical_cubic_identity`:** over any commutative ring `R`, for `P Q : R`, proves:
   - `(P + Q) + (P - 2 * Q) + (Q - 2 * P) = 0`,
   - `(P + Q) * (P - 2 * Q) * (Q - 2 * P) = -2 * P ^ 3 + 3 * P ^ 2 * Q + 3 * P * Q ^ 2 - 2 * Q ^ 3`.

This file does NOT formalize the smooth cubic surface embedding, the Wronskian nonvanishing in
characteristic `> 3m`, Luroth's theorem, or tame Riemann-Hurwitz.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SharedCriticalPencil

/-! ### 1. Wronskian gap inequality `2 * m + 6 ≤ 3 * g` -/

theorem shared_critical_gap_bound (m g : ℕ)
    (hm : 3 ≤ m) (hw : 3 * (2 * m - 2 - g) ≤ 4 * m - 12) :
    2 * m + 6 ≤ 3 * g ∧ (6 ≤ m → min m ((2 * m + 8) / 3) = (2 * m + 8) / 3) := by
  exact ⟨by omega, fun h6 => min_eq_right (by omega)⟩

/-! ### 2. Wronskian weight and quarter-rate successor constants -/

theorem shared_critical_wronskian_weight :
    let m : ℕ := 268435454
    0 + 1 + 2 + 3 = 6 ∧
    2 * m - 2 = 536870906 ∧
    (2 * m + 8) / 3 = 178956972 ∧
    2 * m - 2 - 178956971 = 357913935 ∧
    3 * m = 805306362 := by
  norm_num

/-! ### 3. Plane-image pullback degree bound -/

theorem shared_critical_plane_case (b δ m : ℕ) (hb : 2 ≤ b) (hδ : 1 ≤ δ) (hm : m = b * δ) :
    2 * δ - 2 + δ * (b - 2) = m - 2 ∧ 2 * m - 2 - (m - 2) = m := by
  have hmul : δ * (b - 2) + 2 * δ = b * δ := by
    calc δ * (b - 2) + 2 * δ = δ * ((b - 2) + 2) := by ring
      _ = δ * b := by rw [Nat.sub_add_cancel hb]
      _ = b * δ := mul_comm _ _
  exact ⟨by omega, by omega⟩

/-! ### 4. Zero-sum and cubic product identities -/

theorem shared_critical_cubic_identity {R : Type*} [CommRing R] (P Q : R) :
    (P + Q) + (P - 2 * Q) + (Q - 2 * P) = 0 ∧
    (P + Q) * (P - 2 * Q) * (Q - 2 * P) =
      -2 * P ^ 3 + 3 * P ^ 2 * Q + 3 * P * Q ^ 2 - 2 * Q ^ 3 := by
  exact ⟨by ring, by ring⟩

end ArkLib.Research.ProximityGap.Frontier.SharedCriticalPencil
