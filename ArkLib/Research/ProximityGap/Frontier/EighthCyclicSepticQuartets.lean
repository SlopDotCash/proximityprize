/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Saturated Septic Quartets on the 64th Roots

Formalizes the triangle-sum edge balance (opposite edges equal), adjacent
edge-size classification `{4, 5, 6}`, exact census totals, the hypothetical
unrestricted-quartet error count `675,282,945 < 679,477,248`, and the quartic
inversion cancellation identity.

Main results:
- `eighth_septic_edge_balance`: if each of the four vertex triples sums to `14`,
  then opposite edge sizes are equal (`e01 = e23`, `e02 = e13`, `e03 = e12`).
- `eighth_septic_adj_range`: if `2 * a + o = 14`, `a ≤ 6`, and `o ≤ 6`,
  then `a ∈ {4, 5, 6}`.
- `eighth_septic_census_totals`: checks `7280 + 69888 + 512512 = 589680`,
  `4074 + 21 = 4095`, and `22136 + 50 = 22186`.
- `eighth_septic_consequence_arith`: at `s = 2^24`, verifies
  `14*s + (s - 2) + 35*s / 4 = 95*s / 4 - 2` and
  `64*s - (95*s / 4 - 2) - 1 = 675282945 < 679477248`.
- `eighth_septic_quartic_inv_cancel`: over any field, for nonzero `Q, Qinv`,
  `(-P / Q) * (-Pinv / Qinv) = (P * Pinv) / (Q * Qinv)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Since every triangle determinant uses all `14` roots, the four vertex
sums force opposite edge sizes of a saturated septic quartet to agree. -/
theorem eighth_septic_edge_balance (e01 e02 e03 e12 e13 e23 : ℤ)
    (h0 : e01 + e02 + e03 = 14)
    (h1 : e01 + e12 + e13 = 14)
    (h2 : e02 + e12 + e23 = 14)
    (h3 : e03 + e13 + e23 = 14) :
    e01 = e23 ∧ e02 = e13 ∧ e03 = e12 := by
  omega

/-- With no full seven-site edge (`a ≤ 6`, `o ≤ 6`) and `2 * a + o = 14`, the
adjacent edge size must be `4`, `5`, or `6`. -/
theorem eighth_septic_adj_range (a o : ℕ)
    (hsum : 2 * a + o = 14) (ha : a ≤ 6) (ho : o ≤ 6) :
    a = 4 ∨ a = 5 ∨ a = 6 := by
  omega

/-- Exact totals of the cyclic rotation census and the two reflection-family
censuses on `mu_64`. -/
theorem eighth_septic_census_totals :
    7280 + 69888 + 512512 = 589680 ∧
    4074 + 21 = 4095 ∧
    22136 + 50 = 22186 := by
  norm_num

/-- Arithmetic consequence if an unrestricted septic quartet existed at
`s = 2^24` (`n = 64*s`, `k = 8*s`). -/
theorem eighth_septic_consequence_arith :
    let s : ℕ := 2 ^ 24
    14 * s + (s - 2) + 35 * s / 4 = 95 * s / 4 - 2 ∧
    64 * s - (95 * s / 4 - 2) - 1 = 675282945 ∧
    675282945 < 679477248 := by
  norm_num

/-- Sign cancellation in the product `U(x) * U(1/x)` for the second reflection
family with `U = -P / Q`. -/
theorem eighth_septic_quartic_inv_cancel {K : Type*} [Field K]
    (P Q Pinv Qinv : K) (hQ : Q ≠ 0) (hQinv : Qinv ≠ 0) :
    (-P / Q) * (-Pinv / Qinv) = (P * Pinv) / (Q * Qinv) := by
  field_simp [hQ, hQinv]

end ArkLib.Research.ProximityGap.Frontier
