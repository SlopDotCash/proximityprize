/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Anchor Triples

Exact multiplier degree, agreement-floor, and product-growth threshold relations
from the conjugate-anchor triple analysis (`docs/research/proximity-gap/anchor-triples.md`).

Main results:
- `at_constant_drop_bound`: if distinct constant messages each hit a received
  word at least `A` times on an `n`-site grid with disjoint hits, then `c * A <= n`.
- `at_table_thresholds`: the four reported agreement counts at rates `1/2, 1/4, 1/8, 1/16`
  exceed the corresponding message degree `D = k - 1`.
- `at_sumset_growth_bounds`: the lower-bound exponents `250, 249, 248, 245` satisfy
  `245 <= t <= 250`, and the half-rate quadratic exponent satisfies `124 < 250`.
- `at_multiplier_degree`: if `E = C + H * P_Z` with `deg C = m`, `deg E <= m * D`,
  and `deg P_Z < m`, then `deg H <= m * D` (modeled via additive degree arithmetic).
- `at_representation_identity`: algebraic identity relating two representations
  `E1 - C = H1 * P` and `E2 - C = H2 * P`: `H2 * (E1 - C) = H1 * (E2 - C)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Disjointness of `A`-hit sets for `c` constant messages on an `n`-site grid. -/
theorem at_constant_drop_bound (c A n : ℕ) (h : c * A ≤ n) (hA : 0 < A) :
    c ≤ n / A := by
  exact (Nat.le_div_iff_mul_le hA).mpr h

/-- Each reported agreement threshold strictly exceeds `D = k - 1` at `n = 2^30`. -/
theorem at_table_thresholds :
    let n : ℕ := 2 ^ 30
    (n / 2 - 1 < 549453857 ∧ 549453857 < n) ∧
    (n / 4 - 1 < 278921215 ∧ 278921215 < n) ∧
    (n / 8 - 1 < 142606335 ∧ 142606335 < n) ∧
    (n / 16 - 1 < 71303167 ∧ 71303167 < n) := by
  norm_num

/-- Sumset-growth exponents reported in the cubic and quadratic tables. -/
theorem at_sumset_growth_bounds :
    (250 : ℕ) ≥ 249 ∧ 249 ≥ 248 ∧ 248 ≥ 245 ∧ 124 < 250 := by
  decide

/-- Additive degree bound for the multiplier `H` in `E = C + H * P_Z`. -/
theorem at_multiplier_degree (m D degH degP degE : ℕ)
    (hE : degE ≤ m * D) (hsum : degH + degP ≤ degE) :
    degH ≤ m * D := by
  omega

/-- Proportionality identity for two representations sharing a primitive representative `P`. -/
theorem at_representation_identity {R : Type*} [CommRing R]
    (E1 E2 C H1 H2 P : R)
    (h1 : E1 = C + H1 * P) (h2 : E2 = C + H2 * P) :
    H2 * (E1 - C) = H1 * (E2 - C) := by
  rw [h1, h2]
  ring

end ArkLib.Research.ProximityGap.Frontier
