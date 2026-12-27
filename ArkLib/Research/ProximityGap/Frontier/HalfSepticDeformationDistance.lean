/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Sharp distance from the first-prime half-rate septic construction
(`half-septic-deformation-distance.md`)

Standalone Mathlib-only formalization of the block-size indicator inequality, the complete
four-head safety chain through `201,326,593` broken sites, the deformation degree/fiber bounds,
the broken-site derivative identity, and the exact `n = 2^30` parameters from
`docs/research/proximity-gap/half-septic-deformation-distance.md`
(`scripts/probes/probe_half_septic_deformation_distance.py`):

1. **`block_size_indicator_le`:** for `m <= 4`, verifies the exact values `3, 1, 0, 0, 1` of
   `m * (m - 1) / 2 - 2 * m + 3` and proves
   `(if m = 4 then 1 else 0) + 3 * (if m = 0 then 1 else 0) <= m * (m - 1) / 2 - 2 * m + 3`.
2. **`deformation_four_head_safety_ineq`:** over `ℤ`, from `n = 16 s`, `3 h >= z + 1`,
   `z + 3 h <= 6 (8 s - 2) - 2 E + 3 n`, `E <= 3 n - l + z - 2 h`, `E >= 4 (n - e - 1)`, and
   `l >= 3 s + 2`, proves all four intermediate inequalities in the doc chain and concludes
   `146 s - 3 <= 32 e`.
3. **`deformation_degree_and_fiber_bounds`:** for `1 <= s`, proves
   `b <= 2 s + 1 → 8 s - 2 + b <= 10 s - 1`,
   `2 s + 2 <= b → (8 s - 2 + b) - 10 s <= b - 2 s - 2`, and `b + s - (b - 2 s - 2) = 3 s + 2`
   (for `b >= 2 s + 2`).
4. **`broken_site_deriv_identity`:** over any commutative ring `R`, given
   `f = 0`, `g = 0`, `L_D = 0`, and `A = -q * B`, verifies the product-rule evaluation
   `A' * f + B' * g + s * x^(s-1) * (A * f' + B * g') = L_D' * u + L_D * u'` collapses to
   `L_D' * u = s * x^(s-1) * B * (g' - q * f')`.
5. **`septic_deformation_params`:** verifies `s = 2^26`, `n = 16 s = 2^30`,
   `8 s - 2 = 536,870,910`, `2 s + 2 = 134,217,730`, `3 s + 1 = 201,326,593`,
   `32 * 306,184,191 < 146 s - 3 <= 32 * 306,184,192`, `12 * 2 + 2 + 2 = 28` quotient equations,
   and the small-length examples `2 * (64 / 16) + 2 = 10` and `2 * (256 / 16) + 2 = 34`.

This file does NOT formalize the 28-equation row reduction over the named prime, the existence
of the degree-ten solution `G`, the noncollinearity triangle determinants at exponent 7, the
short-core repair lemma, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HalfSepticDeformationDistance

/-! ### 1. Block-size indicator inequality for `m in {0, 1, 2, 3, 4}` -/

theorem block_size_indicator_le (m : ℕ) (hm : m ≤ 4) :
    let val : ℤ := (m * (m - 1) / 2 : ℕ) - 2 * (m : ℤ) + 3
    (m = 0 → val = 3) ∧
    (m = 1 → val = 1) ∧
    (m = 2 → val = 0) ∧
    (m = 3 → val = 0) ∧
    (m = 4 → val = 1) ∧
    (if m = 4 then (1 : ℤ) else 0) + 3 * (if m = 0 then (1 : ℤ) else 0) ≤ val := by
  interval_cases m <;> decide

/-! ### 2. Four-head safety inequality chain -/

theorem deformation_four_head_safety_ineq (s n l E h z e : ℤ)
    (hn : n = 16 * s)
    (h1 : z + 1 ≤ 3 * h)
    (h2 : z + 3 * h ≤ 6 * (8 * s - 2) - 2 * E + 3 * n)
    (h3 : E ≤ 3 * n - l + z - 2 * h)
    (h4 : 4 * (n - e - 1) ≤ E)
    (hl : 3 * s + 2 ≤ l) :
    6 * l ≤ 18 * n - 6 * E + 6 * z - 12 * h ∧
    18 * n - 6 * E + 6 * z - 12 * h ≤ 18 * n - 6 * E + z + 3 * h - 5 ∧
    18 * n - 6 * E + z + 3 * h - 5 ≤ 21 * n + 6 * (8 * s - 2) - 8 * E - 5 ∧
    21 * n + 6 * (8 * s - 2) - 8 * E - 5 ≤ 32 * e - 8 * n + 15 ∧
    146 * s - 3 ≤ 32 * e := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 3. Deformation degree and fiber-count bounds -/

theorem deformation_degree_and_fiber_bounds (s b : ℕ) (hs : 1 ≤ s) :
    (b ≤ 2 * s + 1 → 8 * s - 2 + b ≤ 10 * s - 1) ∧
    (2 * s + 2 ≤ b → (8 * s - 2 + b : ℤ) - 10 * s ≤ (b : ℤ) - 2 * s - 2) ∧
    (2 * s + 2 ≤ b → (b : ℤ) + s - ((b : ℤ) - 2 * s - 2) = 3 * s + 2) := by
  refine ⟨fun h => by omega, fun h => by omega, fun h => by ring⟩

/-! ### 4. Broken-site product-rule derivative identity -/

theorem broken_site_deriv_identity {R : Type*} [CommRing R]
    (s : ℕ) (x A A' B B' f f' g g' q L L' u u' : R)
    (hf : f = 0) (hg : g = 0) (hL : L = 0) (hA : A = -q * B)
    (hdiff : A' * f + B' * g + (s : R) * x ^ (s - 1) * (A * f' + B * g') =
      L' * u + L * u') :
    L' * u = (s : R) * x ^ (s - 1) * B * (g' - q * f') := by
  subst hf hg hL hA
  linear_combination -hdiff

/-! ### 5. Exact first-prime half-rate septic deformation parameters -/

theorem septic_deformation_params :
    let s : ℕ := 2 ^ 26
    let n : ℕ := 16 * s
    n = 2 ^ 30 ∧
    s = 67108864 ∧
    8 * s - 2 = 536870910 ∧
    2 * s + 2 = 134217730 ∧
    3 * s + 1 = 201326593 ∧
    32 * 306184191 < 146 * s - 3 ∧
    146 * s - 3 ≤ 32 * 306184192 ∧
    12 * 2 + 2 * 1 + 1 * 2 = 28 ∧
    2 * (64 / 16) + 2 = 10 ∧
    2 * (256 / 16) + 2 = 34 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.HalfSepticDeformationDistance
