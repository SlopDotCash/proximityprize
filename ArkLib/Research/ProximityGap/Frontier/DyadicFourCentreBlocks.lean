/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Four Antipodal Centers and a Finite-Field Obstruction

Exact combinatorial and counting inequalities from
`dyadic-four-centre-blocks.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.DyadicFourCentreBlocks

/-- On `ZMod N`, if `v` is antiperiodic under `N / 2` and antireflected about
two centers `x, y`, then `v` is periodic under `2 * (y - x)`. -/
theorem double_antireflection_periodic {N : ℕ} (v : ZMod N → ℤ) (x y : ZMod N)
    (hx : ∀ j, v j = -v (2 * x - j))
    (hy : ∀ j, v j = -v (2 * y - j)) :
    ∀ j, v (j + 2 * (y - x)) = v j := by
  intro j
  have h1 := hy (2 * x - j)
  have h2 := hx j
  have harg : 2 * y - (2 * x - j) = j + 2 * (y - x) := by ring
  rw [harg] at h1
  linarith

/-- For the order-128 ellipsoid check, the squared radius of the cube
`[-8, 8]^31` is `31 * 8^2 = 1984`, and for the order-64 quotient the energy
bound is `62 * 32^2 = 63488`. -/
theorem ellipsoid_radius_constants :
    31 * (8 : ℕ) ^ 2 = 1984 ∧ 62 * (32 : ℕ) ^ 2 = 63488 := by
  norm_num

/-- In the reflection-pair counting construction at `n = 1024, s = 2` and
`n = 2^30, s = 2^21`, the available pair count is `M = n / (4 * s) - 2 = 126`,
and `2 * s * d` gives degree bounds `180` and `188743680` at `d = 45`. -/
theorem antipodal_pair_degree_bounds :
    1024 / (4 * (2 : ℕ)) - 2 = 126 ∧
      2 * (2 : ℕ) * 45 = 180 ∧
      (2 : ℕ) ^ 30 / (4 * 2 ^ 21) - 2 = 126 ∧
      2 * (2 : ℕ) ^ 21 * 45 = 188743680 := by
  norm_num

/-- The degree bound `188743680` is strictly below the first half-rate
successor pencil degree `2^28 - 1 = 268435455`. -/
theorem degree_below_successor_pencil :
    (188743680 : ℕ) < 2 ^ 28 - 1 := by
  norm_num

/-- At `n = 2^30, s = 2`, the available coset pair count is
`n / (4 * s) - 2 = 134217726`, with degree bounds `24` (`d = 6`) and
`28` (`d = 7`). -/
theorem small_s_degree_bounds :
    (2 : ℕ) ^ 30 / (4 * 2) - 2 = 134217726 ∧
      2 * (2 : ℕ) * 6 = 24 ∧
      2 * (2 : ℕ) * 7 = 28 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.DyadicFourCentreBlocks
