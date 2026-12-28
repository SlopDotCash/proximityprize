/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# A Ramified Elliptic-Product Cover for Saturated Quarter-Rate

Core algebraic identities and genus/ramification arithmetic from
`quarter-vinberg-cover.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterVinbergCover

/-- Algebraic pullback identity for `E : s^4 = 1 - t^2`: setting
`t = (B - C) / (B + C)` gives `1 - t^2 = 4 * B * C / (B + C)^2`. -/
theorem elliptic_pullback_first (B C : ℚ) (hsum : B + C ≠ 0) :
    1 - ((B - C) / (B + C)) ^ 2 = 4 * B * C / (B + C) ^ 2 := by
  field_simp
  ring

/-- Algebraic pullback identity for `E' : u^4 = y^2 - 1`: setting
`y = (B + C + 2 * A) / (B + C)` gives
`y^2 - 1 = 4 * A * (A + B + C) / (B + C)^2`. -/
theorem elliptic_pullback_second (A B C : ℚ) (hsum : B + C ≠ 0) :
    ((B + C + 2 * A) / (B + C)) ^ 2 - 1 = 4 * A * (A + B + C) / (B + C) ^ 2 := by
  field_simp
  ring

/-- Multiplying the two pullback identities reproduces Vinberg's quartic
surface relation `(s * u)^4 = 16 * A * B * C * (A + B + C) / (B + C)^4`. -/
theorem vinberg_quartic_product (A B C : ℚ) (hsum : B + C ≠ 0) :
    (4 * B * C / (B + C) ^ 2) * (4 * A * (A + B + C) / (B + C) ^ 2) =
      16 * (A * B * C * (A + B + C)) / (B + C) ^ 4 := by
  field_simp
  ring

/-- Degree and ramification arithmetic: with `m = d - h` (`h <= d`) and
`L = 2 * d - h = d + m`, the cross-site count is `2 * L = 2 * (d + m)`. -/
theorem cross_site_count {d h : ℕ} (hh : h ≤ d) :
    let m := d - h
    let L := 2 * d - h
    L = d + m ∧ 2 * L = 2 * (d + m) := by
  dsimp
  omega

/-- Riemann-Hurwitz genus check on the explicit length-16 domain
(`d = 3, m = 1, r = 2`): `g(C_1) = 10 * d + 2 * m + 2 * r - 7 = 29`. -/
theorem length_16_cover_genus :
    10 * (3 : ℕ) + 2 * 1 + 2 * 2 - 7 = 29 := by
  norm_num

/-- Each odd-order zero count satisfies `r <= 2 * m`, so the genus formula
satisfies `g(C_1) <= 10 * d + 6 * m - 7` for `d >= 1`. -/
theorem cover_genus_upper {d m r : ℕ} (hd : 1 ≤ d) (hr : r ≤ 2 * m) :
    10 * d + 2 * m + 2 * r - 7 ≤ 10 * d + 6 * m - 7 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.QuarterVinbergCover
