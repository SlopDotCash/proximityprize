/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Small-height functions on the two orbits of quartic poles (`quarter-list-orbit-units.md`)

Standalone Mathlib-only formalization of the exceptional-set accounting bound, the
involution-invariant quotient coordinate `v = D1 / D2`, the height bounds (including
`h(W) < 9 n`), and the `w = 1 / v` Riccati pole-order transformation from
`docs/research/proximity-gap/quarter-list-orbit-units.md`:

1. **`orbit_exceptional_set_bound`:** reserving `1` zero of `I_0` and `5` orders of
   `Res(A, B)` at each of the `n - m0` order-three sites yields `badSites <= 7 m0 + 12 l` and
   `|E| <= 1 + 7 m0 + 12 l` from `deg I_0 <= n + 2 l`, `deg Res <= 5 n + 9 l`, `deg B_4 <= l`.
2. **`orbit_quotient_involution_invariant`:** over any field `K`, for the two harmonic orbit
   quadratics `D_j(Y) = Y^2 - a_j Y + q` (`q != 0`, `Y != 0`), proves `v = D_1 / D_2` is
   invariant under the shifted involution `Y |-> q / Y`, verifies
   `1 - v(Y) = (a_1 - a_2) Y / D_2(Y)`, and verifies the exact clean-site value of
   `W = (D_1(t) / D_2(t))^2` at `t^2 = q` equals `(2 q - a_1 t)^2 / (2 q - a_2 t)^2`.
3. **`orbit_height_bounds`:** proves `h(v_f) <= |E|`, `h(v_f') <= 2 h(v_f) + |E| <= 3 |E|`,
   and `2 (4 (3 d + l) + 4 d + l) = 32 d + 10 l < 9 n` for `d = n / 4`, `0 <= l <= n / 1000`,
   `n > 0`.
4. **`orbit_riccati_inf_chart`:** verifies that for
   `dv = c_{-1} / v + c_0 + c_1 v + c_2 v^2 + c_3 v^3` and `w = 1 / v` (`v != 0`), the induced
   derivative `-dv / v^2` equals `-c_3 / w - c_2 - c_1 w - c_0 w^2 - c_{-1} w^3`, exhibiting
   the allowed simple pole at `w = 0` (`v = infinity`).

This file does NOT formalize Hensel lifting, Riemann-Hurwitz ramification counts, the
nonarchimedean Gauss-norm height lemma, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterListOrbitUnits

/-! ### 1. Exceptional-set accounting `|E| <= 1 + 7 m0 + 12 l` -/

theorem orbit_exceptional_set_bound (n m0 l degI degR degB4 : ℕ)
    (hm0 : m0 ≤ n) (hI : degI ≤ n + 2 * l) (hR : degR ≤ 5 * n + 9 * l) (hB : degB4 ≤ l) :
    let remI := degI - (n - m0)
    let remR := degR - 5 * (n - m0)
    m0 + remI + remR + degB4 ≤ 7 * m0 + 12 * l ∧
    1 + (m0 + remI + remR + degB4) ≤ 1 + 7 * m0 + 12 * l := by
  omega

/-! ### 2. Involution invariance of `v = D1 / D2` and `1 - v` numerator -/

theorem orbit_quotient_involution_invariant {K : Type*} [Field K]
    (a1 a2 q Y t : K) (hq : q ≠ 0) (hY : Y ≠ 0)
    (hD2 : Y ^ 2 - a2 * Y + q ≠ 0) (ht2 : t ^ 2 = q) :
    let D1 := fun z : K => z ^ 2 - a1 * z + q
    let D2 := fun z : K => z ^ 2 - a2 * z + q
    D1 (q / Y) / D2 (q / Y) = D1 Y / D2 Y ∧
    1 - D1 Y / D2 Y = (a1 - a2) * Y / D2 Y ∧
    (D1 t / D2 t) ^ 2 = (2 * q - a1 * t) ^ 2 / (2 * q - a2 * t) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (q / Y) ^ 2 - a1 * (q / Y) + q = (q / Y ^ 2) * (Y ^ 2 - a1 * Y + q) := by
      field_simp [hY]; ring
    have h2 : (q / Y) ^ 2 - a2 * (q / Y) + q = (q / Y ^ 2) * (Y ^ 2 - a2 * Y + q) := by
      field_simp [hY]; ring
    rw [h1, h2]
    have hfac : q / Y ^ 2 ≠ 0 := div_ne_zero hq (pow_ne_zero 2 hY)
    exact mul_div_mul_left _ _ hfac
  · rw [one_sub_div hD2]; congr 1; ring
  · have h1 : t ^ 2 - a1 * t + q = 2 * q - a1 * t := by rw [ht2]; ring
    have h2 : t ^ 2 - a2 * t + q = 2 * q - a2 * t := by rw [ht2]; ring
    rw [h1, h2, div_pow]

/-! ### 3. Height bounds and `h(W) < 9 n` -/

theorem orbit_height_bounds (n d l E hvf hdvf hW : ℚ)
    (hn : 0 < n) (hd : d = n / 4) (hl : l ≤ n / 1000)
    (hv : hvf ≤ E) (hdv : hdvf ≤ 2 * hvf + E)
    (hW_le : hW ≤ 2 * (4 * (3 * d + l) + 4 * d + l)) :
    hdvf ≤ 3 * E ∧
    2 * (4 * (3 * d + l) + 4 * d + l) = 32 * d + 10 * l ∧
    hW < 9 * n := by
  refine ⟨by linarith, by ring, ?_⟩
  rw [hd] at hW_le
  linarith

/-! ### 4. Riccati derivative at `v = infinity` (`w = 1 / v`) -/

theorem orbit_riccati_inf_chart {K : Type*} [Field K]
    (cm1 c0 c1 c2 c3 v : K) (hv : v ≠ 0) :
    let dv := cm1 / v + c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3
    let w := 1 / v
    (-dv) / v ^ 2 = -c3 / w - c2 - c1 * w - c0 * w ^ 2 - cm1 * w ^ 3 := by
  dsimp only
  field_simp [hv]
  ring

end ArkLib.Research.ProximityGap.Frontier.QuarterListOrbitUnits
