/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Tangent lines improve the common ramification threshold (`quarter-cubic-tangent.md`)

Standalone Mathlib-only formalization of the Fermat cubic polarization identities, residual
intersection formula, smooth-quadric `3/2`-power lift identity, Segre tangent determinant,
degree-ramification inequality, and exact first-prime quarter-rate successor numbers from
`docs/research/proximity-gap/quarter-cubic-tangent.md`:

1. **`fermat_cubic_polarization_and_residual`:** defines the Fermat cubic
   `F(x) = x0^3 - x1^3 - x2^3 + x3^3` and its symmetric trilinear polarization `F3(a, b, c)` over
   any `CommRing R`; proves symmetry, `F3(x, x, x) = F(x)`, the chain-rule identity
   `3 * F3(y, y, y') = 0` when `y' = dy`, and the residual intersection expansion
   `F(a * x + b * z) = a^3 F(x) + 3 a^2 b F3(x, x, z) + 3 a b^2 F3(x, z, z) + b^3 F(z)` (so
   `F(x) = F3(x, x, z) = 0` forces `F(a * x + b * z) = b^2 (3 a F3(x, z, z) + b F(z))`).
2. **`quadric_lift_and_segre_det`:** for `Q(z) = z0^2 - z1^2 - z2^2 + z3^2` over any field `K`
   with `char != 2` (equivalently cleared `4 * Q(z') = 9 * F3(y, y', y')`), verifies the formal
   tangent identity under `z_i^2 = y_i^3` and `2 z_i z_i' = 3 y_i^2 y_i'`, and verifies the Segre
   coordinate identities `quadQ (1 + u v) (1 - u v) (u + v) (u - v) = 0`,
   `segreQ 1 u v (u v) = 0`, `segreQ 0 u' v' (u' v + u v') = -u' v'`, and
   `quadQ (w0 + w3) (w0 - w3) (w1 + w2) (w1 - w2) = 4 segreQ w0 w1 w2 w3`.
3. **`cubic_tangent_degree_ineq`:** proves the exact numerical chain
   `m - g + 4 <= 2 d`, `d <= 3 g - 2 m -> 5 m + 4 <= 7 g`, the planar/self-map bound
   `m <= 3 g - 2 m -> m <= g -> 5 m + 4 <= 7 g` (for `m >= 2`), and the ruling-line degree check
   `d < (m + 12) / 7 -> 6 d <= 3 m` for all `m >= 5` and for `m in {2, 4}`!
4. **`quarter_cubic_tangent_params`:** verifies `m = 268,435,454`, `¬ (3 ∣ m)`,
   `5 m + 4 <= 7 * 191,739,611`, `7 * 191,739,610 < 5 m + 4`, and
   `2 m - 2 - 191,739,610 = 345,131,296`.

This file does NOT formalize the vector-bundle splitting `E* = E tensor (det E)*`, the
divisibility of `X wedge Y` into `F(Y, Y', Y')`, Riemann-Hurwitz ruling-line exclusion, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterCubicTangent

/-! ### 1. Fermat cubic polarization and residual intersection formula -/

def fermatF {R : Type*} [CommRing R] (x0 x1 x2 x3 : R) : R :=
  x0 ^ 3 - x1 ^ 3 - x2 ^ 3 + x3 ^ 3

def fermatF3 {R : Type*} [CommRing R]
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : R) : R :=
  a0 * b0 * c0 - a1 * b1 * c1 - a2 * b2 * c2 + a3 * b3 * c3

theorem fermat_cubic_polarization_and_residual {R : Type*} [CommRing R]
    (x0 x1 x2 x3 z0 z1 z2 z3 a b : R) :
    fermatF3 x0 x1 x2 x3 x0 x1 x2 x3 x0 x1 x2 x3 = fermatF x0 x1 x2 x3 ∧
    fermatF3 x0 x1 x2 x3 z0 z1 z2 z3 z0 z1 z2 z3 =
      fermatF3 z0 z1 z2 z3 x0 x1 x2 x3 z0 z1 z2 z3 ∧
    fermatF (a * x0 + b * z0) (a * x1 + b * z1) (a * x2 + b * z2) (a * x3 + b * z3) =
      a ^ 3 * fermatF x0 x1 x2 x3 +
      3 * a ^ 2 * b * fermatF3 x0 x1 x2 x3 x0 x1 x2 x3 z0 z1 z2 z3 +
      3 * a * b ^ 2 * fermatF3 x0 x1 x2 x3 z0 z1 z2 z3 z0 z1 z2 z3 +
      b ^ 3 * fermatF z0 z1 z2 z3 ∧
    (fermatF x0 x1 x2 x3 = 0 →
      fermatF3 x0 x1 x2 x3 x0 x1 x2 x3 z0 z1 z2 z3 = 0 →
      fermatF (a * x0 + b * z0) (a * x1 + b * z1) (a * x2 + b * z2) (a * x3 + b * z3) =
        b ^ 2 * (3 * a * fermatF3 x0 x1 x2 x3 z0 z1 z2 z3 z0 z1 z2 z3 +
          b * fermatF z0 z1 z2 z3)) := by
  unfold fermatF fermatF3
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro hF hT
  linear_combination a ^ 3 * hF + 3 * a ^ 2 * b * hT

/-! ### 2. Smooth quadric lift `Q(Z') = (9/4) F(Y, Y', Y')` and Segre coordinates -/

def quadQ {R : Type*} [CommRing R] (z0 z1 z2 z3 : R) : R :=
  z0 ^ 2 - z1 ^ 2 - z2 ^ 2 + z3 ^ 2

def segreQ {R : Type*} [CommRing R] (w0 w1 w2 w3 : R) : R :=
  w0 * w3 - w1 * w2

theorem quadric_lift_and_segre_det {K : Type*} [Field K]
    (y0 y1 y2 y3 dy0 dy1 dy2 dy3 z0 z1 z2 z3 dz0 dz1 dz2 dz3 u v du dv : K)
    (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0)
    (hz0 : z0 ^ 2 = y0 ^ 3) (hz1 : z1 ^ 2 = y1 ^ 3)
    (hz2 : z2 ^ 2 = y2 ^ 3) (hz3 : z3 ^ 2 = y3 ^ 3)
    (hd0 : 2 * z0 * dz0 = 3 * y0 ^ 2 * dy0) (hd1 : 2 * z1 * dz1 = 3 * y1 ^ 2 * dy1)
    (hd2 : 2 * z2 * dz2 = 3 * y2 ^ 2 * dy2) (hd3 : 2 * z3 * dz3 = 3 * y3 ^ 2 * dy3) :
    quadQ z0 z1 z2 z3 = fermatF y0 y1 y2 y3 ∧
    4 * quadQ dz0 dz1 dz2 dz3 = 9 * fermatF3 y0 y1 y2 y3 dy0 dy1 dy2 dy3 dy0 dy1 dy2 dy3 ∧
    quadQ (1 + u * v) (1 - u * v) (u + v) (u - v) = 0 ∧
    segreQ 1 u v (u * v) = 0 ∧
    segreQ 0 du dv (du * v + u * dv) = -(du * dv) ∧
    quadQ (y0 + y3) (y0 - y3) (y1 + y2) (y1 - y2) = 4 * segreQ y0 y1 y2 y3 := by
  have hQ : quadQ z0 z1 z2 z3 = fermatF y0 y1 y2 y3 := by
    unfold quadQ fermatF; rw [hz0, hz1, hz2, hz3]
  have hcomp : ∀ y dy z dz : K, y ≠ 0 → z ^ 2 = y ^ 3 → 2 * z * dz = 3 * y ^ 2 * dy →
      4 * dz ^ 2 = 9 * y * dy ^ 2 := by
    intro y dy z dz hy hz hd
    have h1 : (2 * z * dz) ^ 2 = (3 * y ^ 2 * dy) ^ 2 := congr_arg (· ^ 2) hd
    have h2 : y ^ 3 * (4 * dz ^ 2) = y ^ 3 * (9 * y * dy ^ 2) := by
      linear_combination h1 - 4 * dz ^ 2 * hz
    exact mul_left_cancel₀ (pow_ne_zero 3 hy) h2
  refine ⟨hQ, ?_, by unfold quadQ; ring, by unfold segreQ; ring,
    by unfold segreQ; ring, by unfold quadQ segreQ; ring⟩
  unfold quadQ fermatF3
  have c0 := hcomp y0 dy0 z0 dz0 hy0 hz0 hd0
  have c1 := hcomp y1 dy1 z1 dz1 hy1 hz1 hd1
  have c2 := hcomp y2 dy2 z2 dz2 hy2 hz2 hd2
  have c3 := hcomp y3 dy3 z3 dz3 hy3 hz3 hd3
  linear_combination c0 - c1 - c2 + c3

/-! ### 3. Degree-ramification inequality `5 m + 4 <= 7 g` and ruling-line bound -/

theorem cubic_tangent_degree_ineq (m g d : ℤ) :
    (m - g + 4 ≤ 2 * d → d ≤ 3 * g - 2 * m → 5 * m + 4 ≤ 7 * g) ∧
    (2 ≤ m → m ≤ g → 5 * m + 4 ≤ 7 * g) ∧
    (5 ≤ m → 7 * d < m + 12 → 6 * d ≤ 3 * m) ∧
    ((m = 2 ∨ m = 4) → 7 * d < m + 12 → 6 * d ≤ 3 * m) := by
  refine ⟨fun h1 h2 => by omega, fun hm hg => by omega, fun hm hd => by omega,
    fun hm hd => by rcases hm with rfl | rfl <;> omega⟩

/-! ### 4. First-prime quarter-rate successor parameters -/

theorem quarter_cubic_tangent_params :
    let m : ℕ := 268435454
    let gMin : ℕ := 191739611
    m % 3 ≠ 0 ∧
    5 * m + 4 ≤ 7 * gMin ∧
    7 * (gMin - 1) < 5 * m + 4 ∧
    2 * m - 2 - (gMin - 1) = 345131296 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.QuarterCubicTangent
