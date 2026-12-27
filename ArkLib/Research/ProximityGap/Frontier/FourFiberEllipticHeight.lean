/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A prescribed Mordell-Weil height for a punctured four-head list (`four-fiber-elliptic-height.md`)

Standalone Mathlib-only formalization of the elliptic duplication formula identity, the
2-torsion translation identity `(Z(P + T_{ei}) - ei) * (Z(P) - ei) = (ei - ej) * (ei - ek)`,
the height primitivity exclusion (`m / 2 < k ^ 2 * q` for `m ≥ 1`, `k ≥ 2`), and the three shape
counts from `docs/research/proximity-gap/four-fiber-elliptic-height.md`:

1. **`duplication_z_identity`:** over any field `K`, for `D F R : K` with `2 ≠ 0`, `D ≠ 0`,
   `F ≠ 0`, `F ≠ 1`, `F ≠ R`, verifies the x-coordinate duplication formula for
   `Y^2 = Z * (Z - D) * (Z - D * R)` at `Z = D * F`:
   `f' ^ 2 / (4 * y2) - 2 * Z + (D + D * R) = D * (F ^ 2 - R) ^ 2 / (4 * F * (F - 1) * (F - R))`,
   where `f' = 3 * Z^2 - 2 * (D + D * R) * Z + D^2 * R` and `y2 = Z * (Z - D) * (Z - D * R)`.
2. **`two_torsion_translation_identity`:** over any field `K`, for `e1 e2 e3 z : K` with
   `z ≠ e1`, setting `s2 = (z - e2) * (z - e3) / (z - e1)` and `z' = s2 + e2 + e3 - z`, proves
   `(z' - e1) * (z - e1) = (e1 - e2) * (e1 - e3)`.
3. **`height_primitivity_bound`:** for `m k : ℕ` with `1 ≤ m`, `2 ≤ k`, and `q : ℚ` with
   `(2 * m - 1 : ℚ) ≤ 4 * q`, proves `(m : ℚ) / 2 < (k : ℚ) ^ 2 * q` (so `P = k * Q + T` is
   impossible since `h(P) = m / 2`).
4. **`elliptic_shape_fiber_counts`:** for `h : ℕ` with `3 ≤ h`, setting `n = 4 * h`, verifies:
   - complete: `N = n - 6`, `m = 2 * h - 3`, `N = 2 * m`, `m / 2 = h - 3/2`, `(n - 8) + 2 = n - 6`;
   - missing-edge / triple: `N = n - 4`, `m = 2 * h - 2`, `N = 2 * m`, `m / 2 = h - 1`,
     `(n - 5) + 1 = n - 4`.

This file does NOT formalize minimal Weierstrass/Neron models, Shioda's height pairing theorem,
the 2-primary torsion injection into `I_0^*`, or
`scripts/probes/probe_four_fiber_quadratic_characters.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FourFiberEllipticHeight

/-! ### 1. Duplication formula `Z(2P)` on `Y^2 = Z(Z - D)(Z - DR)` -/

theorem duplication_z_identity {K : Type*} [Field K] (D F R : K)
    (h2 : (2 : K) ≠ 0) (hD : D ≠ 0) (hF0 : F ≠ 0) (hF1 : F ≠ 1) (hFR : F ≠ R) :
    let Z : K := D * F
    let f' : K := 3 * Z ^ 2 - 2 * (D + D * R) * Z + D ^ 2 * R
    let y2 : K := Z * (Z - D) * (Z - D * R)
    f' ^ 2 / (4 * y2) - 2 * Z + (D + D * R) =
      D * (F ^ 2 - R) ^ 2 / (4 * F * (F - 1) * (F - R)) := by
  dsimp only
  have h1 : F - 1 ≠ 0 := sub_ne_zero.mpr hF1
  have hR : F - R ≠ 0 := sub_ne_zero.mpr hFR
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hden : 4 * (D * F * (D * F - D) * (D * F - D * R)) ≠ 0 := by
    have hfac : D * F * (D * F - D) * (D * F - D * R) =
        D ^ 3 * F * (F - 1) * (F - R) := by ring
    rw [hfac]
    exact mul_ne_zero h4 (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hD) hF0) h1) hR)
  have hden2 : 4 * F * (F - 1) * (F - R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hF0) h1) hR
  field_simp [hden, hden2, hD, hF0, h1, hR, h4]
  ring

/-! ### 2. 2-torsion translation formula -/

theorem two_torsion_translation_identity {K : Type*} [Field K] (e1 e2 e3 z : K)
    (hz : z ≠ e1) :
    let s2 : K := (z - e2) * (z - e3) / (z - e1)
    let z' : K := s2 + e2 + e3 - z
    (z' - e1) * (z - e1) = (e1 - e2) * (e1 - e3) := by
  dsimp only
  have hne : z - e1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hne]
  ring

/-! ### 3. Height primitivity exclusion for `k ≥ 2` -/

theorem height_primitivity_bound (m k : ℕ) (q : ℚ)
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hq : (2 * (m : ℚ) - 1) ≤ 4 * q) :
    (m : ℚ) / 2 < (k : ℚ) ^ 2 * q := by
  have hmq : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hkq : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk2 : (4 : ℚ) ≤ (k : ℚ) ^ 2 := by nlinarith
  have hqpos : 0 < q := by linarith
  have hstep : 4 * q ≤ (k : ℚ) ^ 2 * q := mul_le_mul_of_nonneg_right hk2 hqpos.le
  linarith

/-! ### 4. Shape degree and height identities for `n = 4h` (`h ≥ 3`) -/

theorem elliptic_shape_fiber_counts (h : ℕ) (hh : 3 ≤ h) :
    let n : ℕ := 4 * h
    (n - 6 = 2 * (2 * h - 3) ∧ ((2 * h - 3 : ℕ) : ℚ) / 2 = (h : ℚ) - 3 / 2 ∧
      (n - 8) + 2 = n - 6) ∧
    (n - 4 = 2 * (2 * h - 2) ∧ ((2 * h - 2 : ℕ) : ℚ) / 2 = (h : ℚ) - 1 ∧
      (n - 5) + 1 = n - 4) := by
  dsimp only
  have hc1 : ((2 * h - 3 : ℕ) : ℚ) = 2 * (h : ℚ) - 3 := by
    have : (2 * h - 3 : ℕ) + 3 = 2 * h := by omega
    have hq : ((2 * h - 3 : ℕ) : ℚ) + 3 = 2 * (h : ℚ) := by exact_mod_cast this
    linarith
  have hc2 : ((2 * h - 2 : ℕ) : ℚ) = 2 * (h : ℚ) - 2 := by
    have : (2 * h - 2 : ℕ) + 2 = 2 * h := by omega
    have hq : ((2 * h - 2 : ℕ) : ℚ) + 2 = 2 * (h : ℚ) := by exact_mod_cast this
    linarith
  exact ⟨⟨by omega, by rw [hc1]; ring, by omega⟩, ⟨by omega, by rw [hc2]; ring, by omega⟩⟩

end ArkLib.Research.ProximityGap.Frontier.FourFiberEllipticHeight
