/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing joint path profiles of two reciprocal pole values

The statements below isolate the metric estimates for packing
the profiles and counting all patterns over each of them.
-/
set_option autoImplicit false
namespace ProximityGap.McaProfileConcentration

/-- Sum and difference coordinates give the right distance on
the odd coset, even if just one component separates two masks. -/
theorem oddPair (a b : ℤ) :
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  ring

/-- Eliminate the label on a sibling block. The input bound uses
the two child costs and the squared norm of the pair itself. -/
theorem elimination (x t a : ℝ) (ha : 1 ≤ a) :
    (1 + a) * (2 * x ^ 2 + 2 * a * (t - x) ^ 2) =
        2 * ((1 + a) * x - a * t) ^ 2 + 2 * a * t ^ 2 ∧
    1 ≤ 2 * a / (1 + a) := by
  refine ⟨by ring, ?_⟩
  apply (le_div_iff₀ (by linarith : 0 < 1 + a)).2
  linarith

/-- The variance bound in a ball of squared radius 63 allows
at most 64 centers of pairwise squared distance at least 128. -/
theorem ball {n : ℕ} (h : 128 * (n * (n - 1)) ≤ 2 * n * (63 * n)) :
    n ≤ 64 := by
  by_contra! hn
  have he : n * (n - 1) + n = n * n := by
    conv => lhs; rhs; rw [← Nat.mul_one n]
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  nlinarith [Nat.mul_le_mul_left n hn]

/-- In a shell with radius at most R and squared thickness one,
a cap centered on a vector of squared length R² - 63 fits into
a ball of squared radius 63. The inequality for the inner
product is multiplied by R to avoid dividing. -/
theorem cap {R r z : ℝ} (hr : 0 ≤ r) (big : 0 < R)
    (thin : R ^ 2 ≤ r ^ 2 + 1) (outer : r ≤ R)
    (angle : r * (R ^ 2 - 63) ≤ z * R) :
    r ^ 2 + (R ^ 2 - 63) - 2 * z ≤ 63 := by
  have h : 0 ≤ r * R - R ^ 2 + 126 := by
    nlinarith [mul_le_mul_of_nonneg_left outer hr]
  apply (mul_le_mul_iff_right₀ big).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr outer) h]

/-- Two distinct profiles cannot both fit in the small ball. -/
theorem unique {a b c : ℝ} (lo : 135 < a + b - 2*c)
    (ha : a ≤ 33) (hb : b ≤ 33) (sq : 0 ≤ a + b + 2*c) : False := by
  linarith

/-- Once one profile has squared norm at most 16 every other
profile has squared norm strictly greater than 58. -/
theorem gap {a b c : ℝ} (lo : 135 < a + b - 2*c)
    (ha : a ≤ 16) (pos : 0 ≤ b) (cs : c ^ 2 ≤ a*b) : 58 < b := by
  by_contra! hb
  have aux : c < -61 / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ha pos, sq_nonneg (c + 61/2)]

/-- The concentration argument forces a small center before
any Fourier correction is used. -/
theorem center {main rest : ℕ}
    (enough : 45070250839999607028026368682919429 ≤ main + rest)
    (tail : rest ≤ 2 ^ 105) : 2 ^ 115 < main := by
  omega

/-- After the character correction, neither of the two competing
profile bounds can support the required family. -/
theorem dominant {main rest raw : ℕ}
    (enough : 45070250839999607028026368682919429 ≤ main + rest)
    (tail : rest ≤ 2 ^ 94)
    (characters : 512 * main ≤ raw + 2 ^ 69 * 3 * 2163685631571) :
    6942 * 2 ^ 118 < 100 * raw ∧
    22024503564981021590000057315939037344 < raw ∧
    209 * 10 ^ 35 < raw := by
  omega

end ProximityGap.McaProfileConcentration

#print axioms ProximityGap.McaProfileConcentration.oddPair
#print axioms ProximityGap.McaProfileConcentration.elimination
#print axioms ProximityGap.McaProfileConcentration.ball
#print axioms ProximityGap.McaProfileConcentration.cap
#print axioms ProximityGap.McaProfileConcentration.unique
#print axioms ProximityGap.McaProfileConcentration.gap
#print axioms ProximityGap.McaProfileConcentration.center
#print axioms ProximityGap.McaProfileConcentration.dominant
