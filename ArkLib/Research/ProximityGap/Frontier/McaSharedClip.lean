/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # A common degree for graph and division

Local inequalities and the polynomial correction in mca-shared-clip.md.
The geometric argument and interval enumeration remain external.
-/

set_option autoImplicit false
namespace ProximityGap.McaSharedClip

/-- The two ends of a deficit interval control opposite parts of the proof. -/
theorem shared {v w μ l r : ℕ} (hv : v ≤ μ) (hw : μ ≤ v + 2 * w)
    (hl : l ≤ v + 2 * w - μ) (hr : v + 2 * w - μ ≤ r) :
    μ ≤ v + 2 * w - l ∧ v + 2 * w - r ≤ μ ∧ v + 2 * w - μ ≤ 2 * w := by
  omega

/-- Weights one, three, three and five. Differentiating a monomial along the
graph increases this degree by at most two in each nonvanishing branch. -/
theorem shift (s i j r : ℕ) :
    let f := s + 3 * i + 3 * j + 5 * r
    (0 < s → s - 1 + 3 * (i + 1) + 3 * j + 5 * r ≤ f + 2) ∧
    (0 < i → s + 3 * (i - 1) + 3 * (j + 1) + 5 * r ≤ f + 2) ∧
    (0 < j → s + 3 * i + 3 * (j - 1) + 5 * (r + 1) ≤ f + 2) := by
  dsimp
  omega

/-- The three numerator terms have a common increment of at most f - 1. -/
theorem increment {f m s j ds : ℕ}
    (hs : s + 3 ≤ f) (hj : j ≤ f + 4) (hd : ds ≤ s + 2) :
    s + (m + 2) ≤ m + (f - 1) ∧
    (5 ≤ m → j + (m - 5) ≤ m + (f - 1)) ∧
    m + ds ≤ m + (f - 1) := by
  omega

/-- At the two endpoints of each generator the slice inequalities are
linear. Here q is twice the removed width and r is the power of the new jet.
In the erased chamber the last cap is replaced by half the index cap. -/
def chamber (v w a q r : ℤ) (erased : Prop) : Prop :=
  v - r ≥ w - 3 * r + (q - 2 * r) ∧
  0 ≤ q - 2 * r ∧
  q - 2 * r ≤ w - 3 * r ∧
  (¬ erased → q - 2 * r ≤ 2 * (a - 2 * r) ∧ 2 * (a - 2 * r) ≤ w - 3 * r)

theorem slices {v w a q r : ℤ} (hv : w + 2 * a + 2 ≤ v) (hw : 2 * a ≤ w)
    (ha : 4 ≤ a) (hq : 4 ≤ q) (hc : q ≤ 2 * a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    chamber v w a q 0 (w = 2 * a) ∧
    chamber v (w + 1) (a + 1) q r (w = 2 * a) ∧
    chamber (v - 1) (w - 1) a (q - 2) r (w = 2 * a) := by
  unfold chamber
  omega

/-- Integrating the coefficient of the mixed corner volume.
With x = d - 1 - t, the integrand has degrees one through three in x. -/
theorem loss (q b : ℚ) :
    let d := q / 2
    let F := fun x : ℚ =>
      b * (2 * x^4 + (2 + 8 * d) * x^3 + 6 * d * x^2) + 4 * d * (x^4 + x^3)
    2 * (F (d - 1) - F (d - 2)) =
      (8 * q^3 - 45 * q^2 + 76 * q - 32) * b +
      2 * q^4 - 15 * q^3 + 38 * q^2 - 32 * q := by
  dsimp
  ring

/-- The pole calculation for the product of the last three functions. -/
theorem poles {k : ℕ} (hk : 4 ≤ k) :
    (k - 3) + (k - 2) + (k - 1) = 3 * k - 6 ∧ k - 1 < 3 * k - 6 := by
  omega

/-- Final strict comparisons on the supplied worst debits. -/
theorem bounds :
    (244158969438061395822052088 : ℕ) < 244491083234667604160881616 ∧
    (214027654252619031486418205290622379489672 : ℕ) +
      281034686514561249652338946756581782 = 214027935287305546047667857629569136071454 ∧
    2^30 + 1 - 731805350 = (341936475 : ℕ) := by decide

#print axioms shared
#print axioms shift
#print axioms increment
#print axioms slices
#print axioms loss
#print axioms poles
#print axioms bounds

end ProximityGap.McaSharedClip
