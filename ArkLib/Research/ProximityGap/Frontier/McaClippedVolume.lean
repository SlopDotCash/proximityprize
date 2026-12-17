/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring

/-! # A clipped order-two contact bound

Arithmetic for the replacement basis, the rank summation and integration
on a chamber. The correspondence with polynomial spaces, the chambers,
and the geometric charges are in mca-clipped-volume.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaClippedVolume

/-- Gain in output weight with d usable zeroth jets, i first jets, e free
units of index and f remaining slots for the second derivative. -/
def gain (d i e f : ℕ) : ℕ :=
  min (2 * min d e) (min (min d e + f) (e + i))

/-- The three replacements can realize the desired gain within all four caps. -/
theorem feasible (d i e f : ℕ) :
    ∃ a b c : ℕ, a + b + c ≤ d ∧ a ≤ i ∧ a + 2 * b + c ≤ e ∧
      a + b ≤ f ∧ 2 * a + 2 * b + c = gain d i e f := by
  suffices ∀ q g : ℕ, q ≤ d → q ≤ e → g ≤ 2 * q → g ≤ q + f → g ≤ e + i →
      ∃ a b c : ℕ, a + b + c ≤ d ∧ a ≤ i ∧ a + 2 * b + c ≤ e ∧
        a + b ≤ f ∧ 2 * a + 2 * b + c = g by
    apply this (min d e) (gain d i e f) <;> (try unfold gain) <;> omega
  intro q g hqd hqe hg hf hi
  -- Use exactly g - q double gains, with enough conics to respect the index cap.
  refine ⟨g - e, (g - q) - (g - e), g - 2 * (g - q), ?_⟩
  omega

/-- The saving at each level of the unclipped sum is a rectangle. -/
theorem rectangle {m U i s f z : ℕ} (hi : i ≤ U) :
    z ≤ gain s i (U - i) f ∧ z + s ≤ m ↔
      z ≤ U ∧ max ((z + 1)/2) (z - f) ≤ s ∧
      i + max ((z + 1)/2) (z - f) ≤ U ∧ z + s ≤ m := by
  unfold gain
  omega

/-- Translate to the positive unit cube on an exponent quadruple.
Here coordinates are scaled by a common denominator for the offsets. -/
theorem cube {c s i j H V W L F b u v x y : ℕ}
    (hc : c + s + i + j ≤ H) (ht : s + i + j ≤ V) (hw : i + 2 * j ≤ W)
    (hl : j ≤ L) (hf : s + 3 * i + 3 * j ≤ F)
    (h₁ : u ≤ b) (h₂ : v ≤ b) (h₃ : x ≤ b) (h₄ : y ≤ b) :
    (c + u) + (s + v) + (i + x) + (j + y) ≤ H + 4 * b ∧
    (s + v) + (i + x) + (j + y) ≤ V + 3 * b ∧
    (i + x) + 2 * (j + y) ≤ W + 3 * b ∧ j + y ≤ L + b ∧
    (s + v) + 3 * (i + x) + 3 * (j + y) ≤ F + 7 * b := by
  omega

/-- After clearing denominators, the three-point rule integrates any cubic.
The right hand side is twelve times the increment of a primitive. -/
theorem cubic (a b c d l r : ℚ) :
    let f := fun x : ℚ => a * x^3 + b * x^2 + c * x + d
    2 * (r - l) * (f l + 4 * f ((l + r)/2) + f r) =
      3 * a * (r^4 - l^4) + 4 * b * (r^3 - l^3) + 6 * c * (r^2 - l^2) + 12 * d * (r - l) := by
  dsimp
  ring

/-- Final strict comparisons for the supplied first and last round costs. -/
theorem charges :
    (179811961337271966943623845 : ℕ) < 179823051110402843005741152 ∧
    (214950333503536946784153151235630309548226 : ℕ) <
      214950421856084861504272233730146105012498 ∧
    2^30 + 1 - 731806506 = (341935319 : ℕ) := by decide

#print axioms feasible
#print axioms rectangle
#print axioms cube
#print axioms cubic
#print axioms charges

end ProximityGap.McaClippedVolume
