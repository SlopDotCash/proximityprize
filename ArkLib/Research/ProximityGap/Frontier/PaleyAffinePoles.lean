/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine tests in an inverted chart

Conjugate the map z ↦ l z + s by x ↦ 1 / (x - r). In the chart where
the projective matrix has nonzero trace, its projective class and slope
determine r, with just the identity exception.
-/

namespace ProximityGap.PaleyAffinePoles

variable {F : Type*} [Field F]

def a (r s : F) : F := 1 + r * s
def b (r l s : F) : F := r * (l - 1 - r * s)
def d (r l s : F) : F := l - r * s

/-- The bottom left matrix entry is s. -/
theorem pullback (r l s x y : F) :
    (x - r) * (s * (y - r) + l) - (y - r) =
      x * (s * y + d r l s) - (a r s * y + b r l s) := by
  unfold a b d
  ring

theorem invariants (r l s : F) :
    a r s * d r l s - b r l s * s = l ∧ a r s + d r l s = 1 + l := by
  unfold a b d
  constructor <;> ring

theorem fixed (r l s x : F) :
    x * (s * x + d r l s) - (a r s * x + b r l s) =
      (x - r) * (s * (x - r) + l - 1) := by
  unfold a b d
  ring

/-- Equality of projective matrices with a fixed slope other than -1.
The excluded case l = 1, s = 0 gives the identity at every pole. -/
theorem recover (r u l s t e : F) (hl : 1 + l ≠ 0) (hne : l ≠ 1 ∨ s ≠ 0)
    (ha : a r s = e * a u t) (hb : b r l s = e * b u l t)
    (hc : s = e * t) (hd : d r l s = e * d u l t) :
    r = u ∧ s = t := by
  have he : e = 1 := by
    apply mul_right_cancel₀ hl
    rw [one_mul]
    linear_combination -ha - hd + (invariants r l s).2 - e * (invariants u l t).2
  subst e
  rw [one_mul] at ha hb hc
  subst t
  refine ⟨?_, rfl⟩
  by_cases hs : s = 0
  · have h := hne.resolve_right (not_not.mpr hs)
    unfold b at hb
    rw [hs, mul_zero, mul_zero, sub_zero] at hb
    exact mul_right_cancel₀ (sub_ne_zero.mpr h) hb
  · exact mul_right_cancel₀ hs (add_left_cancel ha)

/-- For nonzero trace, normalize the bottom row to (1,-w) and the top
left entry to v. The determinant equation gives a monic quadratic in w
for each finite prescribed image x of z. -/
theorem imageEquation (q v w c z x : F) (h : (v - w) ^ 2 = q * (-v * w - c))
    (hx : x * (z - w) = v * z + c) :
    w ^ 2 + (q * (v - x) - 2 * v) * w + (v ^ 2 + q * (x - v) * z) = 0 := by
  linear_combination h + q * hx

theorem discriminant (q v z x : F) :
    (q * (v - x) - 2 * v) ^ 2 - 4 * (v ^ 2 + q * (x - v) * z) =
      q * (x - v) * (q * (x - v) + 4 * (v - z)) := by
  ring

#print axioms pullback
#print axioms invariants
#print axioms fixed
#print axioms recover
#print axioms imageEquation
#print axioms discriminant

end ProximityGap.PaleyAffinePoles
