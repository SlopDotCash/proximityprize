/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith

/-! # Scalar fibres and a filtration by the other projection

Arithmetic consequences of the surface inequalities in mca-surface-rows.md.
The resolution, Euler jumps and estimates on the moving divisors are inputs.
-/

namespace ProximityGap.McaSurfaceRows

/-- Telescope the moving-part lower bounds for the ramification square.
S sums the intersections of moving parts, h sums the drops in dimension. -/
theorem moving {R H J d N S h last first : ℕ}
    (square : 2 * S + 2 * J + 2 * H + first ≤ R + last)
    (clifford : 2 * h ≤ S + N * d)
    (endcap : last + d ≤ 2 * J)
    (height : N * d ≤ 2 * H)
    (beginning : N * d ≤ first + d) :
    4 * h ≤ R := by
  omega

/-- Total cost of the selected components from the Euler bound.
All signed Euler characteristics have been moved into V. -/
theorem charge {V h R cost : ℕ}
    (sections : V ≤ h)
    (square : 4 * h ≤ R)
    (euler : cost + R ≤ 12 * V) :
    cost ≤ 8 * h := by
  omega

/-- Counting all layers includes the sections which are themselves
fixed components at high twists. -/
theorem layers {M good b J N h cost : ℕ}
    (levels : 0 < N)
    (bad : M ≤ good + b)
    (disc : 2 * J ≤ b)
    (dimension : h ≤ N * J)
    (fixed : N * good + 2 * h ≤ cost + 2 * (N * J))
    (total : cost ≤ 8 * h) :
    M ≤ 5 * b := by
  have hg : good ≤ 8 * J := by
    apply Nat.le_of_mul_le_mul_left _ levels
    nlinarith only [fixed, total, dimension]
  omega

/-- Combine the three estimates on the moving system on a surface.
The parameters first and last refer to intersection with different
rulings of the first and last movable parts. -/
theorem varying {M good b J N h V cost R H d S last first : ℕ}
    (levels : 0 < N) (bad : M ≤ good + b) (disc : 2 * J ≤ b)
    (dimension : h ≤ N * J)
    (fixed : N * good + 2 * h ≤ cost + 2 * (N * J))
    (sections : V ≤ h) (euler : cost + R ≤ 12 * V)
    (square : 2 * S + 2 * J + 2 * H + first ≤ R + last)
    (clifford : 2 * h ≤ S + N * d)
    (endcap : last + d ≤ 2 * J) (height : N * d ≤ 2 * H)
    (beginning : N * d ≤ first + d) :
    M ≤ 5 * b :=
  layers levels bad disc dimension fixed
    (charge sections (moving square clifford endcap height beginning) euler)

#print axioms moving
#print axioms charge
#print axioms layers
#print axioms varying

end ProximityGap.McaSurfaceRows
