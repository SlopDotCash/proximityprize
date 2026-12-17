/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The support and volume identities for a sparse separant

The geometric MCA counting argument is written in `pp26-cascade.md`.
This file checks its support implication and volume algebra; it does not
assert an unrestricted MCA theorem or a polynomial root count.
-/

set_option autoImplicit false

namespace ProximityGap.PrizeCascade

/-- In a support capped by `j + 2*l ≤ 2`, every term using the third jet
is linear in it and independent of the second jet. -/
theorem sparse_separant_support (j l : ℕ) (h : j + 2 * l ≤ 2) (hl : 0 < l) :
    l = 1 ∧ j = 0 := by omega

/-- The other terms have second-jet degree at most two. -/
theorem quadratic_free_part (j l : ℕ) (h : j + 2 * l ≤ 2) : j ≤ 2 := by omega

/-- Normalized four-volume of the capped eliminated chart. -/
def chartVolume (a b c : ℚ) : ℚ :=
  12 * (c - 1) * (2*a*b - b^2 - a*c) + 2 * (2*c^3 - 3*c^2 + 2*c - 1)

/-- Expanding the three exact moment integrals gives the chart volume. -/
theorem volume_from_moments (a b c : ℚ) :
    24 * ((a*b - b^2/2) * (c-1) - a * (c*(c-1)/2) +
      (2*c^3-3*c^2+2*c-1)/12) = chartVolume a b c := by
  unfold chartVolume
  ring

/-- The index-six price polynomial holds for all rational height and degree. -/
theorem index_six_volume (h d : ℚ) :
    chartVolume (h-1) (d-1) 4 = 72*h*d-36*d^2-216*h+354 := by
  unfold chartVolume
  ring

/-- Exact production-scale prices at three relevant factor shapes. -/
theorem production_prices :
    (134217728 + 4 : ℕ)^4 * 115806 =
      37581200104995596716031667526275718656 ∧
    (134217728 + 4 : ℕ)^4 * 397470 =
      128986404898991415183333392843797470720 ∧
    (134217728 + 4 : ℕ)^4 * 436818 =
      141755562470545278882817133356585210368 := by norm_num

#print axioms sparse_separant_support
#print axioms quadratic_free_part
#print axioms volume_from_moments
#print axioms index_six_volume
#print axioms production_prices

end ProximityGap.PrizeCascade
