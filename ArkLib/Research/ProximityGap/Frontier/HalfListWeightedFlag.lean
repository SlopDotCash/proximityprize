/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

/-!
# Arithmetic of a changed fourth-order weighted flag

The self-contained Python counter `flag_count_722349.py` computes the
source and shifted dimensions. This file kernel-checks their strict numerical
comparison. It does not formalize the local rank formula, the cofactor geometry,
or the complete 68-case list argument.
-/
set_option autoImplicit false

namespace ProximityGap.HalfListWeightedFlag

def marks : Nat := 722349000
def degreeBound : Nat := 536870911
def spacing : Nat := marks - degreeBound + 4
def surplus : Nat := 303901795820047929688722107003695225628221829975
def shiftedMass : Nat := 1638403104819956339658435611309266833429
def cofactorCap : Nat := 58371222312133416806634654957253427200
def remaining : Nat := 146759943553630590310599705471681762236

/-- Slope 19/55 and the source support meet the required integer guards. -/
theorem support_guards :
    19 * degreeBound ≤ 55 * spacing ∧
    4 * 3600500 ≤ 19248400 ∧ 19248400 ≤ 34971700 ∧
    3 * 34971700 ≤ 122377500 ∧ 34971700 < degreeBound + 1 - 2600 ∧
    26000000 * 2^30 + 5 < 2^126 ∧
    6 * marks ≥ 2^30 ∧ 10 * (marks - degreeBound - 1) ≥ 2^30 := by
  decide +kernel

/-- The recomputed numerical mass comparison, independent of a geometric interpretation. -/
theorem comparison :
    spacing * shiftedMass < surplus ∧ cofactorCap < remaining ∧
    (surplus + shiftedMass - 1) / shiftedMass - spacing = 8492 := by
  decide +kernel

/-- Any geometric instantiation giving the contrary dimension inequality is excluded. -/
theorem excluded (h : surplus ≤ spacing * shiftedMass) : False := by
  exact (Nat.not_le_of_gt comparison.1) h

/-- A contributing triangular row has bounded total degree under this weighted flag. -/
theorem active_total_degree {b x t h m : Nat} (ht : t = b + x)
    (hg : 3*t + 2*x ≤ h) (hb : b < m) : 5*t ≤ h + 2*(m-1) := by
  omega

/-- All locally active total degrees have the full required coefficient height. -/
theorem saturation :
    (122377500 + 2*(26000000-1))/5 = 34875499 ∧
    degreeBound * 34875499 + 26000000 ≤ 26000000 * marks ∧
    26000000 * marks - degreeBound * 34875499 - 26000000 = 57433054290411 := by
  decide +kernel

/-- Endpoint conversion only; this does not assert list safety. -/
theorem endpoint : 2^30 - marks + 1 = 351392825 ∧ 351391825 + 1000 = 351392825 := by
  decide +kernel

#print axioms support_guards
#print axioms comparison
#print axioms excluded
#print axioms endpoint
#print axioms active_total_degree
#print axioms saturation

end ProximityGap.HalfListWeightedFlag
