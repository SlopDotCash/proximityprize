/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The interval grade on a quadratic separant graph

Support restrictions and exact arithmetic for `pp26-sixteenth.md`.
These declarations do not assert a geometric degree or MCA theorem.
The volume integration, Hilbert differences, interpolation comparisons,
and application to the bad-label count are written arguments in that note.
-/

set_option autoImplicit false
namespace ProximityGap.QuadraticIntervalGraph

/-- Every monomial at index seven and last degree at most two has
interval degree at most four. -/
theorem intervalGrade {i j l : ℕ} (hi : i + 2*j + 3*l ≤ 7) (hl : l ≤ 2) :
    j + 2*l ≤ 4 := by omega

/-- A monomial attaining the quadratic last degree has interval degree
exactly four; the leading coefficient is independent of the second jet. -/
theorem leadingQuadraticSupport {i j : ℕ} (hi : i + 2*j + 3*2 ≤ 7) :
    j = 0 ∧ i ≤ 1 ∧ j + 2*2 = 4 := by omega

/-- Two strict regular factors cannot occur below the eight-D cutoff. -/
theorem twoFactorMinimum {D a b δ : ℕ}
    (ha : 4*D+3 ≤ a) (hb : 4*D+3 ≤ b) (hδ : a+b ≤ δ) :
    8*D+6 ≤ δ := by omega

/-- The reduced singleton interval overlaps the full-excess interval
when D is a multiple of three. -/
theorem singletonJoin (t : ℕ) : 8*(3*t) ≤ 4*(3*t)+3*(4*(3*t)/3)+2 := by omega

/-- A factor of index eight leaves insufficient index for a second
regular factor in a product of index at most ten. -/
theorem noEarlierPeel {a b : ℕ} (ha : 8 ≤ a) (hb : 3 ≤ b) :
    ¬ a+b ≤ 10 := by omega

/-- 120 times the real volume in the chamber H>V>W and W/2<U<2W/3.
This definition alone does not identify a lattice count with a volume. -/
def intervalVolume (H V W U : ℚ) : ℚ :=
  (360*(2*H*V-V^2)*W^3-330*H*W^4+85*W^5)/216 -
  (40*(V*H-V^2/2-H*W/3+W^2/18)*(W-3*U/2)^3 -
    10*(H-W/3)*(W-3*U/2)^4+2*(W-3*U/2)^5)/3

/-- The volume specializes to a polynomial in the scalar height. -/
theorem volumeAtGraph (h : ℚ) :
    intervalVolume (h-1) 19 5 3 = (110930*h-1289817)/16 := by
  unfold intervalVolume
  ring

/-- Exact multipliers obtained by the written directional-derivative
calculation, for jet degree twenty. -/
def intervalMultiplier (h : ℚ) : ℚ := (129659*h-1503327)/8

def oldMultiplier (h : ℚ) : ℚ := (1175420*h-13626485)/72

/-- The new multiplier's gain is positive on the entire reserved interval. -/
theorem multiplierGain (h : ℚ) :
    oldMultiplier h - intervalMultiplier h = (8489*h-96542)/72 := by
  unfold oldMultiplier intervalMultiplier
  ring

theorem multiplierImproves {h : ℚ} (hh : 430 ≤ h) :
    intervalMultiplier h < oldMultiplier h := by
  have e := multiplierGain h
  nlinarith

/-- The maximal new direct bill in the reserved quadratic branch. -/
theorem graphBill :
    (67108865 : ℚ)^4 * intervalMultiplier 453 =
      145100874013449871486414581548037515625 := by
  norm_num [intervalMultiplier]

/-- Every final alternative in the exact probe fits the same BLS budget. -/
theorem finalBudgets :
    (152866754658587535781528642051319550569 : ℕ) ≤
      154095187621958656428822154526901524485 ∧
    (153395653144604792475284555775524151986 : ℕ) ≤
      154095187621958656428822154526901524485 ∧
    (151277194615163468859475205998925084903 : ℕ) ≤
      154095187621958656428822154526901524485 := by decide

/-- The old direct price fails in the new reserved branch. -/
theorem oldBillExceedsBudget :
    (154095187621958656428822154526901524485 : ℕ) <
      154451739965105942433904938291075913922 := by decide

theorem budgetAndErrors :
    (52435875175126190479447740508185965837690552500527637822603658699938581184513 : ℕ)
        / 2^128 = 154095187621958656428822154526901524485 ∧
    (2^30 : ℕ)-213760000 = 859981824 ∧
    (859981824 : ℕ)-859957824 = 24000 ∧
    (154095187621958656428822154526901524485 : ℕ) -
      153395653144604792475284555775524151986 =
      699534477353863953537598751377372499 := by decide

#print axioms intervalGrade
#print axioms leadingQuadraticSupport
#print axioms twoFactorMinimum
#print axioms singletonJoin
#print axioms noEarlierPeel
#print axioms volumeAtGraph
#print axioms multiplierGain
#print axioms multiplierImproves
#print axioms graphBill
#print axioms finalBudgets
#print axioms oldBillExceedsBudget
#print axioms budgetAndErrors

end ProximityGap.QuadraticIntervalGraph
