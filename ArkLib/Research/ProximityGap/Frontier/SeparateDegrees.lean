/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Numerical certificates for separate degree bounds

Check the residual multipliers, the contact allowance and the combined
budget. The source moments, rank bounds and maximal losses are inputs.
Their derivation and the geometric counts are in separate-degrees.md.
-/

namespace ProximityGap.SeparateDegrees

open TelescopingQuotient

def linear (n k A cost : Nat) (entry : Nat × Nat) : Bool :=
  let (w, d) := entry
  let D := max 1 (d - 1)
  let W := w - 3
  decide (4 ≤ w ∧ 1 ≤ d ∧ k * (d + 1) < bls ∧
    4 * D * W ^ 3 ≤ 6 * cost ∧
    (w < 7 ∨ A * (d * W ^ 4 + 4 * w * D * W ^ 3) ≤ 24 * n * cost))

def general (cost : Nat) (entry : Nat × Nat × Option Nat) : Bool :=
  let (w, d, step) := entry
  let W := w - 3
  decide (8 ≤ w ∧ 2 ≤ d) &&
    match step with
    | none =>
      decide (d * (2 * w + 1) * W ^ 4 + 4 * w * (w + 1) * (d - 1) * W ^ 3 ≤ 120 * cost)
    | some b =>
      let j := 10 * d + b * w
      let e := max 10 (j - 10 - 3 * b)
      let M := 10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) * (10 + 4 * b) * (10 + 5 * b)
      decide (10 + 5 * b < bls ∧ j * (j + b) * e ^ 4 ≤ M * cost)

/-- Check the common part of the quotient calculation and the new chart costs. -/
def check (den A m W v l b L r s Waux vaux Raux jets moment loss cost : Nat)
    (one : List (Nat × Nat)) (many : List (Nat × Nat × Option Nat)) : Bool :=
  let n := 2 ^ 30
  fits den A m W v l b L r s Waux vaux Raux jets moment loss cost [] &&
    one.all (linear n (n / den) A cost) && many.all (general cost)

theorem rate_2 :
    check 2 724705370 2330 1601 3110 39 47 1681425800869
      17703153093236396 19008615892886839420589917
      5600 10809 30012308740359890520 14276410660637254
      93393041345509766102 2123491135220435489 296
      [(4, 19), (5, 16), (6, 12), (7, 6)]
      [] = true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    check 4 476530125 2330 2202 4102 44 46 1101272824914
      52750564278261367 56640487105235453174387670
      7520 14262 81533578597531764936 60278984198127579
      522024179520439771687 10198258437189028339 791
      [(4, 23), (5, 21), (6, 18), (7, 14), (8, 9), (9, 2)]
      [(8, 4, some 5)] = true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    check 8 313905045 2850 3249 6585 60 52 883951493696
      335658704321552491 360410789420403170576798562
      9040 18836 142648691290829949421 158584604202747981
      1789314396347286706728 27372441778996284883 2420
      [(4, 31), (5, 29), (6, 26), (7, 23), (8, 19), (9, 14), (10, 7)]
      [(8, 7, none)] = true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    check 16 207880380 2850 3734 8714 55 60 584828520867
      546480556776579697 586779029815952220043669782
      10600 25006 251495808217397092255 415404435047012375
      6104172269771094201604 79205116654594863538 7031
      [(4, 39), (5, 36), (6, 33), (7, 30), (8, 26), (9, 20), (10, 13), (11, 4)]
      [(8, 16, none), (9, 9, none)] = true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.SeparateDegrees
