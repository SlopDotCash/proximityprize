/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

/-!
# Numerical and algebraic checks for the quartic projection

These checks isolate the degree and genus inequalities, the centered
coefficient invariant, and the four production integer comparisons.
The monodromy argument and the curve point bound are external.
-/

namespace ProximityGap.DeepBatch.Quartic

/-- The centered simple-pole invariant separates conjugates unless the
two parameters coincide or are reciprocal. Denominators are cleared. -/
theorem invariant {F : Type*} [Field F] (x y : F)
    (h : (1+x)^2 * y = (1+y)^2 * x) : x = y ∨ x*y = 1 := by
  have h' : (x-y)*(x*y-1) = 0 := by
    calc
      _ = (1+x)^2 * y - (1+y)^2 * x := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (mul_eq_zero.mp h').imp sub_eq_zero.mp sub_eq_zero.mp

/-- The long pole is more than half of the degree and the zero at the
origin more than a third, even after all possible cancellations. -/
theorem degrees {h r t : ℕ} (hr : r ≤ t) (ht : t < 4*h) :
    h < 5*h-r ∧ 6*h-r = 5*h-r+h ∧ 6*h-r < 2*(5*h-r) ∧
      6*h-r < 3*(6*h-t) := by omega

/-- Tame ramification in the four-sheet-set product gives this input
inequality. Keeping the negative genus contribution avoids losing a
factor in the point bound. -/
theorem genus {D m g : ℕ} (hD : 1 ≤ D) (hm : D ≤ m)
    (h : 2*g + 2*D^4 ≤ 2 + 4*D^3*(2*D-2)) : 2*g ≤ 6*m^4 := by
  have hpos : 1 ≤ D^3 := Nat.one_le_pow 3 D hD
  have he : 4*D^3*(2*D-2) + 8*D^3 = 8*D^4 := by
    calc
      _ = 4*D^3*((2*D-2)+2) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*D)]; ring
  apply le_trans _ (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hm 4))
  omega

def q : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
def root : ℕ := 228988810152649578064853576960394133504

/-- The point-count estimate divided by q^4, compared with the available
bad-label probability after the two projection losses. -/
def certificate (k e L : ℕ) : Prop :=
  let m := 6 * (k / 4)
  let D := (q-1)^2 - 2^128*q*(e+1)
  0 < D ∧ q < root^2 ∧ k ∣ q-1 ∧ 4 ∣ k ∧ m < q ∧
  (2^128*q*L)^3 * (q + 8*m^2 + 2 + 6*m^4*root) < D^3*q

theorem half : certificate 536870912 347262783
    152897994896295316042862945298145660764 := by
  unfold certificate
  decide +kernel

theorem quarter : certificate 268435456 594075856
    153418452727377499823100066641222991503 := by
  unfold certificate
  decide +kernel

theorem eighth : certificate 134217728 756446318
    154005882061731594184717194011971870019 := by
  unfold certificate
  decide +kernel

theorem sixteenth : certificate 67108864 862745373
    153607481441334012659822955558440096177 := by
  unfold certificate
  decide +kernel

#print axioms invariant
#print axioms degrees
#print axioms genus
#print axioms half
#print axioms quarter
#print axioms eighth
#print axioms sixteenth
end ProximityGap.DeepBatch.Quartic
