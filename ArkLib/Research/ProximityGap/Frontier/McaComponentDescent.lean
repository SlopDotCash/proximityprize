/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic

/-! # Paying for proper cuts instead of the length of a separant chain

The geometry constructing the cover, its degrees and the interpolation
surpluses are external inputs. This file checks the dimension induction
and the four final budget comparisons in mca-component-descent.md.
-/
set_option autoImplicit false

namespace ProximityGap.McaComponentDescent

/-- Regular contribution per unit degree in dimension s, scaled by A squared. -/
def stage (A U s : ℕ) := U ^ s * A ^ (2 - s)

/-- A cover of m selected labels, of total degree d and dimension at most s.
The numerator of the cost per dimension is U and its denominator is A.
Terminal scalar factors have already been removed. -/
inductive Cover (A U : ℕ) : ℕ → ℕ → ℕ → Prop where
  | regular {s d m} (pay : m * A ^ 2 ≤ d * stage A U s) : Cover A U s d m
  | union {s d e m n} (left : Cover A U s d m) (right : Cover A U s e n) :
      Cover A U s (d + e) (m + n)
  | cut {s d e m n} (regularPay : m * A ^ 2 ≤ d * stage A U (s + 1))
      (degree : e ≤ d) (rest : Cover A U s e n) : Cover A U (s + 1) d (m + n)

/-- One regular contribution for each dimension down to zero. -/
def charge (A U : ℕ) : ℕ → ℕ
  | 0 => stage A U 0
  | s + 1 => stage A U (s + 1) + charge A U s

private theorem stage_le (A U s : ℕ) : stage A U s ≤ charge A U s := by
  cases s with
  | zero => exact Nat.le_refl _
  | succ s => exact Nat.le_add_right _ _

/-- A proper hyperplane cut reduces dimension without increasing degree. -/
theorem payment {A U s d m : ℕ} (h : Cover A U s d m) :
    m * A ^ 2 ≤ d * charge A U s := by
  induction h with
  | regular pay => exact Nat.le_trans pay (Nat.mul_le_mul_left _ (stage_le ..))
  | union _ _ hl hr =>
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add hl hr
  | cut pay degree _ ih =>
    rw [Nat.add_mul, charge, Nat.mul_add]
    exact Nat.add_le_add pay (Nat.le_trans ih (Nat.mul_le_mul_right _ degree))

/-- A surface costs at most d times the geometric sum through degree two. -/
theorem surface {A U d m : ℕ} (h : Cover A U 2 d m) :
    m * A ^ 2 ≤ d * (U ^ 2 + (U * A + A ^ 2)) := by
  have h' := payment h
  change m * A ^ 2 ≤ d * (U ^ 2 * A ^ 0 + (U ^ 1 * A ^ 1 + U ^ 0 * A ^ 2)) at h'
  simpa only [Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.one_mul] using h'

/-- Compare the cleared rational charge to the 128-bit budget of the BLS field.
C and S are the regular graph coefficient and singular surface degree.
R and J are the residual surface degree and the primary scalar height. -/
def fits (den A h v w C S R J : ℕ) : Bool :=
  let n := 2 ^ 30
  let k := n / den
  let p := 52435875175126190479447740508185965837690552500527637822603658699938581184513
  let U := 2 * k * n
  let q := w + 1
  let first := 3 * q * (h * (2 * v - q) - v ^ 2) + q ^ 3
  let constantOrder := 2 * h * v - v ^ 2
  let regular := C * k * (k - 1) * (k - 2)
  let total := (regular + 4 * h + J) * A ^ 2 + (S + first + R) * (U ^ 2 + (U * A + A ^ 2))
    + constantOrder * (U * A + A ^ 2)
  decide (total ≤ (p / 2 ^ 128) * A ^ 2)

/-- Exact numerical comparisons, with mixed volumes supplied by the integer verifier. -/
theorem four_rates :
    fits 2 732831885 18742 297 97 995796411286 257192897413 41167459273664 309967 = true ∧
    fits 4 489139875 35153 461 160 7966366129456 2029548596699 1115412288629855 1553174 = true ∧
    fits 8 327012200 75241 754 240 63728009351812 16136623736972
      10904996171281458 2673616 = true ∧
    fits 16 219642612 160610 1254 360 509631367535415 128528278810837
      159105368079287949 11370029 = true := by
  decide +kernel

#print axioms payment
#print axioms surface
#print axioms four_rates

end ProximityGap.McaComponentDescent
