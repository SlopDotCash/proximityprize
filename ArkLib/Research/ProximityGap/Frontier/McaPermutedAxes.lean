/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Identifying a common path profile after an unknown permutation

A family of signed changes has a bounded number of contributions
of each sign at every coordinate. A short path cannot have the same
nonzero change on every member of a sufficiently large family.
-/
set_option autoImplicit false
namespace ProximityGap.McaPermutedAxes
open Finset

/-- The path need not have a known location. Every subset of at
most seven coordinates works. -/
theorem path {I J : Type*} (rows : Finset I) (cols : Finset J)
    (a : I → J → ℤ) (z : ℤ)
    (many : 15 ≤ rows.card) (short : cols.card ≤ 7)
    (same : ∀ i ∈ rows, ∑ j ∈ cols, a i j = z)
    (sparse : ∀ j ∈ cols, -2 ≤ ∑ i ∈ rows, a i j ∧ ∑ i ∈ rows, a i j ≤ 2) :
    z = 0 := by
  have lo : ∑ _j ∈ cols, (-2 : ℤ) ≤ ∑ j ∈ cols, ∑ i ∈ rows, a i j :=
    sum_le_sum fun j hj => (sparse j hj).1
  have hi : ∑ j ∈ cols, ∑ i ∈ rows, a i j ≤ ∑ _j ∈ cols, (2 : ℤ) :=
    sum_le_sum fun j hj => (sparse j hj).2
  have eq : ∑ j ∈ cols, ∑ i ∈ rows, a i j = ∑ _i ∈ rows, z := by
    rw [sum_comm]
    exact sum_congr rfl same
  rw [eq] at lo hi
  simp only [sum_const, nsmul_eq_mul] at lo hi
  have hc : (cols.card : ℤ) ≤ 7 := by omega
  have hr : 15 ≤ (rows.card : ℤ) := by omega
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega)
      (show 0 ≤ (rows.card : ℤ) by omega)
    omega
  · exact hz
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
      (show 0 ≤ (rows.card : ℤ) by omega)
    omega

/-- A folded odd-leaf pair profile cannot vanish on a change of
nonzero total size. -/
theorem folded {I J : Type*} (s : Finset I) (axis : Finset J) (a : J → ℤ)
    (left right : I → J)
    (partition : ∑ j ∈ axis, a j = ∑ i ∈ s, (a (left i) + a (right i)))
    (weight : ∑ j ∈ axis, a j = 4)
    (zero : ∀ i ∈ s, a (left i) + a (right i) = 0) : False := by
  rw [partition, sum_eq_zero zero] at weight
  omega

/-- Scaling by 512, the f=118 configurations alone force the
presence of at least 24 of the 28 short changes. -/
theorem attendance {seen count : ℕ} (distinct : seen ≤ 28)
    (need : 23075968430079798798349500765654747648 ≤ count)
    (mass : count + (28 - seen) * 2 ^ 118 ≤
      24389499542759580471798606018578635008 + 511 * 2 ^ 68 * 2 ^ 37) :
    24 ≤ seen := by
  omega

/-- The count at 16 can be ruled out by one physical marginal.
The error is charged separately on each of the two sides. -/
theorem marginal {ordinary double : ℕ}
    (need : 23075968430079798798349500765654747648 ≤ ordinary + double)
    (physical : ordinary + 2804768695654970231140425493180963456 ≤
      23313226162131716706493202051994301248 + 511 * 2 ^ 68 * 2 ^ 37)
    (abstractBound : double ≤ 2416643920833153498347570942356414592 +
       511 * 2 ^ 68 * 2 ^ 37) : False := by
  omega

end ProximityGap.McaPermutedAxes

#print axioms ProximityGap.McaPermutedAxes.path
#print axioms ProximityGap.McaPermutedAxes.folded
#print axioms ProximityGap.McaPermutedAxes.attendance
#print axioms ProximityGap.McaPermutedAxes.marginal
