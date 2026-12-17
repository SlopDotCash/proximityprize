/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Projective directions of pairs at three exceptional labels

A line in the projective plane cuts the reciprocal evaluations in at
most five directions. These are the algebraic and counting steps of the
argument. The parametrization and core multiplicity theorem are separate.
-/

set_option autoImplicit false
namespace ProximityGap.ListThreeDefects
open Finset

/-- A formal identity after clearing denominators forces the leading
coefficient of the interpolant to divide its constant term. -/
theorem forced_divisor {R : Type*} [CommRing R] (H T W A M : R)
    (coprime : IsCoprime H W) (eq : (T - A * H) * W = H * T * M) :
    H ∣ T := by
  apply coprime.dvd_of_dvd_mul_right
  refine ⟨T * M + A * W, ?_⟩
  linear_combination eq

variable {K : Type*} [Field K]

/-- A line on which the third coordinate varies cannot be a component.
These are the coefficients after removing the constant term of the check
and cancelling the parameter. The third residue w is nonzero. -/
theorem affine_obstruction (h k t u A r w : K) (nh : h ≠ 0) (nt : t ≠ 0)
    (na : A ≠ 0) (nr : r ≠ 0) (nw : w ≠ 0) (moves : k ≠ 0 ∨ u ≠ 0)
    (c0 : (t - A * h) * r = h * t * w)
    (c1 : (u - A * k) * r = (h * u + k * t) * w)
    (c2 : k * u * w = 0) : False := by
  rcases mul_eq_zero.mp ((mul_eq_zero.mp c2).resolve_right nw) with hz | hz
  · have nu := moves.resolve_left (not_not.mpr hz)
    have impossible : A * h * r * u = 0 := by
      rw [hz] at c1
      linear_combination t * c1 - u * c0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero na nh) nr) nu impossible
  · have nk := moves.resolve_right (not_not.mpr hz)
    have impossible : t * r * k = 0 := by
      rw [hz] at c1
      linear_combination k * c0 - h * c1
    exact mul_ne_zero (mul_ne_zero nt nr) nk impossible

/-- The coefficients of the two varying interpolation values in the
leading and constant terms cannot vanish simultaneously. -/
theorem interpolation_moves (a b c x y : K) (ne : a ≠ b) (nc : c ≠ 0)
    (nx : x ≠ 0) : x + y ≠ 0 ∨ b * c * x + a * c * y ≠ 0 := by
  by_contra! h
  have bad : (a - b) * c * x = 0 := by
    linear_combination a * c * h.1 - h.2
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) nc) nx bad

/-- Counting ordered independent triples supplies a linear bound at
consecutive integral degrees 10 and 11. -/
theorem triple_cost (d e : ℕ) (ordered : d * (d - 1) * (d - 5) ≤ e) :
    210 * d ≤ 1650 + e := by
  by_cases lo : d < 6
  · omega
  have one : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  have five : (d : ℤ) - 5 = ((d - 5 : ℕ) : ℤ) := by omega
  have count : (d : ℤ) * (d - 1) * (d - 5) ≤ e := by
    rw [one, five]
    exact_mod_cast ordered
  have sign : 0 ≤ ((d : ℤ) - 10) * (d - 11) := by
    rcases le_or_gt d 10 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have step := mul_nonneg sign (show 0 ≤ (d : ℤ) + 15 by omega)
  have final : 210 * (d : ℤ) ≤ 1650 + e := by linarith
  omega

/-- Each set with three changed labels has 435 choices of a clean pair. -/
theorem core_charge {ι : Type*} (cores : Finset ι) (d e : ι → ℕ) (m : ℕ)
    (cover : 435 * m = ∑ i ∈ cores, d i)
    (bound : ∀ i ∈ cores, d i * (d i - 1) * (d i - 5) ≤ e i) :
    91350 * m ≤ 1650 * cores.card + ∑ i ∈ cores, e i := by
  have h := sum_le_sum fun i hi => triple_cost (d i) (e i) (bound i hi)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← cover] at h
  omega

#print axioms forced_divisor
#print axioms affine_obstruction
#print axioms interpolation_moves
#print axioms triple_cost
#print axioms core_charge
end ProximityGap.ListThreeDefects
