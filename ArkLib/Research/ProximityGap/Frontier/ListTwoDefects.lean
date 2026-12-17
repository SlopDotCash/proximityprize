/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Recovering a locator from two exceptional labels

The product of a selector may vary. After fixing a core product, a
completion gives one linear equation. Equal slopes force a quadratic
equation in the product of the two new labels. Two different slopes
determine the reciprocal core evaluation at the first exceptional label.
-/

set_option autoImplicit false
namespace ProximityGap.ListTwoDefects
open Finset

variable {K : Type*} [Field K]

/-- The slope of the equation relates a pair product to a pair evaluation. -/
theorem slope (a b x y r : K) (eq : (a - x) * (a - y) = r * ((b - x) * (b - y))) :
    (a - b * r) * ((b - x) * (b - y)) = (a - b) * (x * y - a * b) := by
  linear_combination b * eq

/-- A single slope restricts the possible products to a quadratic. -/
theorem quadratic (a b t r q u v : K) (ab : a ≠ b)
    (line : (a - b * r) * q = (a - b) * (t - a * b))
    (check : (t - u) * q = t * v) :
    (t - u) * (t - a * b) = t * ((a - b * r) * v / (a - b)) := by
  rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr ab)]
  linear_combination (a - b * r) * check - (t - u) * line

/-- Three roots of the same monic quadratic include a repeated root. -/
theorem three_roots (u w v x y z : K)
    (hx : (x - u) * (x - w) = x * v)
    (hy : (y - u) * (y - w) = y * v)
    (hz : (z - u) * (z - w) = z * v) :
    x = y ∨ x = z ∨ y = z := by
  have e : (x - y) * (x - z) * (y - z) = 0 := by
    linear_combination (y - z) * hx + (z - x) * hy + (x - y) * hz
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using e

/-- The pair sum is also determined unless the product is exceptional. -/
theorem sum_unique (a b r t s s' : K) (ab : a ≠ b) (regular : t ≠ a * b)
    (h : a ^ 2 - a * s + t = r * (b ^ 2 - b * s + t))
    (k : a ^ 2 - a * s' + t = r * (b ^ 2 - b * s' + t)) : s = s' := by
  have eq : (a - b * r) * (s - s') = 0 := by linear_combination k - h
  have aux : (a - b * r) * (b ^ 2 - b * s + t) = (a - b) * (t - a * b) := by
    linear_combination b * h
  rcases mul_eq_zero.mp eq with bad | good
  · rw [bad, zero_mul] at aux
    exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr regular) aux.symm).elim
  · exact sub_eq_zero.mp good

/-- Two different slopes determine the first evaluation term. -/
theorem different_slopes (r s x y u v u' v' : K) (ne : r ≠ s)
    (p : u + r * v = x) (q : u + s * v = y)
    (p' : u' + r * v' = x) (q' : u' + s * v' = y) : u = u' := by
  have eq : (r - s) * (u - u') = 0 := by
    linear_combination r * (q - q') - s * (p - p')
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne))

/-- For each completion at most two partners have the same slope, including
itself. Charge ordered unequal-slope pairs only for the excess over two. -/
theorem excess (d e : ℕ) (hc : d * d ≤ 2 * d + e) :
    3 * d ≤ 6 + e := by
  by_cases small : d ≤ 2
  · omega
  have := Nat.mul_le_mul_left (d - 2) (show 3 ≤ d by omega)
  nlinarith [show d - 2 + 2 = d by omega]

/-- Sum the charges over the selected cores. -/
theorem sum_charge {ι : Type*} (cores : Finset ι) (d e : ι → ℕ) (m : ℕ)
    (cover : 450 * m ≤ ∑ i ∈ cores, d i)
    (localBound : ∀ i ∈ cores, d i * d i ≤ 2 * d i + e i) :
    1350 * m ≤ 6 * cores.card + ∑ i ∈ cores, e i := by
  have h := sum_le_sum fun i hi => excess (d i) (e i) (localBound i hi)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
  omega

#print axioms slope
#print axioms quadratic
#print axioms three_roots
#print axioms sum_unique
#print axioms different_slopes
#print axioms excess
#print axioms sum_charge
end ProximityGap.ListTwoDefects
