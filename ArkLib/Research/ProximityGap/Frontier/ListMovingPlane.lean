/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Interpolation on a surface with different contact orders at different sites

At a word point of multiplicity m a partial derivative consumes at
least m-1 degrees along each nonsingular section. This lets us ask for
less contact there. The inequalities below use scale 10000, the
message dimension as the unit for weighted degree and relative
agreement count 9/4 in that unit.
-/

set_option autoImplicit false

namespace ProximityGap.ListMovingPlane
open Finset

/-- Sum of the required local orders on the hits of a section. -/
theorem contact {ι : Type*} (s : Finset ι) (m : ι → ℕ) (h k c : ℕ)
    (spent : ∑ i ∈ s, (m i - 1) ≤ h - k) :
    10000*s.card - c*(h-k) ≤ ∑ i ∈ s, (10000 - c*(m i-1)) := by
  have step : ∑ _i ∈ s, (10000 : ℕ) ≤
      ∑ i ∈ s, ((10000 - c*(m i-1)) + c*(m i-1)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at step
  have used := Nat.mul_le_mul_left c spent
  rw [Nat.mul_comm s.card] at step
  omega

/-- The bound on twice the local dimension, uniform in the multiplicity. -/
def charge (c m : ℕ) : ℕ :=
  let v := 10000-c*(m-1)
  m*v*(v+1)

theorem charges (m : ℕ) (hm : m ≤ 8) :
    charge 2900 m ≤ 101000000 ∧
    charge 1500 m ≤ 148000000 ∧
    charge 1000 m ≤ 197000000 := by
  interval_cases m <;> norm_num [charge]

/-- The cubic is above the chord on the interval used in each comparison. -/
theorem chord (x a b u v M : ℚ) (xa : a ≤ x) (xb : x ≤ b)
    (ab : a < b) (hv : 0 ≤ v) (curve : v * (a + 2 * b) ≤ 2 * u)
    (ha : M < a * (u - v * a) ^ 2) (hb : M < b * (u - v * b) ^ 2) :
    M < x*(u-v*x)^2 := by
  have e : 0 ≤ (x-a)*(b-x)*v*(2*u-v*(x+a+b)) := by
    have aux := mul_le_mul_of_nonneg_left xb hv
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr xa)
      (sub_nonneg.mpr xb)) hv) (by linarith)
  have l : 0 < (b-x)*(a*(u-v*a)^2-M) + (x-a)*(b*(u-v*b)^2-M) := by
    rcases xa.eq_or_lt with h|h
    · subst x
      simpa using mul_pos (sub_pos.mpr ab) (sub_pos.mpr ha)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr xb)
        (sub_nonneg.mpr ha.le)) (mul_pos (sub_pos.mpr h) (sub_pos.mpr hb))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ab.le)
  linarith only [l,mul_nonneg (sub_nonneg.mpr ab.le) e]

/-- Lower bound on twice the dimension, normalized by the message dimension. -/
def source (T c : ℚ) : ℚ := T*(22500-c*(T-1)-T)^2

theorem compare (T : ℚ) (lo : 3 ≤ T) (hi : T ≤ 9) :
    (T ≤ 33/10 → 8*101000000 < source T 2900) ∧
    (33/10 ≤ T → T ≤ 5 → 8*148000000 < source T 1500) ∧
    (5 ≤ T → 8*197000000 < source T 1000) := by
  unfold source
  constructor
  · intro h
    rw [show 22500-2900*(T-1)-T = 25400-2901*T by ring]
    apply chord T 3 (33/10) 25400 2901 _ lo h <;> norm_num
  constructor
  · intro h h'
    rw [show 22500-1500*(T-1)-T = 24000-1501*T by ring]
    apply chord T (33/10) 5 24000 1501 _ h h' <;> norm_num
  · intro h
    rw [show 22500-1000*(T-1)-T = 23500-1001*T by ring]
    apply chord T 5 9 23500 1001 _ h hi <;> norm_num

/-- Conics use the weighted discriminant in place of the variable orders. -/
theorem quadratic (T : ℚ) (h : 2 ≤ T) :
    (8+(3*T-4)/2)*10000*10001 < T*(22500-9)^2 := by
  linarith

#print axioms contact
#print axioms charges
#print axioms chord
#print axioms compare
#print axioms quadratic

end ProximityGap.ListMovingPlane
