/- Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All-tail signed determinant algebra. In particular, the intermediate marking
bound is permitted to be negative. Geometry and rank computations are written inputs. -/
set_option autoImplicit false
namespace ProximityGap.DegreeLadderSections03g

/-- The determinant contradiction never needs positivity of the marking bound M. -/
theorem determinant_contradiction (degree E M K delta J n rank : ℚ)
    (lower : E*M-n*rank ≤ degree)
    (upper : degree ≤ J-K*delta)
    (positive : 0 < E*M+K*delta-J-n*rank) : False := by linarith

/-- The exact slope after joining the marked contact and infinity degree budgets. -/
theorem combined_slope (E K q i A D delta J n rank : ℚ) :
    E*((q-i)*A+i*D-i*delta)+K*delta-J-n*rank =
      E*((q-i)*A+i*D)-J-n*rank+(K-i*E)*delta := by ring

/-- One anchor and a nonnegative slope cover the entire degree tail. -/
theorem complete_tail (C S anchor delta : ℚ)
    (hs : 0 ≤ S) (ha : 0 < C+S*anchor) (hd : anchor ≤ delta) :
    0 < C+S*delta := by
  have h := mul_nonneg hs (sub_nonneg.mpr hd)
  nlinarith

/-- Affine interpolation between actual height endpoints preserves positivity. -/
theorem height_interval (low high value t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hl : 0 < low) (hh : 0 < high)
    (hv : value = (1-t)*low+t*high) : 0 < value := by
  have ha := mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hl)
  have hb := mul_nonneg ht0 (le_of_lt hh)
  by_cases hzero : t=0
  · simp [hzero] at hv
    linarith
  · have ht : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hzero)
    have hp := mul_pos ht hh
    rw [hv]
    linarith

/-- Small actual degrees have a larger support-implied lower degree. -/
theorem index_degree (s i j last d w : ℕ)
    (hd : s+i+j+last ≤ d) (hw : w = i+2*j+3*last) :
    w ≤ 2*d+last := by omega

/-- Actual combined degree and total jet degree also constrain the index. -/
theorem combined_index_degree (s i j last d z w : ℕ)
    (hd : s+i+j+last ≤ d) (hz : j+2*last ≤ z)
    (hw : w=i+2*j+3*last) : w ≤ d+z := by omega

/-- The two adaptive marking formulas agree exactly at the bend. -/
theorem adaptive_bend (q i A D : ℚ) :
    q*A-i*((D+3*A)+((D+3*A)-4*D)/3) =
      (q-i)*A+i*D-i*(D+3*A) := by ring

/-- A negative left slope and positive right slope are minimized at the bend. -/
theorem adaptive_minimum (left right bend value slopeₗ slopeᵣ delta : ℚ)
    (hsₗ : slopeₗ ≤ 0) (hsᵣ : 0 ≤ slopeᵣ)
    (join : left+slopeₗ*bend=right+slopeᵣ*bend)
    (hvalue : value = if delta ≤ bend then left+slopeₗ*delta else right+slopeᵣ*delta) :
    right+slopeᵣ*bend ≤ value := by
  rw [hvalue]
  split_ifs with h
  · rw [← join]
    have hh := mul_nonneg (neg_nonneg.mpr hsₗ) (sub_nonneg.mpr h)
    nlinarith
  · have hh := mul_nonneg hsᵣ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
    nlinarith

/-- Explicit counterexample to treating positive M as a necessary condition. -/
theorem negative_marking_example :
    (-10:ℚ)<0 ∧ 0 < 2*(-10)+100*10-7-5 := by norm_num

#print axioms determinant_contradiction
#print axioms combined_slope
#print axioms complete_tail
#print axioms height_interval
#print axioms index_degree
#print axioms combined_index_degree
#print axioms adaptive_bend
#print axioms adaptive_minimum
#print axioms negative_marking_example
end ProximityGap.DegreeLadderSections03g
