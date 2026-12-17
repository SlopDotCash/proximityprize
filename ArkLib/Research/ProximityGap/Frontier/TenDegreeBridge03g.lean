/- Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact support exhaustion, adaptive degree charts and the source-envelope join.
The population and geometric computations are separate exact certificates. -/
set_option autoImplicit false
namespace ProximityGap.TenDegreeBridge03g

theorem support_exhaustion (d z : ℕ)
    (hd : 10 ≤ 2*d+1) (hz : 10 ≤ d+z) (hu : 2*z ≤ 11) :
    5 ≤ d ∧ z ≤ 5 ∧ 10-d ≤ z := by omega

theorem degree_exhaustion (d D delta : ℚ) (hD : 0 < D)
    (hd : d*D ≤ delta) (hu : delta ≤ 13*D) : d ≤ 13 := by nlinarith

theorem affine_interval (a b lo hi x : ℚ)
    (hl : lo ≤ x) (hh : x ≤ hi)
    (hlo : 0 < a+b*lo) (hhi : 0 < a+b*hi) : 0 < a+b*x := by
  by_cases hb : 0 ≤ b
  · have hm := mul_nonneg hb (sub_nonneg.mpr hl)
    nlinarith
  · have hm := mul_nonneg (le_of_lt (neg_pos.mpr (lt_of_not_ge hb))) (sub_nonneg.mpr hh)
    nlinarith

theorem left_chart (E q A i delta K J D : ℚ) (h : delta ≤ D+3*A) :
    E*(q*A-i*(delta+min (A-D) ((delta-4*D)/3)))+K*delta-J =
      E*q*A+4*E*i*D/3-J+(K-4*E*i/3)*delta := by
  have hm : (delta-4*D)/3 ≤ A-D := by linarith
  rw [min_eq_right hm]
  ring

theorem right_chart (E q A i delta K J D : ℚ) (h : D+3*A ≤ delta) :
    E*(q*A-i*(delta+min (A-D) ((delta-4*D)/3)))+K*delta-J =
      E*((q-i)*A+i*D)-J+(K-i*E)*delta := by
  have hm : A-D ≤ (delta-4*D)/3 := by linarith
  rw [min_eq_left hm]
  ring

theorem interval_join (D delta : ℚ) (hD : 0 ≤ D) (h : 8*D ≤ delta) :
    (8*D ≤ delta ∧ delta ≤ 9*D) ∨
    (9*D ≤ delta ∧ delta ≤ 10*D) ∨
    (10*D ≤ delta ∧ delta ≤ 13*D) ∨ 13*D ≤ delta := by
  by_cases h9 : delta ≤ 9*D
  · exact Or.inl ⟨h,h9⟩
  · right
    by_cases h10 : delta ≤ 10*D
    · exact Or.inl ⟨le_of_lt (lt_of_not_ge h9),h10⟩
    · right
      by_cases h13 : delta ≤ 13*D
      · exact Or.inl ⟨le_of_lt (lt_of_not_ge h10),h13⟩
      · exact Or.inr (le_of_lt (lt_of_not_ge h13))

theorem source_envelope :
    (2000000000:ℕ) ≤ 8000000000 ∧ 169193 ≤ 610827 ∧ 52411 ≤ 221488 ∧
    17000 ≤ 55168 ∧ 27850 ≤ 109344 := by norm_num

#print axioms support_exhaustion
#print axioms degree_exhaustion
#print axioms affine_interval
#print axioms left_chart
#print axioms right_chart
#print axioms interval_join
#print axioms source_envelope
end ProximityGap.TenDegreeBridge03g
