/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Retaining a final factor in three successive degree charges

The resource inequalities here are scalar; apply the theorem separately to
height, total jet degree, and derivative index. This file proves the accounting
lemma, not the interpolation or geometric hypotheses of `pp26-clips.md`.
-/

set_option autoImplicit false
namespace ProximityGap.RetainedDegree

/-- Summation by parts for three nested nonnegative resource charges. -/
theorem orderedThreeRoundBound
    (x₀ x₁ x₂ c₀ c₁ c₂ p₀ p₁ p₂ : ℚ)
    (h₀ : x₀ + x₁ + x₂ ≤ c₀) (h₁ : x₁ + x₂ ≤ c₁) (h₂ : x₂ ≤ c₂)
    (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ p₁) (hp₂ : p₁ ≤ p₂) :
    p₀*x₀ + p₁*x₁ + p₂*x₂ ≤
      p₀*c₀ + (p₁-p₀)*c₁ + (p₂-p₁)*c₂ := by
  have a := mul_le_mul_of_nonneg_left h₀ hp₀
  have b := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp₁)
  have c := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp₂)
  nlinarith

/-- Arbitrary prices are bounded using their successive prefix maxima.
The three resources need not attain their coordinatewise bounds together. -/
theorem threeRoundBound
    (x₀ x₁ x₂ c₀ c₁ c₂ p₀ p₁ p₂ : ℚ)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (h₀ : x₀ + x₁ + x₂ ≤ c₀) (h₁ : x₁ + x₂ ≤ c₁) (h₂ : x₂ ≤ c₂)
    (hp₀ : 0 ≤ p₀) :
    p₀*x₀ + p₁*x₁ + p₂*x₂ ≤ p₀*c₀ + (max p₀ p₁-p₀)*c₁ +
      (max (max p₀ p₁) p₂-max p₀ p₁)*c₂ := by
  have a := mul_le_mul_of_nonneg_right (le_max_right p₀ p₁) hx₁
  have b := mul_le_mul_of_nonneg_right (le_max_right (max p₀ p₁) p₂) hx₂
  have h := orderedThreeRoundBound x₀ x₁ x₂ c₀ c₁ c₂ p₀
    (max p₀ p₁) (max (max p₀ p₁) p₂) h₀ h₁ h₂ hp₀
    (le_max_left p₀ p₁) (le_max_left (max p₀ p₁) p₂)
  linarith

/-- A survivor consumes the same resource in all preceding tail capacities. -/
theorem retainedThreeRoundBound
    (x₀ x₁ x₂ s g₀ g₁ g₂ p₀ p₁ p₂ : ℚ)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (h₀ : x₀ + x₁ + x₂ + s ≤ g₀)
    (h₁ : x₁ + x₂ + s ≤ g₁) (h₂ : x₂ + s ≤ g₂)
    (hp₀ : 0 ≤ p₀) :
    p₀*x₀ + p₁*x₁ + p₂*x₂ ≤ p₀*(g₀-s) + (max p₀ p₁-p₀)*(g₁-s) +
      (max (max p₀ p₁) p₂-max p₀ p₁)*(g₂-s) := by
  apply threeRoundBound x₀ x₁ x₂ (g₀-s) (g₁-s) (g₂-s) p₀ p₁ p₂ hx₁ hx₂
  · linarith
  · linarith
  · linarith
  · exact hp₀

#print axioms orderedThreeRoundBound
#print axioms threeRoundBound
#print axioms retainedThreeRoundBound
end ProximityGap.RetainedDegree
