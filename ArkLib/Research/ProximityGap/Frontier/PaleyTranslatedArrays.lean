/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyProjectiveMoment
import ArkLib.Research.ProximityGap.Frontier.PaleyAdaptiveTrace

/-!
# Quadratic signs on translated Latin arrays

Choose an array of field labels with no repetitions in a row or a column.
After translating all labels by the same parameter we may choose arbitrary
row and column weights of controlled energy. A fixed mask is also allowed.
-/

namespace ProximityGap.PaleyTranslatedArrays

open Finset PaleyAdaptiveTrace
open ArkLib.ProximityGap.Frontier
open PaleyProjectiveMoment R18FourthMomentTwist R20QuadFaceBridge R22StepanovAssembly
open R23ParameterChoice

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The mask is real and independent of the translation. -/
noncomputable def kernel (L : F → F → F) (w : F → F → ℝ) (t x y : F) : ℝ :=
  w x y * quadraticChar F (t - L x y)

private theorem off_diagonal (hF : ringChar F ≠ 2) (B : Finset F)
    (L : F → F → F) (hr : ∀ x, Function.Injective (L x))
    (hc : ∀ y, Function.Injective (fun x => L x y))
    (w : F → F → ℝ) (hw : ∀ x y, |w x y| ≤ 1) {x z : F} (hxz : x ≠ z) :
    ∑ t : F, gram B (kernel L w t) x z ^ 2 ≤
      2 * (Fintype.card F : ℝ) * B.card + 14 * Real.sqrt (Fintype.card F) * B.card ^ 2 := by
  let pair (y : F) := (L x y, L z y)
  have hi : Function.Injective pair := fun _ _ he => hr x (congrArg Prod.fst he)
  let P := B.image pair
  let W (e : F × F) := w x (Function.invFun pair e) * w z (Function.invFun pair e)
  have hval (y : F) : W (pair y) = w x y * w z y := by
    simp only [W, Function.leftInverse_invFun hi y]
  have hW : QuarticWeilInputC (quadCharC F) univ 14 := by
    convert quarticWeilInputC_of_cubicHasseC hF (k := 13) (by norm_num)
      (legendreCubicHasseC_unconditional hF) univ using 1
    norm_num
  have hm := weighted_moment_of_quartic (by norm_num) hW P W (by
    intro e _
    unfold W
    rw [abs_mul]
    apply le_trans (mul_le_mul (hw _ _) (hw _ _) (abs_nonneg _) zero_le_one)
    exact (one_mul _).le) (by
    intro e he heq
    obtain ⟨y, _, rfl⟩ := mem_image.mp he
    exact (hxz (hc y heq)).elim)
  have hsum (t : F) : weightedSum P W t = gram B (kernel L w t) x z := by
    unfold weightedSum P gram
    rw [sum_image hi.injOn]
    refine sum_congr rfl fun y _ => ?_
    rw [hval]
    simp only [pair, kernel]
    ring
  have hcard : P.card = B.card := card_image_of_injective _ hi
  simpa only [hcard, hsum] using hm

/-- Fourth moment with the row and column weights allowed to depend on the shift. -/
theorem translated_fourth (hF : ringChar F ≠ 2) (A B : Finset F)
    (L : F → F → F) (hr : ∀ x, Function.Injective (L x))
    (hc : ∀ y, Function.Injective (fun x => L x y))
    (w : F → F → ℝ) (hw : ∀ x y, |w x y| ≤ 1)
    (u v : F → F → ℝ)
    (hu : ∀ t, ∑ x ∈ A, u t x ^ 2 ≤ (A.card : ℝ))
    (hv : ∀ t, ∑ y ∈ B, v t y ^ 2 ≤ (B.card : ℝ)) :
    ∑ t : F, (∑ y ∈ B, v t y * ∑ x ∈ A, u t x * kernel L w t x y) ^ 4 ≤
      (B.card : ℝ) ^ 2 * A.card ^ 2 *
        (A.card * ((Fintype.card F : ℝ) * B.card ^ 2 + A.card *
          (2 * (Fintype.card F : ℝ) * B.card + 14 * Real.sqrt (Fintype.card F) * B.card ^ 2))) := by
  refine adaptive_moment univ A B (kernel L w) u v (fun t _ => hu t) (fun t _ => hv t)
    _ _ ?_
  intro x _ z _
  by_cases hx : x = z
  · subst z
    rw [ite_eq_left rfl]
    have hrow (t : F) : gram B (kernel L w t) x x ≤ (B.card : ℝ) := by
      calc
        _ ≤ ∑ _y ∈ B, (1 : ℝ) := by
          refine sum_le_sum fun y _ => ?_
          have hq : |(quadraticChar F (t - L x y) : ℝ)| ≤ 1 := by
            rcases (quadraticChar_isQuadratic F) (t - L x y) with h | h | h <;> simp [h]
          have h : |kernel L w t x y| ≤ 1 := by
            rw [kernel, abs_mul]
            exact (mul_le_mul (hw _ _) hq (abs_nonneg _) zero_le_one).trans (one_mul _).le
          rw [← sq, ← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by simp
    calc
      _ ≤ ∑ _t : F, (B.card : ℝ) ^ 2 := by
        refine sum_le_sum fun t _ => pow_le_pow_left₀ ?_ (hrow t) 2
        exact sum_nonneg fun y _ => mul_self_nonneg _
      _ = (Fintype.card F : ℝ) * B.card ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right hx, zero_add]
    exact off_diagonal hF B L hr hc w hw hx

/-- Paley discrepancy after the same quadratic map on both prescribed sets.
Completing the square makes the parameter equivalent to translation before squaring. -/
theorem quadratic_fourth (hF : ringChar F ≠ 2) (A B : Finset F)
    (u v : F → F → ℝ)
    (hu : ∀ t, ∑ x ∈ A, u t x ^ 2 ≤ (A.card : ℝ))
    (hv : ∀ t, ∑ y ∈ B, v t y ^ 2 ≤ (B.card : ℝ)) :
    ∑ t : F, (∑ y ∈ B, v t y * ∑ x ∈ A, u t x *
      (quadraticChar F ((x ^ 2 - t * x) - (y ^ 2 - t * y)) : ℝ)) ^ 4 ≤
      (B.card : ℝ) ^ 2 * A.card ^ 2 *
        (A.card * ((Fintype.card F : ℝ) * B.card ^ 2 + A.card *
          (2 * (Fintype.card F : ℝ) * B.card + 14 * Real.sqrt (Fintype.card F) * B.card ^ 2))) := by
  let w (x y : F) : ℝ := quadraticChar F (y - x)
  have hw (x y : F) : |w x y| ≤ 1 := by
    change |(quadraticChar F (y - x) : ℝ)| ≤ 1
    rcases (quadraticChar_isQuadratic F) (y - x) with h | h | h <;> rw [h] <;> norm_num
  have hk (t x y : F) : kernel (· + ·) w t x y =
      (quadraticChar F ((x ^ 2 - t * x) - (y ^ 2 - t * y)) : ℝ) := by
    rw [show (x ^ 2 - t * x) - (y ^ 2 - t * y) = (y - x) * (t - (x + y)) by ring,
      map_mul, Int.cast_mul]
    rfl
  have h := translated_fourth hF A B (· + ·) (fun _ _ _ => add_left_cancel)
    (fun _ _ _ => add_right_cancel) w hw u v hu hv
  simpa only [hk] using h

#print axioms translated_fourth
#print axioms quadratic_fourth

end ProximityGap.PaleyTranslatedArrays
