/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._R16LegendreCosetFace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recombination of reciprocal swaps

Two multipliers lift the same center. After removing the branch on which
the output equals the second anchor, every output has at most two
preimages. Consequently the complete second moment on the remaining
pairs costs at most twice the standard Paley second moment.
-/

namespace ProximityGap.PaleyReciprocalSwap

open Finset ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

variable {F : Type*} [Field F]

def lift (x r : F) := x * (r - r⁻¹)

def output (x : F) (a : F × F) := x * a.2 / a.1

def valid (x w : F) (a : F × F) : Prop :=
  a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ lift x a.1 = lift w a.2

theorem moving_center (x y r s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
    s * (x*r-lift x r-y/s) = output x (r,s)-y := by
  simp only [lift, output]
  field_simp
  ring

theorem elimination {x w : F} {a : F × F} (ha : valid x w a) :
    (x^2-w*output x a)*a.2^2 = output x a*(output x a-w) := by
  rcases a with ⟨r,s⟩
  change r ≠ 0 ∧ s ≠ 0 ∧ x * (r-r⁻¹) = w * (s-s⁻¹) at ha
  obtain ⟨hr,hs,h⟩ := ha
  have he : x*(r^2-1)*s = w*(s^2-1)*r := by
    calc
      _ = x*(r-r⁻¹)*(r*s) := by field_simp
      _ = w*(s-s⁻¹)*(r*s) := by rw [h]
      _ = _ := by field_simp
  simp only [output]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  field_simp
  linear_combination x*he

theorem output_ne_zero {x w : F} (hx : x ≠ 0) {a : F × F} (ha : valid x w a) :
    output x a ≠ 0 := div_ne_zero (mul_ne_zero hx ha.2.1) ha.1

theorem two_choices {x w : F} (hx : x ≠ 0) {a b : F × F}
    (ha : valid x w a) (hb : valid x w b)
    (hw : output x a ≠ w) (he : output x b = output x a) :
    b = a ∨ b = (-a.1,-a.2) := by
  have h₀ := output_ne_zero hx ha
  have hc : x^2-w*output x a ≠ 0 := by
    intro e
    have h := elimination ha
    rw [e, zero_mul] at h
    exact mul_ne_zero h₀ (sub_ne_zero.mpr hw) h.symm
  have h := elimination hb
  rw [he, ← elimination ha] at h
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc h)
  have h1 : output x a * a.1 = x*a.2 := div_mul_cancel₀ _ ha.1
  have h2 : output x a * b.1 = x*b.2 := by rw [← he]; exact div_mul_cancel₀ _ hb.1
  rcases hs with h' | h'
  · left
    apply Prod.ext _ h'
    exact mul_left_cancel₀ h₀ (by rw [h1,h2,h'])
  · right
    apply Prod.ext _ h'
    change b.1 = -a.1
    exact mul_left_cancel₀ h₀ (by rw [h2,h',mul_neg,mul_neg,h1])

variable [DecidableEq F]

theorem fiber {x w : F} (hx : x ≠ 0) (T : Finset (F × F))
    (hT : ∀ a ∈ T, valid x w a ∧ output x a ≠ w) (z : F) :
    (T.filter fun a => output x a = z).card ≤ 2 := by
  let S := T.filter fun a => output x a = z
  rcases S.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · change S.card ≤ 2
    simp [h]
  obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
  have hs : S ⊆ {a,(-a.1,-a.2)} := by
    intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    simpa only [mem_insert,mem_singleton] using
      two_choices hx (hT a ha₁).1 (hT b hb₁).1 (hT a ha₁).2 (hb₂.trans ha₂.symm)
  exact (card_le_card hs).trans (by exact (card_insert_le _ _).trans (by simp))

variable [Fintype F]

/-- The exceptional output identifies an entire lift up to simultaneous sign. -/
theorem pinned_iff {x w : F} (hx : x ≠ 0) {a : F × F} (ha : valid x w a) :
    output x a = w ↔ (w = x ∧ a.2 = a.1) ∨ (w = -x ∧ a.2 = -a.1) := by
  have he : output x a * a.1 = x*a.2 := div_mul_cancel₀ _ ha.1
  constructor
  · intro h
    have hp := elimination ha
    rw [h, sub_self, mul_zero] at hp
    have hw := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (pow_ne_zero 2 ha.2.1))
    rw [← sq w] at hw
    rw [h] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw.symm with h' | h'
    · rw [h'] at he
      exact Or.inl ⟨h', (mul_left_cancel₀ hx he).symm⟩
    · rw [h', neg_mul, ← mul_neg] at he
      exact Or.inr ⟨h', (mul_left_cancel₀ hx he).symm⟩
  · intro h
    apply mul_right_cancel₀ ha.1
    rw [he]
    rcases h with ⟨rfl,h⟩ | ⟨h₁,h₂⟩
    · rw [h]
    · rw [h₁,h₂,mul_neg,neg_mul]

/-- Restrict any nonnegative statistic, including any even character moment
or the indicator of a large row sum. No weight depends on the center. -/
theorem unpinned_sum {x w : F} (hx : x ≠ 0) (T : Finset (F × F))
    (hT : ∀ a ∈ T, valid x w a ∧ output x a ≠ w)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : F → R) (hf : ∀ z, 0 ≤ f z) :
    ∑ a ∈ T, f (output x a) ≤ 2 * ∑ z, f z := by
  rw [mul_sum, ← sum_fiberwise_of_maps_to' (s := T) (t := univ)
    (fun a _ => mem_univ (output x a)) f]
  refine sum_le_sum fun z _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber hx T hT z) (hf z)

/-- At most twice the complete integer Paley second moment, for any
selection of the unpinned lifts and every partner set. -/
theorem second_moment (hF : ringChar F ≠ 2) {x w : F} (hx : x ≠ 0)
    (T : Finset (F × F)) (hT : ∀ a ∈ T, valid x w a ∧ output x a ≠ w)
    (B : Finset F) :
    ∑ a ∈ T, (∑ y ∈ B, quadraticChar F (output x a-y))^2 ≤
      2 * ((B.card : ℤ) * Fintype.card F - (B.card : ℤ)^2) := by
  let f := fun z => (shiftedCharSum (quadraticChar F) B z)^2
  change (∑ a ∈ T, f (output x a)) ≤ _
  rw [← sum_sq_shiftedQuadSum hF B]
  exact unpinned_sum hx T hT f (fun _ => sq_nonneg _)

#print axioms pinned_iff
#print axioms unpinned_sum
#print axioms moving_center
#print axioms elimination
#print axioms two_choices
#print axioms fiber
#print axioms second_moment

end ProximityGap.PaleyReciprocalSwap
