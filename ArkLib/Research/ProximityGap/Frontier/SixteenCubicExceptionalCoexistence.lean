/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # One global noncode mode permits only one bad projective direction

This is the linear-code step in the written exclusion of four exceptional
seven-five-core supports. The finite rank certificates are not formalized here.
Apply the theorem to the code restricted to a selected full support; global
codewords remain codewords after restriction.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicExceptionalCoexistence
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A combination lying in the code on a nonjoint support must annihilate the
single noncode mode. No finiteness or characteristic assumption is needed. -/
theorem annihilate_one_mode (C : Submodule F V) (u v w : V) (a b α β : F)
    (hu : u-a • w ∈ C) (hv : v-b • w ∈ C)
    (nonjoint : ¬(u ∈ C ∧ v ∈ C)) (decode : α • u+β • v ∈ C) :
    α*a+β*b = 0 := by
  by_contra hc
  have hm : (α*a+β*b) • w ∈ C := by
    have ht := C.sub_mem decode (C.add_mem (C.smul_mem α hu) (C.smul_mem β hv))
    convert ht using 1 <;> module
  have hw : w ∈ C := by
    have ht := C.smul_mem (α*a+β*b)⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using ht
  apply nonjoint
  constructor
  · have ht := C.add_mem hu (C.smul_mem a hw)
    simpa only [sub_add_cancel] using ht
  · have ht := C.add_mem hv (C.smul_mem b hw)
    simpa only [sub_add_cancel] using ht

/-- Two annihilators of a nonzero row have zero projective determinant. -/
theorem annihilators_proportional (a b α β γ δ : F) (hab : a ≠ 0 ∨ b ≠ 0)
    (h₁ : α*a+β*b = 0) (h₂ : γ*a+δ*b = 0) : α*δ-β*γ = 0 := by
  rcases hab with ha | hb
  · have ht : a*(α*δ-β*γ) = 0 := by linear_combination δ*h₁-β*h₂
    exact (mul_eq_zero.mp ht).resolve_left ha
  · have ht : b*(α*δ-β*γ) = 0 := by linear_combination α*h₂-γ*h₁
    exact (mul_eq_zero.mp ht).resolve_left hb

/-- The two supports may have different restricted codes. A common global
one-mode representation still forces the same bad projective direction. -/
theorem two_supports_same_direction
    {W : Type*} [AddCommGroup W] [Module F W]
    (C : Submodule F V) (D : Submodule F W)
    (u v w : V) (u' v' w' : W) (a b α β γ δ : F)
    (hu : u-a • w ∈ C) (hv : v-b • w ∈ C)
    (hu' : u'-a • w' ∈ D) (hv' : v'-b • w' ∈ D)
    (nonjoint : ¬(u ∈ C ∧ v ∈ C)) (nonjoint' : ¬(u' ∈ D ∧ v' ∈ D))
    (decode : α • u+β • v ∈ C) (decode' : γ • u'+δ • v' ∈ D) :
    α*δ-β*γ = 0 := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨ha, hb⟩ := h
    apply nonjoint
    simpa only [ha, hb, zero_smul, sub_zero] using And.intro hu hv
  exact annihilators_proportional a b α β γ δ hab
    (annihilate_one_mode C u v w a b α β hu hv nonjoint decode)
    (annihilate_one_mode D u' v' w' a b γ δ hu' hv' nonjoint' decode')

/-- Positive Gram kernel used after excluding all but three exceptional rows. -/
def price (t : ℚ) : ℚ := 3*(t-1)*(t-2)*(t-4)/16

theorem price_decomposition (t : ℚ) :
    price t = 1+(177/26)*((t-4)/4)+14*((15*t^2-120*t+224)/224)+
      (126/13)*((t-4)*(13*t^2-104*t+168)/672) := by
  unfold price
  ring

theorem short_invoices : price 8+12*price 5 = 117/2 ∧
    price 8+14*price 5 = 117/2+9/2 := by norm_num [price]

/-- The geometric classification supplies e ≤ 3; longer rows have the same
ordinary invoice by the exact averaged diagonal calculation. -/
theorem exceptional_invoice {m e energy : ℚ} (he : e ≤ 3)
    (hi : energy ≤ (117/2)*(m-e)+(117/2+9/2)*e) :
    energy ≤ (117*m+27)/2 := by linarith

theorem no_six_margin : (59:ℚ)^2-(117*59+27)/2 = 16 := by norm_num

/-- Arithmetic consequence of the written no-six-core Gram estimate. This is
not an assertion that the global MCA family satisfies the no-six-core condition. -/
theorem no_six_cutoff {m : ℕ} {energy : ℚ} (lo : (m:ℚ)^2 ≤ energy)
    (hi : energy ≤ (117*m+27)/2) : m ≤ 58 := by
  by_contra h
  have hm : (59:ℚ) ≤ m := by exact_mod_cast (show 59 ≤ m by omega)
  nlinarith

#print axioms price_decomposition
#print axioms short_invoices
#print axioms exceptional_invoice
#print axioms no_six_margin
#print axioms no_six_cutoff
#print axioms annihilate_one_mode
#print axioms annihilators_proportional
#print axioms two_supports_same_direction
end ProximityGap.SixteenCubicExceptionalCoexistence
