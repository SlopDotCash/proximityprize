/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Incidences and relative maps for translated unions

One fixed witness per ratio suffices to recover two independent multipliers
from a point and a line. The second calculation expands a collision of
relative maps into a linear equation in four independent parent differences.
-/

namespace ProximityGap.PaleyTranslateGram

open Finset

variable {F : Type*} [Field F]

/-- Lines with parameters (a,b) have equation y = a - bx. -/
def incidences [DecidableEq F] (P L : Finset (F × F)) : Finset ((F × F) × (F × F)) :=
  (P ×ˢ L).filter fun z => z.1.2 = z.2.1 - z.2.2 * z.1.1

/-- Each chosen difference d(r) produces a point and a line for each j,k. -/
def encode (d : F → F) (z : F × F × F) : (F × F) × (F × F) :=
  let r := z.1
  let j := z.2.1
  let k := z.2.2
  ((k⁻¹, j * (r * d r)), (j * d r, j * k * ((1 - r) * d r)))

/-- The ratio, followed by both multipliers, is recoverable without any
distinctness assumption on the geometric lines produced by the witnesses. -/
theorem recover (d : F → F) (r j k : F) (hd : d r ≠ 0) (hj : j ≠ 0) :
    let e := encode d (r, j, k)
    let t := e.1.2 / e.2.1
    (t, e.2.1 / d t, e.1.1⁻¹) = (r, j, k) := by
  have ht : j * (r * d r) / (j * d r) = r := by
    rw [div_eq_iff (mul_ne_zero hj hd)]
    ring
  simp only [encode, ht, mul_div_cancel_right₀ _ hd, inv_inv]

/-- The two multipliers give a full square factor in the incidence count. -/
theorem incidence_count [DecidableEq F] (R X : Finset F) (d : F → F) (P L : Finset (F × F))
    (hd : ∀ r ∈ R, d r ≠ 0) (hx : ∀ j ∈ X, j ≠ 0)
    (hp : ∀ r ∈ R, ∀ j ∈ X, ∀ k ∈ X, (k⁻¹, j * (r * d r)) ∈ P)
    (hl : ∀ r ∈ R, ∀ j ∈ X, ∀ k ∈ X,
      (j * d r, j * k * ((1 - r) * d r)) ∈ L) :
    R.card * (X.card * X.card) ≤ (incidences P L).card := by
  rw [← card_product X X, ← card_product]
  let decode := fun e : (F × F) × (F × F) =>
    let t := e.1.2 / e.2.1
    (t, e.2.1 / d t, e.1.1⁻¹)
  have hleft : ∀ z ∈ R ×ˢ (X ×ˢ X), decode (encode d z) = z := by
    rintro ⟨r, j, k⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hr, hj, _⟩ := hz
    exact recover d r j k (hd r hr) (hx j hj)
  refine card_le_card_of_injOn (encode d) ?_ ?_
  · rintro ⟨r, j, k⟩ hz
    change (r, j, k) ∈ R ×ˢ (X ×ˢ X) at hz
    simp only [mem_product] at hz
    obtain ⟨hr, hj, hk⟩ := hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hp r hr j hj k hk, hl r hr j hj k hk⟩, ?_⟩
    have hk0 := hx k hk
    change j * (r * d r) = j * d r - j * k * ((1 - r) * d r) * k⁻¹
    field_simp
    <;> ring
  · intro z hz w hw he
    exact (hleft z hz).symm.trans ((congrArg decode he).trans (hleft w hw))

/-- Compare g₁⁻¹g₂ and g₃⁻¹g₄ for gᵢ(x) = cᵢ x + uᵢ - cᵢ vᵢ.
The slope identity leaves three free slopes. The translation identity
then involves four differences on disjoint pairs of parent coordinates. -/
theorem relative_collision (c₁ c₂ c₃ c₄ u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ s : F)
    (h₁ : c₁ ≠ 0) (h₃ : c₃ ≠ 0) (hs : c₁ = s * c₃)
    (hc : c₂ / c₁ = c₄ / c₃)
    (ht : (u₂ - c₂ * v₂ - (u₁ - c₁ * v₁)) / c₁ =
      (u₄ - c₄ * v₄ - (u₃ - c₃ * v₃)) / c₃) :
    c₂ = s * c₄ ∧
      (u₂ - u₁) - c₂ * (v₂ - v₄) + c₁ * (v₁ - v₃) - s * (u₄ - u₃) = 0 := by
  have ha : c₂ = s * c₄ := by
    apply mul_right_cancel₀ h₃
    rw [(div_eq_div_iff h₁ h₃).mp hc, hs]
    ring
  refine ⟨ha, ?_⟩
  apply mul_right_cancel₀ h₃
  have hb := (div_eq_div_iff h₁ h₃).mp ht
  rw [ha, hs] at hb ⊢
  linear_combination hb

/-- Multiplying all four coefficients by a common nonzero t loses no data. -/
theorem coefficients (t a b s : F) (ht : t ≠ 0) :
    let u := (t, t * a, t * b, t * s)
    (u.1, u.2.1 / u.1, u.2.2.1 / u.1, u.2.2.1 / u.2.2.2, u.2.1 / u.2.2.2) =
      (t, a, b, b / s, a / s) := by
  simp only [mul_div_cancel_left₀ _ ht, mul_div_mul_left _ _ ht]

#print axioms recover
#print axioms incidence_count
#print axioms relative_collision
#print axioms coefficients

end ProximityGap.PaleyTranslateGram
