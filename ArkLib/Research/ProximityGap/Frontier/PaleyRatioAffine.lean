/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyRatioDispersion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Affine incidence interpretation of the ratio dispersion energy -/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyRatioDispersion
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- An affine line interpolates one triple of labels to a second one. -/
def mapsTriple (L : ZMod p × ZMod p) (x y : Triple p) : Prop :=
  L.1*x.1 + L.2 = y.1 ∧ L.1*x.2.1 + L.2 = y.2.1 ∧ L.1*x.2.2 + L.2 = y.2.2

instance (L : ZMod p × ZMod p) (x y : Triple p) : Decidable (mapsTriple L x y) := by
  unfold mapsTriple
  infer_instance

private def through (x y : Triple p) : ZMod p × ZMod p :=
  let a := (y.1 - y.2.2)/(x.1 - x.2.2)
  (a, y.1 - a*x.1)

private theorem distinct_ends {U : Finset (ZMod p)} {x : Triple p} (hx : x ∈ triples U) :
    x.1 - x.2.2 ≠ 0 :=
  sub_ne_zero.mpr fun he => (mem_filter.mp hx).2 (Or.inr (Or.inr he))

private theorem match_iff {U : Finset (ZMod p)} {x y : Triple p}
    (hx : x ∈ triples U) (hy : y ∈ triples U) (L : ZMod p × ZMod p) :
    mapsTriple L x y ↔ L = through x y ∧ ratio x = ratio y := by
  have h := distinct_ends hx
  have k := distinct_ends hy
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have ha : L.1 = (y.1-y.2.2)/(x.1-x.2.2) := by
      rw [eq_div_iff_mul_eq h]
      linear_combination h₁ - h₃
    constructor
    · apply Prod.ext
      · exact ha
      · change L.2 = y.1 - (y.1 - y.2.2)/(x.1 - x.2.2)*x.1
        rw [← ha]
        linear_combination h₁
    · unfold ratio
      rw [div_eq_div_iff h k, ← h₁, ← h₂, ← h₃]
      ring
  · rintro ⟨rfl,hr⟩
    unfold ratio at hr
    rw [div_eq_div_iff h k] at hr
    simp only [mapsTriple, through]
    refine ⟨by ring, ?_, ?_⟩
    · field_simp
      linear_combination -hr
    · field_simp
      ring

/-- Ordered triples of points of the Cartesian grid on one affine line,
with distinct abscissas and distinct ordinates. -/
def lineMass (U : Finset (ZMod p)) (L : ZMod p × ZMod p) : ℝ :=
  ∑ x ∈ triples U, ∑ y ∈ triples U, if mapsTriple L x y then (1 : ℝ) else 0

private theorem pair_sum (U : Finset (ZMod p)) :
    energy U =
      ∑ x ∈ triples U, ∑ y ∈ triples U, if ratio x = ratio y then (1 : ℝ) else 0 := by
  have h (x : Triple p) :
      (∑ y ∈ triples U, if ratio x = ratio y then (1 : ℝ) else 0) = count U (ratio x) := by
    simp_rw [eq_comm (a := ratio x), ← sum_filter]
    simp [count]
  simp_rw [h]
  have hm : ∀ x ∈ triples U, ratio x ∈ (univ : Finset (ZMod p)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm (fun x => count U (ratio x))]
  unfold energy
  refine sum_congr rfl fun a _ => ?_
  symm
  calc
    (∑ x ∈ (triples U).filter (fun x => ratio x = a), count U (ratio x)) =
        ∑ _x ∈ (triples U).filter (fun x => ratio x = a), count U a :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = _ := by simp [count, pow_two]

/-- Each collision chooses a unique nonvertical affine line. Horizontal
lines automatically contribute zero because the ordinates are distinct. -/
theorem energy_eq_affine (U : Finset (ZMod p)) :
    energy U = ∑ L, lineMass U L := by
  rw [pair_sum]
  unfold lineMass
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : ratio x = ratio y
  · simp [match_iff hx hy, h]
  · simp [match_iff hx hy, h]

end ProximityGap.PaleyRatioDispersion
