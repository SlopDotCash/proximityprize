/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceExpansion
import ArkLib.Research.ProximityGap.Frontier.TracePrimitive

/-! # Trace contact from polynomial blocks of length six -/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceBands

theorem loss_six (u : ℕ) : loss 6 u + TraceCentre.ceiling u ≥ 15 + u := by
  by_cases h : u < 6
  · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have hlen : (losses 6).length ≤ u := by
      exact le_trans (show (losses 6).length ≤ 6 by decide) (le_of_not_gt h)
    have hz : loss 6 u = 0 := by
      unfold loss
      rw [List.getElem?_eq_none hlen]
      rfl
    unfold TraceCentre.ceiling
    split <;> omega

variable {K : Type*} [Field K]

/-- Input data of the translated block, under H₀ = 1. -/
def IsBlock (g u j : ℕ) (e : Key) (b : K) : Prop :=
  ∃ S : Finset Key, ∃ v : Key → K, ∃ Q : K[X][X][X][X],
    Q = ∑ f ∈ S, term f (v f) ∧
    extract e Q = b ∧
    (∀ f ∈ S, wt f ≤ 8 ∧ f.r ≤ 1 ∧ g + 8 ≤ wt f + u + j + len e) ∧
    (∀ k, wt k + u < 8 → extract k Q = 0) ∧
    (∀ k, wt k = 8 → len k < len e → extract k Q = 0)

/-- Given the block data for the translated terms of the coefficient, its
contact is controlled by the primitive part after removal of the other group. -/
theorem contact_of_blocks {c : K[X]} {P R : K[X][X]} {a y : K} {g : ℕ} {e : Key}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1) (hl : len e = 6)
    (hc : c ≠ 0) (hP : P.map (evalRingHom a) ≠ 0)
    (hR : R.map (evalRingHom a) ≠ 0)
    (hblocks : ∀ u j : ℕ, IsBlock g u j e
      ((taylor a ((taylor (C y) (C c * (P * R))).coeff j)).coeff u)) :
    (g - (R.map (evalRingHom a)).rootMultiplicity y) + 9 ≤
      TraceCentre.ceiling (c.rootMultiplicity a) +
        (P.map (evalRingHom a)).rootMultiplicity y := by
  apply TraceCentre.primitive_contact hc hP hR
  intro u j hn
  obtain ⟨S,v,Q,hq,hb,hs,hlow,hshort⟩ := hblocks u j
  have he : extract e Q ≠ 0 := hb.symm ▸ hn
  have h := polynomial_length_bound hchar hw hr hq he hs hlow hshort
  rw [hl] at h
  have := loss_six u
  omega

#print axioms loss_six
#print axioms contact_of_blocks

end ProximityGap.TraceBands
