/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Anchoring and the last physical query

An exceptional row can have its own exceptional label. Apply successive
bounds only to selectors containing every previously named label.
For the scalar family recovered by shortening at two labels, the degree
of its multiplier forces a query on an exterior site or an exceptional site.
-/

set_option autoImplicit false
namespace ProximityGap.ListHoleAnchors
open Finset Polynomial

/-- At most two labels can pass the three consecutive tests.
The final hypothesis bounds the common intersection. -/
theorem three_tests {ι : Type*} [DecidableEq ι]
    (s discard x y z : Finset ι) (B : ℕ)
    (size : B ≤ s.card) (positive : 0 < B)
    (exc : 1000 * discard.card ≤ B)
    (one : 1000 * ((s \ discard) \ x).card ≤ 685 * B)
    (two : 1000 * (((s \ discard) ∩ x) \ y).card ≤ 100 * B)
    (three : 1000 * ((((s \ discard) ∩ x) ∩ y) \ z).card ≤ 15 * B)
    (common : 1000 * ((((s \ discard) ∩ x) ∩ y) ∩ z).card ≤ 164 * B) :
    False := by
  have h := card_sdiff_add_card_inter s discard
  have h0 : (s ∩ discard).card ≤ discard.card := card_le_card inter_subset_right
  have h1 := card_sdiff_add_card_inter (s \ discard) x
  have h2 := card_sdiff_add_card_inter ((s \ discard) ∩ x) y
  have h3 := card_sdiff_add_card_inter (((s \ discard) ∩ x) ∩ y) z
  omega

/-- Two hard rows leave a large common sublist even after all the
window and line-incidence exceptions have been removed. -/
theorem two_tests {ι : Type*} [DecidableEq ι]
    (s discard x y loss : Finset ι) (B : ℕ)
    (size : B ≤ s.card) (positive : 0 < B)
    (exc : 1000000 * discard.card ≤ 769 * B)
    (one : 1000000 * ((s \ discard) \ x).card ≤ 443476 * B)
    (two : 1000000 * (((s \ discard) ∩ x) \ y).card ≤ 62451 * B)
    (small : 1000 * loss.card ≤ 168 * B) :
    325*B < 1000*((((s \ discard) ∩ x) ∩ y) \ loss).card := by
  have h := card_sdiff_add_card_inter s discard
  have h0 : (s ∩ discard).card ≤ discard.card := card_le_card inter_subset_right
  have h1 := card_sdiff_add_card_inter (s \ discard) x
  have h2 := card_sdiff_add_card_inter ((s \ discard) ∩ x) y
  have h3 := card_sdiff_add_card_inter (((s \ discard) ∩ x) ∩ y) loss
  have h4 : ((((s \ discard) ∩ x) ∩ y) ∩ loss).card ≤ loss.card :=
    card_le_card inter_subset_right
  omega

section Multiplier

variable {K : Type*} [Field K]

/-- A moving pair of atom coordinates. Cancelling the two hole
factors gives one polynomial for both rows. -/
theorem two_rows (b c v w : K) (R S q : K[X])
    (first : (X - C b) * R = ((X - C b) * (X - C c)) * C v * q)
    (second : (X - C c) * S = ((X - C b) * (X - C c)) * C w * q) :
    R = (X-C c)*C v*q ∧ S = (X-C b)*C w*q := by
  constructor
  · apply mul_left_cancel₀ (X_sub_C_ne_zero b)
    rw [first]
    ring
  · apply mul_left_cancel₀ (X_sub_C_ne_zero c)
    rw [second]
    ring

/-- At least one more site must specify a nonzero-multiplier
prediction. The only possible locations are the query set Q.
The hit and multiplier conditions are scalar here. -/
theorem query (h : ℕ) (G H : K[X]) (g W : K → K)
    (hits selected Q : Finset K) (nonzero : H ≠ 0) (deg : H.natDegree < 2 * h)
    (many : 34 * h ≤ hits.card) (capacity : selected.card ≤ 32 * h)
    (agree : ∀ u ∈ hits, W u = G.eval u + H.eval u * g (u ^ h))
    (place : ∀ u ∈ hits, u ∉ selected → H.eval u ≠ 0 → u ∈ Q) :
    ∃ u ∈ Q, u ∈ hits ∧ u ∉ selected ∧ H.eval u ≠ 0 ∧
      g (u^h) = (W u - G.eval u)/H.eval u := by
  classical
  have split := card_sdiff_add_card_inter hits selected
  have sub : (hits ∩ selected).card ≤ selected.card := card_le_card inter_subset_right
  have budget : H.natDegree < (hits \ selected).card := by omega
  have actual : ∃ u ∈ hits \ selected, H.eval u ≠ 0 := by
    by_contra! allzero
    exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' H _ allzero budget)
  obtain ⟨u, hu, nz⟩ := actual
  obtain ⟨hit, away⟩ := mem_sdiff.mp hu
  refine ⟨u, place u hit away nz, hit, away, nz, ?_⟩
  rw [eq_div_iff nz, agree u hit]
  ring

end Multiplier

#print axioms three_tests
#print axioms two_tests
#print axioms two_rows
#print axioms query
end ProximityGap.ListHoleAnchors
