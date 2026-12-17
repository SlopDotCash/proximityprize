/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftPalette
import Batteries.Tactic.OpenPrivate

/-! # Rotated anchor palettes through costs three and four

The first four coefficients of `(1 + 2X + 2X²)^31` count patterns of cost at most
three. For the full mask family we retain the existing five-coefficient bound.
-/

set_option autoImplicit false

namespace ProximityGap.McaAnchorLift
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open scoped Classical

open private Pattern weight render encode pattern_mass small_patterns palette_for_filter
  from ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftPalette

/-- Read the coefficients through degree three in a radix larger than the pattern space. -/
private theorem through_three (d : ℕ) :
    let B := 5^(2^d - 1) + 1
    (univ.filter fun p : Pattern d => weight d p ∈ range 4).card =
      ∑ k ∈ range 4, (1 + 2*B + 2*B^2)^(2^d - 1) / B^k % B := by
  intro B
  have room : (univ : Finset (Pattern d)).card < B := by
    have h := pattern_mass d 1
    simp only [one_pow, sum_const, smul_eq_mul, mul_one] at h
    rw [h]
    exact Nat.lt_succ_self (5^(2^d - 1))
  rw [← sum_card_fiberwise_eq_card_filter univ (range 4) (weight d)]
  apply sum_congr rfl
  intro k _
  rw [← digit_count univ (weight d) B k room, pattern_mass]

private theorem three_patterns :
    (univ.filter fun p : Pattern 5 => weight 5 p ∈ range 4).card = 41665 := by
  refine (through_three 5).trans ?_
  simp only [sum_range_succ, sum_range_zero]
  decide +kernel

private theorem render_three (d : ℕ) :
    ∃ P : Finset (Leaves ℕ (d+1)),
      P.card ≤ (univ.filter fun p : Pattern d => weight d p ∈ range 4).card ∧
      ∀ x : Mask (d+1), (signatures (d+1) x).1 = flat (d+1) 7 →
        cost (d+1) x ≤ 3 → (signatures (d+1) x).2 ∈ P := by
  refine ⟨(univ.filter fun p : Pattern d => weight d p ∈ range 4).image (render d 7),
    card_image_le, ?_⟩
  intro x hf hc
  obtain ⟨p, hp, ep⟩ := encode d (occ (root (d+1) x)) (occ (root (d+1) x)) x hf
  rw [add_sub_cancel_right] at ep
  exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, mem_range.mpr
    (Nat.lt_succ_of_le (hp.le.trans hc))⟩, ep⟩

/-- The masks of cost at most three use at most 41665 rotated signatures. -/
theorem palette_three : ∃ P : Finset (Leaves ℕ 6), P.card ≤ 41665 ∧
    ∀ x ∈ masks, cost 6 x ≤ 3 → (signatures 6 x).2 ∈ P := by
  obtain ⟨P, hP, cover⟩ := render_three 5
  refine ⟨P, hP.trans three_patterns.le, ?_⟩
  simp only [masks, mem_filter, mem_univ, true_and]
  intro x hx
  exact cover x hx.2.1

/-- All admissible masks together use at most 654845 rotated signatures. -/
theorem palette_all : ∃ P : Finset (Leaves ℕ 6), P.card ≤ 654845 ∧
    ∀ x ∈ masks, (signatures 6 x).2 ∈ P := by
  obtain ⟨P, hP, cover⟩ := palette_for_filter 5 (fun x =>
    root 6 x ≤ 1 ∧ (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 130 ∧ cost 6 x ≤ 4)
    (fun _ h => ⟨h.2.1, h.2.2.2⟩)
  exact ⟨P, hP.trans small_patterns.le, cover⟩

#print axioms palette_three
#print axioms palette_all
end ProximityGap.McaAnchorLift
