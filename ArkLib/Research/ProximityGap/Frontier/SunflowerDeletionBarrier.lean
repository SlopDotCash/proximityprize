/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Sunflowers require deletions at every double-hit site

The cardinal bound allows unequal original and cropped sizes. The production
constants support the written probabilistic obstruction in
`sunflower-determinant-barrier.md`; that existence theorem is not formalized here.
-/
set_option autoImplicit false
namespace ProximityGap.SunflowerDeletionBarrier
open Finset
variable {α : Type*} [DecidableEq α]

/-- Sites belonging to exactly two members of a triple. -/
def doubleHits (A B C : Finset α) : Finset α :=
  ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) ∪ ((B ∩ C) \ A)

theorem doubleHits_empty_iff (A B C : Finset α) :
    doubleHits A B C = ∅ ↔ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C := by
  simp only [doubleHits, Finset.ext_iff, mem_union, mem_sdiff, mem_inter,
    notMem_empty, iff_false]
  constructor
  · intro h
    constructor <;> intro x <;> have := h x <;> tauto
  · rintro ⟨h₁, h₂⟩ x
    have := h₁ x
    have := h₂ x
    tauto

/-- Cropping cannot destroy a double-hit site without deleting a membership. -/
theorem doubleHits_subset_deletions (A B C A' B' C' : Finset α)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hC : C' ⊆ C)
    (hflower : doubleHits A' B' C' = ∅) :
    doubleHits A B C ⊆ (A \ A') ∪ (B \ B') ∪ (C \ C') := by
  intro x hx
  have hn : x ∉ doubleHits A' B' C' := by rw [hflower]; simp
  have ha := @hA x
  have hb := @hB x
  have hc := @hC x
  simp only [doubleHits, mem_union, mem_sdiff, mem_inter] at *
  tauto

/-- Nonuniform deletion cost: no equal-size or equal-intersection assumption. -/
theorem sunflower_deletion_cost (A B C A' B' C' : Finset α)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hC : C' ⊆ C)
    (hflower : A' ∩ B' = A' ∩ C' ∧ A' ∩ B' = B' ∩ C') :
    (doubleHits A B C).card ≤
      (A.card - A'.card) + (B.card - B'.card) + (C.card - C'.card) := by
  have hs := card_le_card (doubleHits_subset_deletions A B C A' B' C'
    hA hB hC
    ((doubleHits_empty_iff A' B' C').mpr hflower))
  have h₁ := card_union_le ((A \ A') ∪ (B \ B')) (C \ C')
  have h₂ := card_union_le (A \ A') (B \ B')
  rw [card_sdiff_of_subset hC] at h₁
  rw [card_sdiff_of_subset hA, card_sdiff_of_subset hB] at h₂
  omega

theorem no_sunflower_of_deletion_budget (A B C A' B' C' : Finset α)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hC : C' ⊆ C)
    (hbudget : (A.card - A'.card) + (B.card - B'.card) +
      (C.card - C'.card) < (doubleHits A B C).card) :
    ¬ (A' ∩ B' = A' ∩ C' ∧ A' ∩ B' = B' ∩ C') := by
  intro h
  exact (Nat.not_lt_of_ge (sunflower_deletion_cost A B C A' B' C' hA hB hC h))
    hbudget

/-- A uniform corollary, useful when cropping a random family to an exact size. -/
theorem no_sunflower_of_uniform_budget (A B C A' B' C' : Finset α)
    (hA : A' ⊆ A) (hB : B' ⊆ B) (hC : C' ⊆ C) (U t : ℕ)
    (hAU : A.card ≤ U) (hBU : B.card ≤ U) (hCU : C.card ≤ U)
    (htA : t ≤ A'.card) (htB : t ≤ B'.card) (htC : t ≤ C'.card)
    (hbudget : 3 * (U - t) < (doubleHits A B C).card) :
    ¬ (A' ∩ B' = A' ∩ C' ∧ A' ∩ B' = B' ∩ C') := by
  apply no_sunflower_of_deletion_budget A B C A' B' C' hA hB hC
  omega

/-- The deletion lower bound is attained if the three crop sizes are unrestricted.
This does not assert attainability when all three sizes are prescribed. -/
theorem exists_sunflower_at_deletion_cost (A B C : Finset α) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C,
      (A' ∩ B' = A' ∩ C' ∧ A' ∩ B' = B' ∩ C') ∧
      (A.card - A'.card) + (B.card - B'.card) + (C.card - C'.card) =
        (doubleHits A B C).card := by
  let A' := A \ ((B \ C) ∪ (C \ B))
  let B' := B \ (C \ A)
  have hA : A' ⊆ A := sdiff_subset
  have hB : B' ⊆ B := sdiff_subset
  refine ⟨A', hA, B', hB, C, Subset.rfl, ?_, ?_⟩
  · constructor <;> ext x <;>
      simp only [A', B', mem_inter, mem_sdiff, mem_union] <;> tauto
  · have hAd : A \ A' = ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) := by
      ext x
      simp only [A', mem_inter, mem_sdiff, mem_union]
      tauto
    have hBd : B \ B' = (B ∩ C) \ A := by
      ext x
      simp only [B', mem_inter, mem_sdiff]
      tauto
    have hd : Disjoint (A \ A') (B \ B') := by
      rw [hAd, hBd]
      apply disjoint_left.mpr
      intro x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hu : (A \ A') ∪ (B \ B') = doubleHits A B C := by
      rw [hAd, hBd]
      rfl
    have hc := card_union_of_disjoint hd
    rw [hu, card_sdiff_of_subset hA, card_sdiff_of_subset hB] at hc
    omega

/-- The two-row exact exponential moment as a polynomial in hit density. -/
def twoRowMoment (b : ℚ) : ℚ := 1 + 2*b^3 + 3*b^4 - 6*b^5 + 4*b^6

theorem twoRowMoment_expansion (b : ℚ) :
    twoRowMoment b =
      1 + (2*b^3 - b^6 + 3*b^4*(1-b)^2) + 2*b^6 := by
  unfold twoRowMoment
  ring

/-- Each entry is `(rate denominator, Bernoulli numerator, denominator)`. -/
theorem production_gaps :
    (1/2 : ℚ) - (11/16)^2 ≥ 1/128 ∧
    (1/4 : ℚ) - (15/32)^2 ≥ 1/128 ∧
    (1/8 : ℚ) - (5/16)^2 ≥ 1/128 ∧
    (1/16 : ℚ) - (7/32)^2 ≥ 1/128 ∧
    3*(11/16 : ℚ)^2*(1-11/16) - 3/32 ≥ 1/64 ∧
    3*(15/32 : ℚ)^2*(1-15/32) - 3/32 ≥ 1/64 ∧
    3*(5/16 : ℚ)^2*(1-5/16) - 3/32 ≥ 1/64 ∧
    3*(7/32 : ℚ)^2*(1-7/32) - 3/32 ≥ 1/64 := by norm_num

/-- The strict lower endpoint is essential for the deletion argument. -/
theorem crop_margin (b t : ℚ) (ht : b - 15 / 512 < t) :
    3 * ((b + 1/512) - t) < 3/32 := by linarith

/-- The factor controlling the large-order rectangle tail decreases by two. -/
theorem tail_ratio (r : ℚ) (hr : 64 ≤ r) :
    3 * (r+3) * (r+4) < 4 * (r+1) * (r+2) := by nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem tail_base_constants :
    2*65*66*(3/4 : ℚ)^34 < 1/2 ∧
    2*66*67*(3/4 : ℚ)^34 < 1/2 ∧
    (2 : ℚ)^192*(3/4)^1089 < 1/4 ∧
    (2 : ℚ)^195*(3/4)^1089 < 1/4 ∧
    64*(3/4 : ℚ)^67 < 1 := by
  have hp : (3/4 : ℚ)^1089 = ((3/4 : ℚ)^33)^33 := by rw [← pow_mul]
  rw [hp]
  norm_num

theorem moment_envelope (r A B : ℚ) (hr : 64 ≤ r)
    (_hA : 0 ≤ A) (hA' : A ≤ 1 / 2) (hB : B ≤ 1 / 4) :
    1 + A / ((r+2)*(1-A)) + B < 3/2 := by
  have hden : 0 < (r+2)*(1-A) := mul_pos (by linarith) (by linarith)
  have hf : A / ((r+2)*(1-A)) < 1/4 := by
    apply (div_lt_iff₀ hden).mpr
    have : 0 ≤ (r-64)*(1-A) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  linarith

/-- Uniform arithmetic used with the read-r product inequality, for every
large determinant order in the stated interval. -/
theorem ordinary_order_tail (r q : ℚ) (hr : 64 ≤ r) (hR : r ≤ 256)
    (hq : 0 < q) (hq' : q ≤ 16) :
    50331392 ≤ 1073741824 / q - r - 1073741824 / r := by
  have hp : 0 < r := by linarith
  have ha : (67108864 : ℚ) ≤ 1073741824 / q := by
    apply (le_div_iff₀ hq).mpr
    linarith
  have hb : (1073741824 : ℚ) / r ≤ 16777216 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  linarith

/-- The rectangle area pays for a growing exponential tilt. -/
theorem rectangle_area (r s d : ℚ) (hd : d ≤ s) (hs : s ≤ r + 1) :
    d*(r+1) ≤ s*(r+1+d-s) := by
  have h := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hs)
  nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem tilted_base_constants :
    2*257*258*(7/8 : ℚ)^130 < 1/2 ∧
    2*258*259*(7/8 : ℚ)^130 < 1/2 ∧
    (2 : ℚ)^768*(7/8)^16641 < 1/4 ∧
    (2 : ℚ)^771*(7/8)^16641 < 1/4 ∧
    64*(7/8 : ℚ)^259 < 1 ∧ (2 : ℚ) < (7/6)^8 := by
  have hp : (7/8 : ℚ)^16641 = ((7/8 : ℚ)^129)^129 := by rw [← pow_mul]
  have h₂ : (2 : ℚ)^768 = ((2 : ℚ)^192)^4 := by rw [← pow_mul]
  have h₃ : (2 : ℚ)^771 = ((2 : ℚ)^257)^3 := by rw [← pow_mul]
  have h₄ : (7/8 : ℚ)^259 = ((7/8 : ℚ)^37)^7 := by rw [← pow_mul]
  rw [hp, h₂, h₃, h₄]
  norm_num [show (257 : ℕ) = 256+1 by rfl, pow_succ]

theorem tilted_tail_ratio (r : ℚ) (hr : 256 ≤ r) :
    7*(r+3)*(r+4) < 8*(r+1)*(r+2) := by nlinarith

/-- Per-order exponent after the growing tilt, uniform to within 2048 of k. -/
theorem tilted_order_tail (r k : ℚ) (hr : 256 ≤ r)
    (hk : 67108864 ≤ k) (hR : r + 2048 ≤ k) :
    192 ≤ (k-r)/8 - 1073741824/r^2 := by
  have hp : 0 < r^2 := sq_pos_of_pos (by linarith)
  by_cases hs : r ≤ 4096
  · have hb : (1073741824 : ℚ)/r^2 ≤ 16384 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith
    linarith
  · have hb : (1073741824 : ℚ)/r^2 ≤ 64 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith
    linarith

/-- Event-count exponents are separate from the probabilistic existence proof. -/
theorem production_event_exponents :
    6 + 129*64 + 30*63 = (10152 : ℕ) ∧
    1800000 - 10152 = (1789848 : ℕ) ∧
    8192 - 130 = (8062 : ℕ) ∧
    8 + 129*256 + 30*255 = (40682 : ℕ) ∧
    50331392 - 40682 = (50290710 : ℕ) ∧
    33*256 - 129 - 29 = (8290 : ℕ) := by norm_num

#print axioms doubleHits_empty_iff
#print axioms doubleHits_subset_deletions
#print axioms sunflower_deletion_cost
#print axioms no_sunflower_of_deletion_budget
#print axioms no_sunflower_of_uniform_budget
#print axioms exists_sunflower_at_deletion_cost
#print axioms ordinary_order_tail
#print axioms rectangle_area
#print axioms tilted_base_constants
#print axioms tilted_tail_ratio
#print axioms tilted_order_tail
#print axioms production_event_exponents
#print axioms twoRowMoment_expansion
#print axioms production_gaps
#print axioms crop_margin
#print axioms tail_ratio
#print axioms tail_base_constants
#print axioms moment_envelope
end ProximityGap.SunflowerDeletionBarrier
