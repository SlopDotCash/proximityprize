/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineFourDirections

/-! # A unique directed difference in every four-element set

The normalized algebraic certificate uses only field arithmetic and excludes
characteristics two, three, five and seven. Every certificate is checked by
Lean's kernel through `linear_combination`.
-/

set_option autoImplicit false

namespace ProximityGap.FourPointDifferences
open ProximityGap.AffineFourDirections
variable {F : Type*} [Field F] [DecidableEq F]

/-- Every nonzero directed difference has a second ordered representation. -/
def AllRepeated (S : Finset F) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    ∃ c ∈ S, ∃ d ∈ S, c - d = a - b ∧ c ≠ a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Explicit affine normalization to `{0,1,x,y}`. -/
theorem normalized_not_all_repeated (x y : F)
    (h0x : (0 : F) ≠ x) (h0y : (0 : F) ≠ y)
    (h1x : (1 : F) ≠ x) (h1y : (1 : F) ≠ y) (hxy : x ≠ y)
    (hsmall : ∀ n : ℕ, 0 < n → n ≤ 8 → (n : F) ≠ 0)
    (h : AllRepeated {0,1,x,y}) : False := by
  obtain ⟨c, hc, d, hd, e0, hne0⟩ := h (0 : F) (by simp) (1 : F) (by simp) (zero_ne_one)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
  rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
    rw [hc, hd] at e0 <;> rw [hc] at hne0 <;> clear c d hc hd
  · exact hne0 rfl
  · exact hne0 rfl
  · exact hne0 rfl
  · exact hne0 rfl
  · apply hsmall 2 (by decide) (by decide)
    linear_combination (1) * e0
  · apply hsmall 1 (by decide) (by decide)
    linear_combination (1) * e0
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) x (by simp) (h0x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · apply hsmall 3 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (0 : F) (by simp) y (by simp) (h0y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
    · apply hsmall 4 (by decide) (by decide)
      linear_combination (2) * e0 + (1) * e1
    · apply hsmall 3 (by decide) (by decide)
      linear_combination (2) * e0 + (1) * e1
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (0 : F) (by simp) y (by simp) (h0y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 8 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h x (by simp) y (by simp) (hxy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) x (by simp) (h0x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h x (by simp) y (by simp) (hxy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h1x)
      linear_combination (1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (0 : F) (by simp) y (by simp) (h0y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e1 + (2) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (4) * e0 + (1) * e1 + (2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h1x)
      linear_combination (1) * e0 + (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h x (by simp) y (by simp) (hxy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (1) * e2
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) y (by simp) (h0y)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr hxy)
      linear_combination (1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h1y)
      linear_combination (1) * e0 + (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h x (by simp) y (by simp) (hxy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (-1) * e1 + (1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (-2) * e1 + (1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (-2) * e1 + (1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (-2) * e1 + (1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-2) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (4) * e0 + (-1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e1 + (-2) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (-1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
  · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
    linear_combination (-1) * e0
  · apply hsmall 1 (by decide) (by decide)
    linear_combination (1) * e0
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) y (by simp) (h0y)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (4) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) x (by simp) (h0x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr hxy)
      linear_combination (-1) * e0 + (1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (4) * e0 + (-1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) x (by simp) (h1x)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e0 + (1) * e1 + (-2) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 7 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h1x)
      linear_combination (1) * e0 + (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h x (by simp) y (by simp) (hxy)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (-2) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (-2) * e1 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e1 + (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (-1) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (-2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (-1) * e1 + (-1) * e2
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
  · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
    linear_combination (-1) * e0
  · obtain ⟨c, hc, d, hd, e1, hne1⟩ := h (0 : F) (by simp) x (by simp) (h0x)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
      rw [hc, hd] at e1 <;> rw [hc] at hne1 <;> clear c d hc hd
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · exact hne1 rfl
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (2) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · apply hsmall 1 (by decide) (by decide)
      linear_combination (1) * e1
    · apply hsmall 2 (by decide) (by decide)
      linear_combination (1) * e0 + (1) * e1
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (4) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-2) * e2
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 6 (by decide) (by decide)
        linear_combination (4) * e0 + (2) * e1 + (-1) * e2
      · apply hsmall 4 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (2) * e0 + (1) * e1 + (-1) * e2
    · obtain ⟨c, hc, d, hd, e2, hne2⟩ := h (1 : F) (by simp) y (by simp) (h1y)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with hc | hc | hc | hc <;> rcases hd with hd | hd | hd | hd <;>
        rw [hc, hd] at e2 <;> rw [hc] at hne2 <;> clear c d hc hd
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (-1) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e2
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · exact hne2 rfl
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 1 (by decide) (by decide)
        linear_combination (-1) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 2 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-1) * e2
      · apply hsmall 5 (by decide) (by decide)
        linear_combination (3) * e0 + (1) * e1 + (-2) * e2
      · apply hsmall 3 (by decide) (by decide)
        linear_combination (1) * e0 + (1) * e1 + (-2) * e2
    · apply mul_ne_zero (hsmall 2 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e0 + (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0y)
      linear_combination (-1) * e1
    · apply mul_ne_zero (hsmall 1 (by decide) (by decide)) (sub_ne_zero.mpr h0x)
      linear_combination (-1) * e1
  · apply hsmall 1 (by decide) (by decide)
    linear_combination (1) * e0

/-- Repeated differences are preserved by an injective affine map. -/
theorem AllRepeated.affine_image {S : Finset F} (h : AllRepeated S)
    (f : F → F) (hf : Function.Injective f) (t : F)
    (hlin : ∀ a b, f a - f b = t * (a-b)) : AllRepeated (S.image f) := by
  intro a ha b hb hab
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c,hc,d,hd,he,hne⟩ := h u hu v hv (fun h => hab (congrArg f h))
  refine ⟨f c,Finset.mem_image.mpr ⟨c,hc,rfl⟩,
    f d,Finset.mem_image.mpr ⟨d,hd,rfl⟩,?_,hf.ne hne⟩
  rw [hlin,hlin,he]

/-- No four-element set can have every nonzero difference repeated. -/
theorem not_all_repeated (S : Finset F) (hS : S.card = 4)
    (hsmall : ∀ n : ℕ, 0 < n → n ≤ 8 → (n : F) ≠ 0) : ¬AllRepeated S := by
  intro h
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hS
  let f : F → F := fun x => (x-a)/(b-a)
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hf : Function.Injective f := by
    intro x y he
    have he' : x-a=y-a := (div_left_inj₀ hba).mp he
    exact sub_left_injective he'
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f,hba]
  have hT : ({a,b,c,d} : Finset F).image f = {0,1,f c,f d} := by
    simp [hfa,hfb]
  have hr := h.affine_image f hf (1/(b-a)) (by intro x y; dsimp [f]; ring)
  rw [hT] at hr
  exact normalized_not_all_repeated (f c) (f d)
    (by simpa [hfa] using hf.ne hac) (by simpa [hfa] using hf.ne had)
    (by simpa [hfb] using hf.ne hbc) (by simpa [hfb] using hf.ne hbd)
    (hf.ne hcd) hsmall hr

/-- A nonzero directed difference of a four-element set has exactly one
ordered representation. This quantifies over arbitrary fields and sets. -/
theorem exists_unique_difference (S : Finset F) (hS : S.card = 4)
    (hsmall : ∀ n : ℕ, 0 < n → n ≤ 8 → (n : F) ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ c ∈ S, ∀ d ∈ S, c-d=a-b → c=a ∧ d=b := by
  have hn := not_all_repeated S hS hsmall
  unfold AllRepeated at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hab,hu⟩ := hn
  refine ⟨a,ha,b,hb,hab,?_⟩
  intro c hc d hd he
  have hca : c=a := hu c hc d hd he
  exact ⟨hca,by linear_combination hca - he⟩

omit [DecidableEq F] in
/-- Characteristic zero, or prime characteristic greater than seven,
supplies the exact small-integer nonvanishing used in the certificate. -/
theorem small_casts_ne_zero (p : ℕ) [CharP F p] (hp : p=0 ∨ 7<p) :
    ∀ n : ℕ, 0<n → n≤8 → (n : F) ≠ 0 := by
  intro n hn hn8 hz
  have hd := (CharP.cast_eq_zero_iff F p n).mp hz
  rcases hp with hp | hp
  · rw [hp,zero_dvd_iff] at hd
    omega
  · have hpn := Nat.le_of_dvd hn hd
    have hn8' : n=8 := by omega
    have hp8 : p=8 := by omega
    have htwo : (2 : F) ≠ 0 := by
      intro htwo
      have hdiv := (CharP.cast_eq_zero_iff F p 2).mp htwo
      have := Nat.le_of_dvd (by decide : 0<2) hdiv
      omega
    have h8 : (8 : F) ≠ 0 := by
      convert mul_ne_zero htwo (mul_ne_zero htwo htwo) using 1; ring
    exact h8 (by simpa [hn8'] using hz)

/-- The characteristic range in the geometric application, without a
prime-field restriction. -/
theorem exists_unique_difference_of_char (p : ℕ) [CharP F p]
    (hp : p=0 ∨ 7<p) (S : Finset F) (hS : S.card=4) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ c ∈ S, ∀ d ∈ S, c-d=a-b → c=a ∧ d=b :=
  exists_unique_difference S hS (small_casts_ne_zero p hp)

#print axioms normalized_not_all_repeated
#print axioms exists_unique_difference
#print axioms exists_unique_difference_of_char
end ProximityGap.FourPointDifferences
