/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.PolePalette
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeTwoAnchor

/-! # From the pole construction to a closed list bound -/

namespace ProximityGap.PolePalette

open Finset Polynomial Code

variable {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Field F]

/-- Common values at zero and one supply the reference polynomial automatically. -/
theorem lower (D : I × J ↪ F) (a : I ↪ F) (p m : I) (hp : a p = 1) (hne : m ≠ p)
    (ha : ∀ i, a i ≠ 0) {h b g : ℕ} (hj : Fintype.card J = h) (hh : 0 < h) (hb : 0 < b)
    (powers : ∀ i j, D (i,j) ^ h = a i)
    (family : Finset (Finset I)) (hneF : family.Nonempty) (c v : F)
    (palette : Finset F) (cap : palette.card * g ≤ h)
    (data : ∀ S ∈ family, S.card = b+2 ∧ p ∉ S ∧ m ∉ S ∧
      (loc a S).eval 0 = c ∧ (loc a S).eval 1 = v ∧ (loc a S).eval (a m) ∈ palette) :
    (family.card : ℕ∞) ≤ Lambda (ReedSolomon.code D (b * h) : Set (I × J → F))
      (((Fintype.card (I × J) - ((b + 2) * h + (h - 1) + g) : ℕ) : ℝ) /
        Fintype.card (I × J)) := by
  classical
  obtain ⟨T, hT⟩ := hneF
  obtain ⟨sz, -, -, h0, h1, -⟩ := data T hT
  have hr : (loc a T).IsMonicOfDegree (b + 2) :=
    ⟨by simpa [loc] using sz, monic_prod_X_sub_C _ _⟩
  obtain ⟨w, P, hinj, hag⟩ := realize D a p m hp hne ha hj hh hb powers family
    (loc a T) hr palette cap (by rw [h0, h1]; exact data)
  let word (S : Finset I) (x : I × J) := (P S).eval (D x)
  have hmemb : (↑(family.image word) : Set (I × J → F)) ⊆ closeCodewordsRel
      (ReedSolomon.code D (b * h) : Set (I × J → F)) w
      (((Fintype.card (I × J) - ((b + 2) * h + (h - 1) + g) : ℕ) : ℝ) /
        Fintype.card (I × J)) := by
    rw [← closeCodewords_eq_closeCodewordsRel]
    intro u hu
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hu
    obtain ⟨hd, hm⟩ := hag S hS
    refine ⟨ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (P S) hd (fun _ => rfl), ?_⟩
    rw [mem_hammingBall_iff]
    change (univ.filter fun x => w x ≠ word S x).card ≤ _
    have heq : (univ.filter fun x => w x ≠ word S x) =
        (univ : Finset (I × J)) \ (univ.filter fun x => word S x = w x) := by
      ext x
      simp [eq_comm]
    rw [heq, card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.sub_le_sub_left hm _
  have bound := encard_le_Lambda_of_subset_closeCodewordsRel hmemb
  rwa [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn hinj] at bound

#print axioms lower

end ProximityGap.PolePalette
