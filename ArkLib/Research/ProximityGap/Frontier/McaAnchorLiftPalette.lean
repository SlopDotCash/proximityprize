/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftBase

/-! # A palette for the rotated anchor

A flat original signature forces the last sibling differences to vanish. On the
remaining five levels, each sibling difference shifts the two rotated subtrees
in opposite directions. The first five coefficients of `(1 + 2X + 2X²)^31`
therefore bound the palette for cost at most four.
-/

set_option autoImplicit false

namespace ProximityGap.McaAnchorLift
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget
open scoped Classical

/-- A digit encodes the right occupancy minus the left occupancy, biased by two. -/
private def Pattern : ℕ → Type
  | 0 => Unit
  | d+1 => Fin 5 × Pattern d × Pattern d

private instance patternFintype : (d : ℕ) → Fintype (Pattern d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => let _ := patternFintype d
           inferInstanceAs (Fintype (Fin 5 × Pattern d × Pattern d))

private def digitCost (i : Fin 5) : ℕ := (2 - i.val) + (i.val - 2)

private def weight : (d : ℕ) → Pattern d → ℕ
  | 0, _ => 0
  | d+1, (i,l,r) => digitCost i + (weight d l + weight d r)

/-- The running value is the target plus the rotated minus original path sum. -/
private def render : (d : ℕ) → ℤ → Pattern d → Leaves ℕ (d+1)
  | 0, z, _ => flat 1 z.toNat
  | d+1, z, (i,l,r) =>
    (render d (z + i.val - 2) l, render d (z + 2 - i.val) r)

private theorem encode (d x y : ℕ) (m : Mask (d+1))
    (h : (traces (d+1) x y m).1 = flat (d+1) 7) :
    ∃ p : Pattern d, weight d p = cost (d+1) m ∧
      render d (7 + (y : ℤ) - x) p = (traces (d+1) x y m).2 := by
  induction d generalizing x y with
  | zero =>
    rcases m with ⟨_,l,r⟩
    change (x + occ l, x + occ r) = (7, 7) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    refine ⟨(), ?_, ?_⟩
    · change 0 = (occ l - occ r + (occ r - occ l)) + (0 + 0)
      omega
    · change ((7 + (y : ℤ) - x).toNat, (7 + (y : ℤ) - x).toNat) =
        (y + occ r, y + occ l)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  | succ d ih =>
    rcases m with ⟨_,l,r⟩
    let a := occ (root (d+1) l)
    let b := occ (root (d+1) r)
    change ((traces (d+1) (x+a) (y+b) l).1, (traces (d+1) (x+b) (y+a) r).1) =
      (flat (d+1) 7, flat (d+1) 7) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    obtain ⟨p,hp,ep⟩ := ih _ _ l hl
    obtain ⟨q,hq,eq⟩ := ih _ _ r hr
    have bound : ∀ c : Choice, occ c ≤ 2 := by decide
    have ha : a ≤ 2 := bound _
    have hb : b ≤ 2 := bound _
    let i : Fin 5 := ⟨2 + b - a, by omega⟩
    refine ⟨(i,p,q), ?_, ?_⟩
    · change digitCost i + (weight d p + weight d q) =
        (a - b + (b - a)) + (cost (d+1) l + cost (d+1) r)
      rw [hp, hq]
      dsimp only [digitCost, i]
      omega
    · change (render d (7 + (y : ℤ) - x + i.val - 2) p,
        render d (7 + (y : ℤ) - x + 2 - i.val) q) =
        ((traces (d+1) (x+a) (y+b) l).2, (traces (d+1) (x+b) (y+a) r).2)
      rw [← ep, ← eq]
      dsimp only [i]
      congr 2 <;> omega

private theorem digit_mass (B : ℕ) :
    (∑ i : Fin 5, B ^ digitCost i) = 1 + 2*B + 2*B^2 := by
  rw [Fin.sum_univ_five]
  change B^2 + B^1 + B^0 + B^1 + B^2 = _
  ring

private theorem pattern_mass (d B : ℕ) :
    (∑ p : Pattern d, B ^ weight d p) = (1 + 2*B + 2*B^2) ^ (2^d - 1) := by
  induction d with
  | zero =>
    change (∑ _ : Unit, B ^ 0) = _
    simp
  | succ d ih =>
    change (∑ u : Fin 5 × Pattern d × Pattern d,
      B ^ (digitCost u.1 + (weight d u.2.1 + weight d u.2.2))) = _
    have e : 2^(d+1) - 1 = 1 + ((2^d - 1) + (2^d - 1)) := by
      rw [pow_succ]
      have : 0 < 2^d := by positivity
      omega
    rw [e, pow_add, pow_add, pow_one, ← ih, ← digit_mass]
    simp only [Fintype.sum_prod_type, pow_add, ← mul_sum, ← sum_mul]

/-- A radix larger than the entire pattern space makes all coefficients carry-free. -/
private theorem pattern_count (d B : ℕ) (hB : 5 ^ (2^d - 1) < B) :
    (univ.filter fun p : Pattern d => weight d p ∈ range 5).card =
      ∑ k ∈ range 5, (1 + 2*B + 2*B^2) ^ (2^d - 1) / B^k % B := by
  have room : (univ : Finset (Pattern d)).card < B := by
    have h := pattern_mass d 1
    simp only [one_pow, sum_const, smul_eq_mul, mul_one] at h
    rw [h]
    exact hB
  rw [← sum_card_fiberwise_eq_card_filter univ (range 5) (weight d)]
  apply sum_congr rfl
  intro k _
  rw [← digit_count univ (weight d) B k room, pattern_mass]

private theorem small_patterns :
    (univ.filter fun p : Pattern 5 => weight 5 p ∈ range 5).card = 654845 := by
  refine (pattern_count 5 (5^31 + 1) (by decide)).trans ?_
  simp only [sum_range_succ, sum_range_zero]
  decide +kernel

private theorem palette_for_filter (d : ℕ) (f : Mask (d+1) → Prop) [DecidablePred f]
    (h : ∀ m, f m → (signatures (d+1) m).1 = flat (d+1) 7 ∧ cost (d+1) m ≤ 4) :
    ∃ P : Finset (Leaves ℕ (d+1)),
      P.card ≤ (univ.filter fun p : Pattern d => weight d p ∈ range 5).card ∧
      ∀ m ∈ univ.filter f, (signatures (d+1) m).2 ∈ P := by
  refine ⟨(univ.filter fun p : Pattern d => weight d p ∈ range 5).image (render d 7),
    card_image_le, ?_⟩
  intro m hm
  obtain ⟨hf,hc⟩ := h m (mem_filter.mp hm).2
  obtain ⟨p,hp,ep⟩ := encode d (occ (root (d+1) m)) (occ (root (d+1) m)) m hf
  rw [add_sub_cancel_right] at ep
  exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, mem_range.mpr (by omega)⟩, ep⟩

/-- Every admissible rotated signature lies in a palette of at most 699050 entries. -/
theorem palette_upper : ∃ P : Finset (Leaves ℕ 6), P.card ≤ 699050 ∧
    ∀ m ∈ masks, (signatures 6 m).2 ∈ P := by
  obtain ⟨P,hP,cover⟩ := palette_for_filter 5 (fun m =>
    root 6 m ≤ 1 ∧ (signatures 6 m).1 = flat 6 7 ∧ count 6 m = 130 ∧ cost 6 m ≤ 4)
    (fun _ h => ⟨h.2.1, h.2.2.2⟩)
  exact ⟨P, hP.trans (small_patterns.le.trans (by decide)), cover⟩

#print axioms palette_upper
end ProximityGap.McaAnchorLift
