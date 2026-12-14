/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.TwoAnchorListWitness

/-!
# A six-anchor locator family at quarter rate

The enumerator records how often a support has no further hit.
Each support is counted once at its last selected anchor.
-/

namespace ProximityGap.QuarterSixAnchors

open Finset

/-- A support has no later selected anchor. -/
def lastAt {α : Type*} (s : Finset α) (hits : α → Finset (Fin 6)) (a : Fin 6) : Finset α :=
  s.filter fun x => a ∈ hits x ∧ ∀ b ∈ hits x, b ≤ a

/-- The zero-later-hit bucket is the size of the union, even for sixfold overlaps. -/
theorem last_count {α : Type*} (s : Finset α) (hits : α → Finset (Fin 6))
    (h : ∀ x ∈ s, (hits x).Nonempty) :
    ∑ a : Fin 6, (lastAt s hits a).card = s.card := by
  classical
  have he : s = univ.biUnion (lastAt s hits) := by
    ext x
    constructor
    · intro hx
      refine mem_biUnion.mpr ⟨(hits x).max' (h x hx), mem_univ _, ?_⟩
      exact mem_filter.mpr ⟨hx, max'_mem _ _, fun b hb => le_max' _ _ hb⟩
    · intro hx
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp ha).1
  have hd : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (lastAt s hits) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨_, hax, hma⟩ := mem_filter.mp ha
    obtain ⟨_, hbx, hmb⟩ := mem_filter.mp hb
    exact hne (le_antisymm (hmb a hax) (hma b hbx))
  exact (card_biUnion hd).symm.trans (congrArg Finset.card he.symm)

/-- The per-mode gain, largest palette and lumped reservation checks. -/
theorem capacity :
    (5 * 2 ^ 24 + 1) / 7686 = 10914 ∧
    (1537 : ℕ) * 10914 ≤ 2 ^ 24 ∧
    (7686 : ℕ) * 10914 + (2 ^ 24 - 1) ≤ 6 * 2 ^ 24 ∧
    (2 : ℕ) ^ 30 - (17 * 2 ^ 24 + (2 ^ 24 - 1) + 10914) = 771741023 := by
  decide

/-- The first two moments fall short. The full multiplicity census succeeds. -/
theorem pair_margin :
    (430759057 + 430790985 + 430821263 + 430819238 + 212603016 + 237874653 : ℕ) -
      (499900 + 7788483 + 497386 + 87177 + 98725 + 499820 + 7817338 + 86954 + 98426 +
        497913 + 87107 + 98579 + 87380 + 98910 + 8025309) = 2147298805 ∧
    2147298805 + 146723 + 3 * 11880 + 6 * 742 + 10 * 203 = (2147487650 : ℕ) ∧
    (2147487650 : ℕ) = 2 ^ 31 + 4002 ∧ 771741023 + 361 = (771741384 : ℕ) := by
  decide

open Code TwoAnchorListWitness

/-- The new radius follows from the unsigned support conditions, the last-hit
census and the palette sizes. These finite inputs are checked by the probe. -/
theorem list_at_radius {I J F : Type} [Fintype I] [Fintype J] [Nonempty J]
    [Field F]
    (hI : Fintype.card I = 64) (hJ : Fintype.card J = 16777216)
    (D : I × J ↪ F) (a : I ↪ F) (ha : ∀ i, a i ≠ 0)
    (hpowers : ∀ x, D x ^ Fintype.card J = a x.1)
    (reserve : Finset I) (hR : reserve.card = 6)
    (K : I → Finset F) (empty : ∀ i ∉ reserve, K i = ∅)
    (family : Finset (Finset I)) (c : F) (hits : Finset I → Finset (Fin 6))
    (hS : ∀ S ∈ family, S.card = 17 ∧ Disjoint S reserve)
    (hconst : ∀ S ∈ family, (locator a S).eval 0 = c)
    (hanchor : ∀ S ∈ family, ∃ i ∈ reserve, (locator a S).eval (a i) ∈ K i)
    (hc : ∀ i, (K i).card ≤ 1537) (ht : ∑ i ∈ reserve, (K i).card ≤ 7686)
    (hhit : ∀ S ∈ family, (hits S).Nonempty)
    (hcensus : ∑ i : Fin 6, (lastAt family hits i).card = 2147487650) :
    (2147487650 : ℕ∞) ≤
      Lambda (ReedSolomon.code D 268435456 : Set (I × J → F)) ((771741023 : ℝ) / 1073741824) := by
  classical
  have hcount : family.card = 2147487650 := (last_count family hits hhit).symm.trans hcensus
  have cap (i : I) : (K i).card * 10914 ≤ Fintype.card J := by
    have := hc i
    omega
  have total : (∑ i ∈ reserve, (K i).card * 10914) + (Fintype.card J - 1) ≤
      reserve.card * Fintype.card J := by
    rw [← sum_mul, hR]
    omega
  have h := locator_list_lower_many D a ha hpowers reserve K empty family c 16 10914
    (by decide) hS hconst hanchor cap total
  rw [hcount, Fintype.card_prod, hI, hJ] at h
  norm_num at h ⊢
  exact h

#print axioms list_at_radius
#print axioms last_count
#print axioms capacity
#print axioms pair_margin

end ProximityGap.QuarterSixAnchors
