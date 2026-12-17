/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lines of scaled triples in a sparse alphabet

A projective value triple with coordinates in S is a pair of quotients.
Under fixed row scales the possible pairs are on one normalized line.
The total number of ordered distinct pairs over all lines is at most |S|⁶.
-/

namespace ProximityGap.PaleySparseScales

open Finset

variable {F : Type*} [Field F]

def hits (l x : F × F) : Prop := l.1 * x.1 + l.2 * x.2 = 1

theorem recover {l m x y : F × F} (hn : x ≠ y)
    (hx : hits l x) (hy : hits l y) (hu : hits m x) (hv : hits m y) : l = m := by
  unfold hits at hx hy hu hv
  have h : x.1 * y.2 - x.2 * y.1 ≠ 0 := by
    intro he
    apply hn
    apply Prod.ext
    · linear_combination y.1 * hx - x.1 * hy + l.2 * he
    · linear_combination y.2 * hx - x.2 * hy - l.1 * he
  apply Prod.ext
  · apply mul_left_cancel₀ h
    linear_combination y.2 * hx - x.2 * hy - y.2 * hu + x.2 * hv
  · apply mul_left_cancel₀ h
    linear_combination x.1 * hy - y.1 * hx - x.1 * hv + y.1 * hu

variable [DecidableEq F]

def triples (S : Finset F) : Finset (F × F) :=
  (S ×ˢ S ×ˢ S).image fun t => (t.2.1 / t.1, t.2.2 / t.1)

def onLine (S : Finset F) (l : F × F) : Finset (F × F) :=
  (triples S).filter fun x => l.1 * x.1 + l.2 * x.2 = 1

theorem pair_budget (S : Finset F) (L : Finset (F × F)) :
    (∑ l ∈ L, (onLine S l).card * ((onLine S l).card - 1)) ≤ S.card ^ 6 := by
  have hd : (L : Set (F × F)).PairwiseDisjoint fun l => (onLine S l).offDiag := by
    intro l _ m _ hne
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hx, hy, h⟩ := mem_offDiag.mp hp
    obtain ⟨hu, hv, _⟩ := mem_offDiag.mp hq
    exact hne (recover h (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have hc : (triples S).card ≤ S.card ^ 3 := by
    unfold triples
    exact card_image_le.trans (by rw [card_product, card_product]; exact le_of_eq (by ring))
  simp_rw [Nat.mul_sub_one, ← offDiag_card]
  rw [← card_biUnion hd]
  apply le_trans (card_le_card (show _ ⊆ (triples S).offDiag from
    biUnion_subset.mpr fun _ _ => offDiag_mono (filter_subset _ _)))
  rw [offDiag_card]
  exact (Nat.sub_le _ _).trans
    ((Nat.mul_le_mul hc hc).trans (le_of_eq (by ring)))

#print axioms recover
#print axioms pair_budget

end ProximityGap.PaleySparseScales
