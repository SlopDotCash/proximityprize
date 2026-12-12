/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Covers from the intercepts of one slope

A single rich intercept bounds the size of the entire set of intercepts.
For a greedy cover of a directed graph, charge edges to the earlier endpoint.
-/

namespace ProximityGap.PaleyInterceptCover

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- Intercepts realized by pairs of points in X at slope c. -/
def intercepts (X : Finset F) (c : F) : Finset F :=
  (X ×ˢ X).image fun xy => xy.1 - c * xy.2

/-- Each intercept has a chosen representative. Add to this representative
any pair on the fixed line of intercept t. Subtracting t from the resulting
intercept recovers the chosen representative, then the pair on the line. -/
theorem intercept_size (X : Finset F) (c t : F) :
    (intercepts X c).card * (X.filter fun x => c * x + t ∈ X).card ≤
      ((X ×ˢ X).image fun xy => xy.1 + xy.2).card ^ 2 := by
  classical
  let Y := (X ×ˢ X).image fun xy => xy.1 + xy.2
  let W := X.filter fun x => c * x + t ∈ X
  let Q := intercepts X c
  have rep (s : F) : ∃ a : F × F, s ∈ Q → a ∈ X ×ˢ X ∧ a.1 - c * a.2 = s := by
    by_cases hs : s ∈ Q
    · obtain ⟨a, ha, he⟩ := mem_image.mp hs
      exact ⟨a, fun _ => ⟨ha, he⟩⟩
    · exact ⟨(0, 0), fun h => (hs h).elim⟩
  choose a ha using rep
  let f (z : F × F) := ((a z.1).1 + (c * z.2 + t), (a z.1).2 + z.2)
  have mapinto (z : F × F) (hz : z ∈ Q ×ˢ W) : f z ∈ Y ×ˢ Y := by
    obtain ⟨hs, hx⟩ := mem_product.mp hz
    obtain ⟨hu, hv⟩ := mem_product.mp (ha z.1 hs).1
    obtain ⟨hw, hp⟩ := mem_filter.mp hx
    exact mem_product.mpr
      ⟨mem_image.mpr ⟨((a z.1).1, c * z.2 + t), mem_product.mpr ⟨hu, hp⟩, rfl⟩,
       mem_image.mpr ⟨((a z.1).2, z.2), mem_product.mpr ⟨hv, hw⟩, rfl⟩⟩
  have recover (z : F × F) (hz : z ∈ Q ×ˢ W) :
      (f z).1 - c * (f z).2 - t = z.1 := by
    calc
      _ = (a z.1).1 - c * (a z.1).2 := by dsimp [f]; ring
      _ = _ := (ha z.1 (mem_product.mp hz).1).2
  change Q.card * W.card ≤ Y.card ^ 2
  rw [sq, ← card_product, ← card_product]
  refine card_le_card_of_injOn f mapinto ?_
  intro z hz w hw e
  have hs : z.1 = w.1 := by rw [← recover z hz, e, recover w hw]
  have he := congrArg Prod.snd e
  change (a z.1).2 + z.2 = (a w.1).2 + w.2 at he
  rw [hs] at he
  exact Prod.ext hs (add_left_cancel he)

variable {α : Type*}

/-- The stage of a vertex is the index of its piece in a greedy removal.
The hypotheses bound both degrees on vertices still present at that stage.
The sum of the piece sizes over the vertices is the sum of their squares. -/
theorem charge_edges (B : Finset α) (edge : α → α → ℕ) (stage cost : α → ℕ)
    (hout : ∀ x ∈ B, (∑ y ∈ B, if stage x ≤ stage y then edge x y else 0) ≤ cost x)
    (hin : ∀ x ∈ B, (∑ y ∈ B, if stage x ≤ stage y then edge y x else 0) ≤ cost x) :
    (∑ x ∈ B, ∑ y ∈ B, edge x y) ≤ 2 * ∑ x ∈ B, cost x := by
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B,
        ((if stage x ≤ stage y then edge x y else 0) +
         (if stage y ≤ stage x then edge x y else 0)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rcases le_total (stage x) (stage y) with h | h
      · rw [ite_eq_left h]
        exact Nat.le_add_right _ _
      · rw [ite_eq_left h]
        exact Nat.le_add_left _ _
    _ ≤ _ := by
      simp_rw [sum_add_distrib]
      rw [two_mul]
      refine Nat.add_le_add (sum_le_sum hout) ?_
      rw [sum_comm]
      exact sum_le_sum hin

#print axioms intercept_size
#print axioms charge_edges

end ProximityGap.PaleyInterceptCover
