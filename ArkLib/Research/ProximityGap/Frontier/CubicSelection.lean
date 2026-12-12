/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicTreeCount
import ArkLib.Research.ProximityGap.Frontier.CubicNodeLabels

/-! # Selected nodes of the binary locator tree

A selection bit at the root and two selections in the child trees determine a
finite set of nodes. Recovering each part from membership gives injectivity.
-/

namespace ProximityGap.CubicSelection

open Finset ProximityGap.CubicTreeCount ProximityGap.CubicNodeLabels

private def child {α : Type} (b : Bool) : α ↪ Option (Bool × α) where
  toFun x := some (b, x)
  inj' := by intro x y h; simpa using h

private theorem child_apply {α : Type} (b : Bool) (x : α) :
    child b x = some (b, x) := rfl

private def root {α : Type} (b : Bool) : Finset (Option (Bool × α)) :=
  if b then {none} else ∅

private def join {α : Type} (b : Bool) (l r : Finset α) : Finset (Option (Bool × α)) :=
  let sides := (l.map (child true)).disjUnion (r.map (child false)) (by
    rw [Finset.disjoint_left]
    rintro _ hl hr
    obtain ⟨x, _, rfl⟩ := mem_map.mp hl
    obtain ⟨y, _, e⟩ := mem_map.mp hr
    simp [child_apply] at e)
  (root b).disjUnion sides (by
    cases b <;> simp [root, sides, disjoint_singleton_left, child_apply])

private theorem join_eq {α : Type} {b b' : Bool} {l r l' r' : Finset α}
    (h : join b l r = join b' l' r') : b = b' ∧ l = l' ∧ r = r' := by
  have mem (x : Option (Bool × α)) : x ∈ join b l r ↔ x ∈ join b' l' r' := by rw [h]
  refine ⟨?_, ?_, ?_⟩
  · have hm := mem none
    cases b <;> cases b' <;> (first | rfl | simp [join, root, child_apply] at hm)
  · ext x
    have hm := mem (some (true, x))
    cases b <;> cases b' <;> simpa [join, root, child_apply] using hm
  · ext x
    have hm := mem (some (false, x))
    cases b <;> cases b' <;> simpa [join, root, child_apply] using hm

private theorem join_card {α : Type} (b : Bool) (l r : Finset α) :
    (join b l r).card = b.toNat + (l.card + r.card) := by
  simp only [join, card_disjUnion, card_map]
  cases b <;> simp [root]

private theorem join_prod {α M : Type} [CommMonoid M] (b : Bool) (l r : Finset α)
    (f : Option (Bool × α) → M) :
    (∏ x ∈ join b l r, f x) = (f none) ^ b.toNat *
      ((∏ x ∈ l, f (some (true, x))) * (∏ x ∈ r, f (some (false, x)))) := by
  simp only [join, prod_disjUnion, prod_map, child_apply]
  cases b <;> simp [root]

/-- Nodes whose selection bit is set, with left edges coded by true. -/
def selected : (d : ℕ) → CubicTreeCount.Tree d → Finset (Node d)
  | 0, _ => ∅
  | d + 1, t => join t.1 (selected d t.2.1) (selected d t.2.2)

@[simp] theorem selected_zero (t : CubicTreeCount.Tree 0) : selected 0 t = ∅ := rfl

/-- The selected nodes recover the complete tree of selection bits. -/
theorem selected_injective (d : ℕ) : Function.Injective (selected d) := by
  induction d with
  | zero =>
    change Function.Injective (fun _ : Unit => (∅ : Finset (Node 0)))
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ d ih =>
    intro t t' h
    rw [selected, selected] at h
    obtain ⟨hb, hl, hr⟩ := join_eq h
    exact Prod.ext hb (Prod.ext (ih hl) (ih hr))

/-- The selected set has the size used in the counting recurrence. -/
theorem selected_card (d : ℕ) (t : CubicTreeCount.Tree d) : (selected d t).card = size d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [selected, size]
    exact (join_card t.1 (selected d t.2.1) (selected d t.2.2)).trans (by rw [ih, ih])

/-- The root factor and the ordered products over the two labelled subtrees. -/
theorem selected_prod {M : Type} [CommMonoid M] (d : ℕ) (t : CubicTreeCount.Tree (d + 1))
    (f : Node (d + 1) → M) :
    (∏ x ∈ selected (d + 1) t, f x) = (f none) ^ t.1.toNat *
      ((∏ x ∈ selected d t.2.1, f (some (true, x))) *
       (∏ x ∈ selected d t.2.2, f (some (false, x)))) := by
  rw [selected]
  exact join_prod t.1 (selected d t.2.1) (selected d t.2.2) f

#print axioms selected_injective
#print axioms selected_card
#print axioms selected_prod

end ProximityGap.CubicSelection
