/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting challenges that use two projections together

Split a set of extra hits into two nonempty classes. Each ordered pair
across the cut determines at most one challenge within a pole and at
most D challenges across poles. The geometric bound on D is separate.
See docs/research/proximity-gap/mca-mixed-projections.md.
-/

set_option autoImplicit false
namespace ProximityGap.McaMixedProjections

open Finset

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

omit [DecidableEq X] in
/-- A cut between two nonempty sets of hits gives at least g-1 pairs. -/
theorem cut (A B : Finset X) (ha : A.Nonempty) (hb : B.Nonempty) {g : ℕ}
    (hc : g ≤ A.card + B.card) : g - 1 ≤ (A ×ˢ B).card := by
  rw [card_product]
  have h₁ := card_pos.mpr ha
  have h₂ := card_pos.mpr hb
  have h := Nat.mul_le_mul_left (A.card - 1) h₂
  have hx : (A.card - 1) * B.card + B.card = A.card * B.card := by
    rw [← Nat.succ_mul, show (A.card - 1).succ = A.card by omega]
  omega

omit [DecidableEq I] in
private theorem rectangle (L : Finset I) (U V : Finset X) (R : I → Finset (X × X))
    (D : ℕ) (h : ∀ x ∈ U, ∀ y ∈ V, (L.filter fun i => (x, y) ∈ R i).card ≤ D) :
    ∑ i ∈ L, (R i ∩ (U ×ˢ V)).card ≤ U.card * V.card * D := by
  classical
  calc
    _ = ∑ a ∈ U ×ˢ V, (L.filter fun i => a ∈ R i).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← card_filter, show (U ×ˢ V).filter (fun a => a ∈ R i) = R i ∩ (U ×ˢ V) by
        ext; simp [and_comm]]
    _ ≤ ∑ _a ∈ U ×ˢ V, D := sum_le_sum (by
      intro a ha
      obtain ⟨hu,hv⟩ := mem_product.mp ha
      exact h _ hu _ hv)
    _ = _ := by simp [card_product]

omit [DecidableEq I] in
/-- Four rectangles suffice. The chosen cuts may be different for every label. -/
theorem light (L : Finset I) (U V : Finset X) (A B : I → Finset X) (g D : ℕ)
    (ha : ∀ i ∈ L, (A i).Nonempty) (hb : ∀ i ∈ L, (B i).Nonempty)
    (hc : ∀ i ∈ L, g ≤ (A i).card + (B i).card)
    (hs : ∀ i ∈ L, A i ⊆ U ∪ V ∧ B i ⊆ U ∪ V)
    (hu : ∀ x ∈ U, ∀ y ∈ U, (L.filter fun i => (x, y) ∈ A i ×ˢ B i).card ≤ 1)
    (hv : ∀ x ∈ V, ∀ y ∈ V, (L.filter fun i => (x, y) ∈ A i ×ˢ B i).card ≤ 1)
    (huv : ∀ x ∈ U, ∀ y ∈ V, (L.filter fun i => (x, y) ∈ A i ×ˢ B i).card ≤ D)
    (hvu : ∀ x ∈ V, ∀ y ∈ U, (L.filter fun i => (x, y) ∈ A i ×ˢ B i).card ≤ D) :
    L.card * (g - 1) ≤ U.card ^ 2 + V.card ^ 2 + 2 * (U.card * V.card) * D := by
  classical
  let R := fun i => A i ×ˢ B i
  have row (i : I) (hi : i ∈ L) : g - 1 ≤
      (R i ∩ (U ×ˢ U)).card + (R i ∩ (V ×ˢ V)).card +
      (R i ∩ (U ×ˢ V)).card + (R i ∩ (V ×ˢ U)).card := by
    have sub : R i ⊆ ((R i ∩ (U ×ˢ U)) ∪ (R i ∩ (V ×ˢ V))) ∪
        (R i ∩ (U ×ˢ V)) ∪ (R i ∩ (V ×ˢ U)) := by
      intro a h
      obtain ⟨hx,hy⟩ := mem_product.mp h
      have hx' := mem_union.mp ((hs i hi).1 hx)
      have hy' := mem_union.mp ((hs i hi).2 hy)
      simp only [mem_union, mem_inter, mem_product]
      exact hx'.elim (fun x => hy'.elim
        (fun y => .inl (.inl (.inl ⟨h,x,y⟩))) (fun y => .inl (.inr ⟨h,x,y⟩)))
        (fun x => hy'.elim (fun y => .inr ⟨h,x,y⟩) (fun y => .inl (.inl (.inr ⟨h,x,y⟩))))
    refine (cut _ _ (ha i hi) (hb i hi) (hc i hi)).trans ((card_le_card sub).trans ?_)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)
  have sum := sum_le_sum row
  simp [sum_add_distrib] at sum
  refine sum.trans ?_
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (rectangle L U U R 1 hu) (rectangle L V V R 1 hv))
    (rectangle L U V R D huv)) (rectangle L V U R D hvu)
  exact h.trans_eq (by ring)

/-- At 1701 extra sites the mixed contribution cannot exceed the remaining budget,
even when the better populated pole receives all the available large groups. -/
theorem bls_bound {M b l u v : ℕ} (hb : b ≤ 2465)
    (hm : M ≤ b * 62506624293440530117808311279234333 + l)
    (hu : u + b * 1701 ≤ 4194304) (hv : v ≤ 4194304)
    (hl : l * 1700 ≤ u ^ 2 + v ^ 2 + 2 * (u * v) * 2003302677179528193446423423) :
    M ≤ 154095187621958656428822154526901524485 := by
  have hu' : u ≤ 4194304 := by omega
  have h := hl.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.pow_le_pow_left hu' 2) (Nat.pow_le_pow_left hv 2))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left u hv))))
  omega

/-- The translated groups fit one step later and strictly exceed the BLS budget. -/
theorem bls_failure_arithmetic :
    2466 * 1700 ≤ 4194304 ∧
    154095187621958656428822154526901524485 <
      2466 * 62506624293440530117808311279234332 ∧
    2 * 2466 * 62506624293440530117808311279234332 ^ 2 <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  decide

/-- Number of outputs attainable with carry zero, and with either carry. -/
def counts : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | h + 1 =>
    let (d, y) := counts h
    (3 * d ^ 2 - y ^ 2, 2 * d ^ 2)

/-- The unrestricted difference count dominates the constant-difference line bound. -/
theorem difference_arithmetic :
    (counts 6).1 = 2003302677179528193446423423 ∧
      3 ^ 31 * 5 ^ 16 < (counts 6).1 := by
  decide

#print axioms difference_arithmetic
#print axioms light
#print axioms bls_bound
#print axioms bls_failure_arithmetic
end ProximityGap.McaMixedProjections
