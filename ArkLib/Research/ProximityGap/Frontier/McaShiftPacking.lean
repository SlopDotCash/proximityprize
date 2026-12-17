/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # Packing two sets of pole labels by translation

Each pole has its own shifts. The two input sets can intersect and
there is no balance assumption on their sizes. The field-specific
counts take the derivative separation and the census as inputs.
-/
set_option autoImplicit false
namespace ProximityGap.McaShiftPacking
open Finset

variable {F : Type*} [AddCommGroup F] [DecidableEq F] [Fintype F]

private theorem fresh (U A : Finset F) (room : U.card * A.card < Fintype.card F) :
    ∃ t : F, Disjoint U (A.image (· + t)) := by
  let bad := (U ×ˢ A).image fun p => p.1 - p.2
  have small : bad.card < Fintype.card F :=
    card_image_le.trans_lt (by rw [card_product]; exact room)
  obtain ⟨t, ht⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset F).card by simpa using small)
  refine ⟨t, disjoint_left.mpr ?_⟩
  intro x hx h
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact ht.2 (mem_image.mpr ⟨(a+t,a), mem_product.mpr ⟨hx,ha⟩, by simp⟩)

/-- There are at least r times the combined number of labels after
translation. The shift sets can use fewer than r entries if a pole is empty. -/
theorem pack (A B : Finset F) (r : ℕ)
    (room : r * (A.card+B.card)^2 < Fintype.card F) :
    ∃ U T V : Finset F, U.card = r * (A.card+B.card) ∧ T.card ≤ r ∧ V.card ≤ r ∧
      ∀ x ∈ U, (∃ t ∈ T, ∃ a ∈ A, a+t = x) ∨ (∃ v ∈ V, ∃ b ∈ B, b+v = x) := by
  induction r with
  | zero => exact ⟨∅, ∅, ∅, by simp⟩
  | succ r ih =>
    have prev : r * (A.card+B.card)^2 < Fintype.card F := by
      rw [Nat.succ_mul] at room
      omega
    obtain ⟨U, T, V, hu, ht, hv, h⟩ := ih prev
    have space : (U.card + A.card) * (A.card+B.card) < Fintype.card F := by
      rw [hu]
      apply lt_of_le_of_lt _ room
      rw [sq, ← mul_assoc, Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨t, at'⟩ := fresh U A ((Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)).trans_lt space)
    let W := U ∪ A.image (· + t)
    have hw : W.card = U.card + A.card := by
      rw [show W = _ from rfl, card_union_of_disjoint at',
        card_image_of_injective _ (fun _ _ eq => add_right_cancel eq)]
    obtain ⟨v, bv⟩ := fresh W B (by
      rw [hw]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans_lt space)
    refine ⟨W ∪ B.image (· + v), insert t T, insert v V, ?_,
      (card_insert_le _ _).trans (by omega), (card_insert_le _ _).trans (by omega), ?_⟩
    · rw [card_union_of_disjoint bv, hw, hu,
        card_image_of_injective _ (fun _ _ eq => add_right_cancel eq), Nat.succ_mul]
      omega
    intro x hx
    rcases mem_union.mp hx with prev | new
    · rcases mem_union.mp prev with old | new
      · rcases h x old with ⟨s,hs,y⟩ | ⟨s,hs,y⟩
        · exact .inl ⟨s, mem_insert_of_mem hs, y⟩
        exact .inr ⟨s, mem_insert_of_mem hs, y⟩
      exact .inl ⟨t, mem_insert_self _ _, mem_image.mp new⟩
    exact .inr ⟨v, mem_insert_self _ _, mem_image.mp new⟩

def palette : ℕ := 90140802657788561460829600967711568

/-- A single phase suffices given the total over all 512 phases. -/
theorem phase_size (M : ℕ)
    (mass : 3 * 23125839625857636375866681264198123520 ≤
      512 * M + 23224916803846013329711220740532994048 + 2 * 255556469576164972033678296527056) :
    palette ≤ M := by unfold palette; omega

def Fits (p r g e : ℕ) : Prop :=
  r * palette^2 < p ∧ p / 2^128 < r * palette ∧ r * g ≤ 2^22 ∧
  2^30 = e + (132 * 2^22 - 1 + g)

instance (p r g e : ℕ) : Decidable (Fits p r g e) := by unfold Fits; infer_instance

theorem two_primes :
    Fits (65497 * 2^240 + 1) 3773 1111 520092586 ∧
    Fits (118897 * 2^238 + 1) 1713 2448 520091249 := by decide

/-- Given the two sets of distinct labels within a single phase, the
available shifts suffice to exceed the 128-bit list budget. -/
theorem over_budget (A B : Finset F) (size : A.card+B.card = palette)
    {r g e : ℕ} (fits : Fits (Fintype.card F) r g e) :
    ∃ U T V : Finset F, Fintype.card F / 2^128 < U.card ∧
      T.card*g ≤ 2^22 ∧ V.card*g ≤ 2^22 ∧ 2^30 = e + (132 * 2^22 - 1 + g) ∧
      ∀ x ∈ U, (∃ t ∈ T, ∃ a ∈ A, a+t = x) ∨ (∃ v ∈ V, ∃ b ∈ B, b+v = x) := by
  obtain ⟨room, plenty, places, count⟩ := fits
  obtain ⟨U,T,V,hU,hT,hV,h⟩ := pack A B r (by rw [size]; exact room)
  exact ⟨U,T,V, by rw [hU,size]; exact plenty, (Nat.mul_le_mul_right _ hT).trans places,
    (Nat.mul_le_mul_right _ hV).trans places, count, h⟩

#print axioms pack
#print axioms phase_size
#print axioms two_primes
#print axioms over_budget
end ProximityGap.McaShiftPacking
