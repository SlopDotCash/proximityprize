/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting collisions of pairs in affine copies

Count ordered different labels covered by two copies, with repetitions
allowed among the copies. Reindex each intersection by the relative slope
and intercept. This retains the subtraction of pairs on the diagonal.
-/

namespace ProximityGap.PaleyAffineCollisions

open Finset

variable {ι α : Type*} [DecidableEq α]

def visits (I : Finset ι) (U : ι → Finset α) (e : α × α) : ℕ :=
  (I.filter fun i => e.1 ∈ U i ∧ e.2 ∈ U i).card

private theorem ones (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ i ∈ S, if P i then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- Count two visits to an ordered pair, exchanging pairs with copies. -/
theorem exchange (I : Finset ι) (U : ι → Finset α) (A : Finset α)
    (h : ∀ i ∈ I, U i ⊆ A) :
    ∑ e ∈ A.offDiag, visits I U e ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (U i ∩ U j).card * ((U i ∩ U j).card - 1) := by
  let f (i : ι) (e : α × α) : ℕ := if e.1 ∈ U i ∧ e.2 ∈ U i then 1 else 0
  have hv (e : α × α) : visits I U e = ∑ i ∈ I, f i e := ones _ _
  simp_rw [hv, sq, sum_mul_sum, sum_comm (s := A.offDiag) (t := I)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  let P := fun e : α × α => (e.1 ∈ U i ∧ e.2 ∈ U i) ∧ (e.1 ∈ U j ∧ e.2 ∈ U j)
  have hh : A.offDiag.filter P = (U i ∩ U j).offDiag := by
    ext e
    simp only [mem_filter, mem_offDiag, P, mem_inter]
    exact ⟨fun q => ⟨⟨q.2.1.1, q.2.2.1⟩, ⟨q.2.1.2, q.2.2.2⟩, q.1.2.2⟩,
      fun q => ⟨⟨h i hi q.1.1, h i hi q.2.1.1, q.2.2⟩,
        ⟨q.1.1, q.2.1.1⟩, q.1.2, q.2.1.2⟩⟩
  rw [Nat.mul_sub_one, ← offDiag_card, ← hh, ones]
  refine sum_congr rfl fun e _ => ?_
  by_cases hm : e.1 ∈ U i ∧ e.2 ∈ U i <;> simp [f, P, hm]

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

def copySet (B : Finset F) (x d : F) : Finset F :=
  univ.filter fun z => x + d * z ∈ B

def affineCount (B : Finset F) (c t : F) : ℕ :=
  (B.filter fun b => c * b + t ∈ B).card

theorem relative (B : Finset F) (x d y e : F) (he : e ≠ 0) :
    (copySet B x d ∩ copySet B y e).card = affineCount B (d / e) (x - d / e * y) := by
  have reindex (z : F) : d / e * (y + e * z) + (x - d / e * y) = x + d * z := by
    field_simp
    ring
  unfold affineCount
  refine card_bij (fun z _ => y + e * z) ?_ ?_ ?_
  · intro z hz
    simp only [copySet, mem_inter, mem_filter, mem_univ, true_and] at hz
    exact mem_filter.mpr ⟨hz.2, by rw [reindex]; exact hz.1⟩
  · intro z _ w _ h
    exact mul_left_cancel₀ he (add_left_cancel h)
  · intro b hb
    obtain ⟨hb, hc⟩ := mem_filter.mp hb
    have hy : y + e * ((b-y)/e) = b := by field_simp; ring
    refine ⟨(b-y)/e, ?_, hy⟩
    simp only [copySet, mem_inter, mem_filter, mem_univ, true_and]
    rw [← reindex, hy]
    exact ⟨hc, hb⟩

/-- The collision mass is a sum of falling factorials of affine overlaps. -/
theorem collision (B X D : Finset F) (hd : ∀ d ∈ D, d ≠ 0) :
    ∑ e ∈ (univ : Finset F).offDiag,
      visits (X ×ˢ D) (fun q => copySet B q.1 q.2) e ^ 2 =
      ∑ i ∈ X ×ˢ D, ∑ j ∈ X ×ˢ D,
        let r := affineCount B (i.2 / j.2) (i.1 - i.2 / j.2 * j.1)
        r * (r - 1) := by
  rw [exchange _ _ _ (fun _ _ => subset_univ _)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [relative B _ _ _ _ (hd j.2 (mem_product.mp hj).2)]

#print axioms collision
#print axioms exchange
#print axioms relative

end ProximityGap.PaleyAffineCollisions
