/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A simultaneous obstruction for every deletion of a source support

Independent column sets give additive lower bounds on the rank of every
restriction. A weighted collection covering each source's variable demand
rules out a positive interpolation surplus for all subsets at once.
All weights and demands are natural numbers; no numerical optimizer is trusted.
-/
set_option autoImplicit false
namespace ProximityGap.SparseSupportRankBarrier
open Finset Module
noncomputable section
variable {F I V : Type*} [Field F] [DecidableEq I]
  [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- The column rank after retaining an arbitrary finite source support. -/
def supportRank (v : I → V) (S : Finset I) : ℕ :=
  finrank F (Submodule.span F (v '' (S : Set I)))

/-- Every retained part of an independent column set still contributes its cardinality. -/
theorem independent_inter_le (v : I → V) (S B : Finset I)
    (hB : LinearIndependent F (fun i : B => v i.val)) :
    (S ∩ B).card ≤ supportRank (F := F) v S := by
  let inc : ↥(S ∩ B) → B := fun i => ⟨i.val, (mem_inter.mp i.property).2⟩
  have hinj : Function.Injective inc := by
    intro i j hij
    exact Subtype.ext (congrArg (fun x : B => x.val) hij)
  have hi := hB.comp inc hinj
  rw [← Fintype.card_coe, ← finrank_span_eq_card hi]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨i.val,(mem_inter.mp i.property).1,rfl⟩

variable {J C : Type*} [Fintype J] [Fintype C]

/-- Weighted independent-set coverage assigned to one source class. -/
def load (B : C → J → Finset I) (w : C → ℕ) (a : J → ℕ) (i : I) : ℕ :=
  ∑ z, ∑ j, if i ∈ B z j then w z * a j else 0

private theorem sum_load (S : Finset I) (B : C → J → Finset I)
    (w : C → ℕ) (a : J → ℕ) :
    ∑ i ∈ S, load B w a i = ∑ z, ∑ j, w z * a j * (S ∩ B z j).card := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Nat.mul_comm]

/-- Exact integer certificate excluding every sparse subset simultaneously.
`demand i` is the variable contribution of source class `i`, and `N*a j`
is the cost of one independent constraint in block `j`. -/
theorem all_subsets_barrier (B : C → J → Finset I) (w : C → ℕ) (a : J → ℕ)
    (demand : I → ℕ) (rank : J → Finset I → ℕ) (N : ℕ)
    (hpos : 0 < ∑ z, w z)
    (hcover : ∀ i, (∑ z, w z) * demand i ≤ N * load B w a i)
    (hind : ∀ z j S, (S ∩ B z j).card ≤ rank j S) (S : Finset I) :
    ∑ i ∈ S, demand i ≤ N * ∑ j, a j * rank j S := by
  have h : (∑ z, w z) * (∑ i ∈ S, demand i) ≤
      (∑ z, w z) * (N * ∑ j, a j * rank j S) := by
    calc
      (∑ z, w z) * (∑ i ∈ S, demand i) ≤ N * ∑ i ∈ S, load B w a i := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => hcover i)
      _ = N * ∑ z, ∑ j, w z * a j * (S ∩ B z j).card := by rw [sum_load]
      _ ≤ N * ∑ z, ∑ j, w z * a j * rank j S := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul_left _ (hind z j S)
      _ = (∑ z, w z) * (N * ∑ j, a j * rank j S) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro j _
        ring
  exact Nat.le_of_mul_le_mul_left h hpos

/-- The barrier applies to actual linear ranks when each witness set is independent. -/
theorem linear_barrier (v : J → I → V) (B : C → J → Finset I)
    (w : C → ℕ) (a : J → ℕ) (demand : I → ℕ) (N : ℕ)
    (hpos : 0 < ∑ z, w z)
    (hcover : ∀ i, (∑ z, w z) * demand i ≤ N * load B w a i)
    (hind : ∀ z j, LinearIndependent F (fun i : B z j => v j i.val)) (S : Finset I) :
    ∑ i ∈ S, demand i ≤ N * ∑ j, a j * supportRank (F := F) (v j) S :=
  all_subsets_barrier B w a demand (fun j => supportRank (F := F) (v j)) N hpos hcover
    (fun z j S => independent_inter_le (v j) S (B z j) (hind z j)) S

#print axioms independent_inter_le
#print axioms all_subsets_barrier
#print axioms linear_barrier
end
end ProximityGap.SparseSupportRankBarrier
