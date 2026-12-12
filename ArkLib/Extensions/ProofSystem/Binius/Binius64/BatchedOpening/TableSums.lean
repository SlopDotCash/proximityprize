/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening

/-!
# Finite sums of batched opening tables

The verifier's and prover's executable table folds agree with the sums indexed by the table cells.
-/

@[expose] public section

namespace Binius.Binius64.BatchedOpening

open scoped BigOperators

variable {F : Type} [CommRing F]

/-- Summing the contributions of an array by a left fold equals the finite sum over its indices. -/
theorem foldl_add_eq_sum {α : Type} (a : Array α) (f : α → F) :
    a.foldl (fun total x => total + f x) 0 = ∑ i : Fin a.size, f a[i] := by
  rw [← Array.foldl_toList, ← List.foldl_map, ← List.sum_eq_foldl]
  nth_rw 1 [← List.ofFn_getElem (xs := a.toList.map f), List.sum_ofFn]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ ?_
  intro i
  simp

/-- Express an equal-length array inner product as a finite sum. -/
theorem sum_product_eq_innerProduct (message transparent : Array F) (n : Nat)
    (hm : message.size = n) (ht : transparent.size = n) :
    (∑ i : Fin n, message.getD i.val 0 * transparent.getD i.val 0) =
      innerProduct message transparent := by
  rw [innerProduct, foldl_add_eq_sum]
  have hz : (message.zip transparent).size = n := by simp [hm, ht]
  refine Fintype.sum_equiv (finCongr hz.symm) _ _ fun i => ?_
  simp [getElem?_pos, show i.val < message.size from hm.symm ▸ i.isLt,
    show i.val < transparent.size from ht.symm ▸ i.isLt]

end Binius.Binius64.BatchedOpening
