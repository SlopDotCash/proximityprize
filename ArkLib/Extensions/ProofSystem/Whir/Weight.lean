/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1824 at ae05ef379c103134d7cc2c4529fa738f70bce0ea
  #1852 at f06a02a82973858efb87a076c0bdf04a0710a1b4
-/
module

public import ArkLib.ProofSystem.Whir.Weight

/-! # Indexing and evaluation of WHIR weights -/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Prepending a bit doubles the index and adds the new bit. -/
theorem index_cons (b : Fin 2) (x : Fin n → Fin 2) :
    finFunctionFinEquiv (Fin.cons b x : Fin (n + 1) → Fin 2) =
      ⟨2 * (finFunctionFinEquiv x).val + b.val, by
        have := (finFunctionFinEquiv x).isLt
        rw [pow_succ]
        omega⟩ := by
  apply Fin.ext
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
  rw [add_comm, mul_comm]

namespace EvaluableWeight

/-- Compute the inner product by evaluating the weight at each Boolean point. -/
def evalInner (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) : F :=
  ∑ j, W.eval (bitsOf j) * m j

/-- Evaluating on the cube gives the same inner product as reading the table. -/
theorem evalInner_eq (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) :
    W.evalInner m = W.inner m := by
  simp only [evalInner, W.eval_eq, tableEval_bitsOf, inner]

end EvaluableWeight

end Whir
