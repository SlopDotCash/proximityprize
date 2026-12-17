/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1852 at f06a02a82973858efb87a076c0bdf04a0710a1b4
-/
module

public import ArkLib.ProofSystem.Whir.EvaluableCode
public import ArkLib.Extensions.ProofSystem.Whir.Weight

/-! # Row and entry indices -/

@[expose] public section

namespace Whir

variable {k c : ℕ}

/-- Appending the bits of an entry to the row bits gives its index in the original table. -/
theorem row_index_append (u : Fin (2 ^ k)) (w : Fin (2 ^ c)) :
    finFunctionFinEquiv (Fin.append (finFunctionFinEquiv.symm u) (finFunctionFinEquiv.symm w)) =
      ⟨u.val + 2 ^ k * w.val, row_index_lt u w⟩ := by
  apply Fin.ext
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
    mul_left_comm _ (2 ^ k), ← Finset.mul_sum]
  change (finFunctionFinEquiv (finFunctionFinEquiv.symm u)).val +
    2 ^ k * (finFunctionFinEquiv (finFunctionFinEquiv.symm w)).val = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Whir
