/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import CompPoly.ToMathlib.Finsupp.Fin
import Mathlib.Data.Finset.Image

/-!
# Fin-indexed finitely supported functions

CompPoly provides the general insertion and removal API.
Its `insertNth_self_removeNth` is the specialization that restores the removed value.
Retain the pointwise update formula and the exported sum formula in their original forms.
-/

variable {n : ℕ}

namespace Finsupp

@[simp]
theorem insertNth_update_removeNth (p : Fin (n + 1)) (i : ℕ) (m : Fin (n + 1) →₀ ℕ) :
    insertNth p i (removeNth p m) = Function.update m p i := by
  ext j
  refine Fin.succAboveCases p ?_ ?_ j
  · simp
  · intro k
    simp

end Finsupp

/-- Original order of the summands in the exported insertion formula. -/
theorem sum_insertNth (m : Fin n →₀ ℕ) (i : ℕ) (p : Fin (n + 1)) :
    (Finsupp.insertNth p i m).sum (fun _ e => e) = m.sum (fun _ e => e) + i := by
  rw [Finsupp.sum_insertNth, add_comm]
