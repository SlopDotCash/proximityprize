/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
import Mathlib.Data.Fin.Rev

/-!
# Coordinate order in Binius64 sumcheck

Reversing the variables lets the low-to-high product sumcheck process the high-to-low
challenge order used by Binius64. This leaves the initial product sum unchanged and
reverses only the coordinates of the final evaluation point.
-/

@[expose] public section

namespace Binius.Binius64.Sumcheck

open MvPolynomial
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)
open scoped BigOperators

variable {F : Type} [CommRing F] {n : ℕ}

private theorem eqTilde_comp_perm (e : Equiv.Perm (Fin n)) (x y : Fin n → F) :
    eqTilde (x ∘ e) (y ∘ e) = eqTilde x y := by
  simpa only [eqTilde_eq_prod, Function.comp_apply] using
    Equiv.prod_comp e (fun i => x i * y i + (1 - x i) * (1 - y i))

/-- Permuting a Boolean table's coordinates permutes its multilinear evaluation point. -/
theorem evalTable_comp_perm (e : Equiv.Perm (Fin n)) (table : (Fin n → Fin 2) → F)
    (r : Fin n → F) :
    evalTable (fun b => table (b ∘ e)) r = evalTable table (r ∘ e) := by
  simp only [evalTable_eq, MLE_eval]
  let reindex := Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))
  rw [← reindex.sum_comp (fun b => eqTilde (b : Fin n → F) (r ∘ e) * table b)]
  apply Finset.sum_congr rfl
  intro b _
  change eqTilde (b : Fin n → F) r * table (b ∘ e) =
    eqTilde ((b ∘ e : Fin n → Fin 2) : Fin n → F) (r ∘ e) * table (b ∘ e)
  rw [show ((b ∘ e : Fin n → Fin 2) : Fin n → F) = (b : Fin n → F) ∘ e from rfl,
    eqTilde_comp_perm]

/-- The product sum on the Boolean cube is invariant under a coordinate permutation. -/
theorem sum_product_comp_perm (e : Equiv.Perm (Fin n)) (a p : (Fin n → Fin 2) → F) :
    (∑ b : Fin n → Fin 2, a (b ∘ e) * p (b ∘ e)) = ∑ b : Fin n → Fin 2, a b * p b :=
  (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).sum_comp (fun b => a b * p b)

/-- The high-to-low table order reverses the evaluation point. -/
theorem evalTable_comp_rev (table : (Fin n → Fin 2) → F) (r : Fin n → F) :
    evalTable (fun b => table (b ∘ Fin.rev)) r = evalTable table (r ∘ Fin.rev) :=
  evalTable_comp_perm Fin.revPerm table r

/-- The high-to-low table order leaves the initial product sum unchanged. -/
theorem sum_product_comp_rev (a p : (Fin n → Fin 2) → F) :
    (∑ b : Fin n → Fin 2, a (b ∘ Fin.rev) * p (b ∘ Fin.rev)) = ∑ b : Fin n → Fin 2, a b * p b :=
  sum_product_comp_perm Fin.revPerm a p

end Binius.Binius64.Sumcheck
