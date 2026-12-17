/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/
import ArkLib.Extensions.Data.Lattices.ResponseTail.Ring

/-!
# Negacyclic wraparound and modular centering

In degree two, $(2X)(2X) - 1 \cdot 2$ has constant coefficient $-6$ before reduction
and $-1$ after centering modulo five.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.Lattices

open ArkLib.Lattices

private def challenge (b : Bool) : Fin (2 ^ 1) → ℤ := if b then ![0, 2] else ![1, 0]

private def source (b : Bool) : Fin (2 ^ 1) → ℤ := if b then ![0, 2] else ![2, 0]

private def signs (p : Bool × Fin (2 ^ 1)) : Bool := p.1

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

run_cmd do
  unless ((signedResponse 5 challenge source signs).1.coeff 0).valMinAbs == -1 do
    throwError "expected the centered constant coefficient to be -1"

example : ((signedResponse 5 challenge source signs).1.coeff 0).valMinAbs = -1 := by
  refine (congrArg ZMod.valMinAbs (coeff_signedResponse 5 challenge source signs 0)).trans ?_
  simp only [signedSum, Fintype.sum_prod_type, Fintype.sum_bool]
  decide

example : |(((signedResponse 5 challenge source signs).1.coeff 0).valMinAbs : ℝ)| ≤ 6 := by
  refine (abs_valMinAbs_signedResponse_le 5 challenge source signs 0).trans ?_
  have sumTwo (a : Fin (2 ^ 1) → ℝ) : ∑ i, a i = a 0 + a 1 := Fin.sum_univ_two a
  norm_num [signedSum, Fintype.sum_prod_type, Fintype.sum_bool, sumTwo,
    challenge, source, signs, negacyclicShift]

end ArkLibTest.Lattices
