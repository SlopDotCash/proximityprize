/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (f57a70caabdce892a2cfde24e63b6472ee5e40ec).
-/

import ArkLib.Extensions.Data.Lattices.CyclotomicRing.Subfield.Stride

/-!
# Stride embedding tests

The degree-eight image of $2 + 4Y$ over $𝔽_5$ is $2 + 4X^4$.
Its centered nonzero coefficients are $2$ and $-1$.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.Stride

open ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.CyclotomicModulus.Stride

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def sample : Rq (powTwoCyclotomic (R := ZMod 5) 1) :=
  Rq.ofFinCoeff _ 2 (fun i => if i = 0 then 2 else 4)

private theorem sample_coeff (i : ℕ) :
    sample.1.coeff i = if i < 2 then (if i = 0 then 2 else 4) else 0 := by
  have hd := Rq.phi_natDegree_le_degree (powTwoCyclotomic (R := ZMod 5) 1)
  rw [powTwoCyclotomic_natDegree] at hd
  exact Rq.ofFinCoeff_coeff _ _ hd i

run_cmd do
  unless (List.range 8).map (embed 1 2 sample).1.coeff == [2, 0, 0, 0, 4, 0, 0, 0] do
    throwError "Expected the coefficients of 2 + 4X^4"

example : (embed 1 2 sample).1.coeff 4 = 4 := by
  rw [coeff_embed, sample_coeff]
  decide

example : (embed 1 2 sample).1.coeff 1 = 0 := by
  rw [coeff_embed, sample_coeff]
  decide

example : Rq.l1Norm _ (embed 1 2 sample) = 3 := by
  rw [l1Norm_embed]
  simp only [Rq.l1Norm, powTwoCyclotomic_natDegree, sample_coeff]
  decide

example : Rq.l2NormSq _ (embed 1 2 sample) = 5 := by
  rw [l2NormSq_embed]
  simp only [Rq.l2NormSq, powTwoCyclotomic_natDegree, sample_coeff]
  decide

example : Rq.lInftyNorm _ (embed 1 2 sample) = 2 := by
  rw [lInftyNorm_embed]
  simp only [Rq.lInftyNorm, powTwoCyclotomic_natDegree, sample_coeff]
  decide

end ArkLibTest.Stride
