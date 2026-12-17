/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/
import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.OperatorFilterRq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Accepted multiplication modulo five

The accepted multiplier $2X$ squares to $-4$ modulo $X^2+1$. Its centered product
in the ring over `ZMod 5` is $1$, with squared norm $1$ instead of $16$.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.OperatorFilterRq

open ArkLib.Lattices.CyclotomicModulus OperatorFilter

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def fourthRoots : Table 2 where
  scale := 1
  scale_pos := by decide
  error := 0
  cosine := ![1, 0, -1, 0]
  sine := ![0, 1, 0, -1]

private theorem accurate : fourthRoots.Accurate Complex.I := by
  intro t
  fin_cases t <;> norm_num [fourthRoots, pow_succ, Complex.I_mul_I]

private def twoX : Rq (powTwoCyclotomic (R := ZMod 5) 1) :=
  Rq.ofFinCoeff _ (2 ^ 1) fun k ↦ if k = 1 then 2 else 0

example : (Rq.l2NormSq _ (twoX * twoX) : ℝ) ≤ ((2 : ℝ) / 1) ^ 2 * Rq.l2NormSq _ twoX := by
  refine l2NormSq_mul_le_of_accepts (c := ![0, 2]) (p := 2) (q := 1)
    ?_ Complex.isPrimitiveRoot_I accurate (by decide) twoX
  intro j
  have hd := Rq.phi_natDegree_le_degree (powTwoCyclotomic (R := ZMod 5) 1)
  rw [powTwoCyclotomic_natDegree] at hd
  rw [twoX, Rq.ofFinCoeff_coeff _ _ hd, ite_eq_left j.isLt]
  fin_cases j <;> norm_num

/-- info: (4, 1) -/
#guard_msgs in
#eval (Rq.l2NormSq _ twoX, Rq.l2NormSq _ (twoX * twoX))

end ArkLibTest.OperatorFilterRq
