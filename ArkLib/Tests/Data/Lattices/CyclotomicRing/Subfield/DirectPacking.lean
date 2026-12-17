/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (f57a70caabdce892a2cfde24e63b6472ee5e40ec).
-/

import ArkLib.Extensions.Data.Lattices.CyclotomicRing.Subfield.DirectPacking

/-!
# Direct packing over the field of five elements

The polynomial $1 + 2X + 3X^2 + 4X^3$ has planes $1 + 3Y$ and $2 + 4Y$.
Multiplication by $Y$ negates each plane's high coefficient as it wraps to the constant term.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.DirectPacking

open ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.CyclotomicModulus.Stride

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def source : Rq (powTwoCyclotomic (R := ZMod 5) (1 + 1)) :=
  (Rq.powTwoCoeffEquiv (1 + 1)).symm (fun i ↦ (i.val + 1 : ZMod 5))

private theorem plane_coeff (a j : Fin (2 ^ 1)) :
    (planes 1 1 source a).1.coeff j = ((a.val + 2 * j.val : ℕ) : ZMod 5) + 1 := by
  rw [coeff_planes]
  exact congrFun ((Rq.powTwoCoeffEquiv (R := ZMod 5) (1 + 1)).apply_symm_apply
    (fun i ↦ (i.val + 1 : ZMod 5))) (planeIndex 1 1 (a, j))

example : (planes 1 1 source 0).1.coeff (1 : Fin (2 ^ 1)) = 3 := by
  rw [plane_coeff]
  decide

example : (planes 1 1 source 1).1.coeff (0 : Fin (2 ^ 1)) = 2 := by
  rw [plane_coeff]
  decide

private def challenge : Rq (powTwoCyclotomic (R := ZMod 5) 1) :=
  Xpow _ 1

example : (planes 1 1 (embed 1 1 challenge * source) 1).1.coeff 0 = 1 := by
  rw [planes_mul, mul_comm, challenge, Xpow_mul_coeff 1 1 (by decide) _ (by decide),
    ite_eq_right (by decide)]
  change -(planes 1 1 source 1).1.coeff (1 : Fin (2 ^ 1)) = 1
  rw [plane_coeff]
  decide

example : ∀ x, (Rq.l2NormSq _ (embed 1 1 challenge * x) : ℝ) ≤
    (1 : ℝ) ^ 2 * (Rq.l2NormSq _ x : ℝ) := by
  apply (l2NormSq_mul_bound_iff 1 1 challenge 1).mpr
  intro y
  rw [one_pow, one_mul, mul_comm, challenge]
  apply le_of_eq
  congr 1
  simp only [Rq.l2NormSq, powTwoCyclotomic_natDegree, pow_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [Xpow_mul_coeff 1 1 (by decide) y (p := 0) (by decide),
    Xpow_mul_coeff 1 1 (by decide) y (p := 1) (by decide)]
  simp [ZMod.natAbs_valMinAbs_neg, add_comm]

private def weights (i a : Fin 2) : Rq (powTwoCyclotomic (R := ZMod 5) 1) :=
  if i = a then 1 else challenge

example (x : Fin 2 → Fin 2 → Rq (powTwoCyclotomic (R := ZMod 5) (1 + 1))) :
    contract (κ := 1) (RingHom.id _) weights
      (fun i ↦ ∑ b, embed 1 1 (![1, challenge] b) * x b i) =
      ∑ b, ![1, challenge] b * contract (κ := 1) (RingHom.id _) weights (x b) :=
  contract_fold (κ := 1) (RingHom.id _) weights ![1, challenge] x

example : ∀ x, coeffNormSq 3 (embed (R := ℝ) 1 2 1 * x) ≤ (1 : ℝ) ^ 2 * coeffNormSq 3 x := by
  apply (mul_bound_iff 1 2 1 1).mpr
  simp

example : ¬ ∀ x, coeffNormSq 3 (embed (R := ℝ) 1 2 1 * x) ≤ (0 : ℝ) ^ 2 * coeffNormSq 3 x := by
  intro h
  let y := (Rq.powTwoCoeffEquiv (R := ℝ) 1).symm fun _ ↦ 1
  have h₁ := (mul_bound_iff 1 2 1 0).mp h y
  have hy (j : Fin (2 ^ 1)) : y.1.coeff j = 1 :=
    congrFun ((Rq.powTwoCoeffEquiv (R := ℝ) 1).apply_symm_apply fun _ ↦ 1) j
  norm_num [one_mul, coeffNormSq, hy] at h₁

example : (centeredLift (2 + 1) (embed 2 1 source)).1.coeff (3 * 2 ^ 1) = -1 := by
  rw [centeredLift_embed, coeff_embed_mul]
  have h : (centeredLift 2 source).1.coeff 3 = ((source.1.coeff 3).valMinAbs : ℝ) :=
    congrFun ((Rq.powTwoCoeffEquiv (R := ℝ) 2).apply_symm_apply
      (fun j ↦ ((source.1.coeff j).valMinAbs : ℝ))) ⟨3, by decide⟩
  rw [h, show (source.1.coeff 3).valMinAbs = -1 by decide +kernel]
  norm_num

end ArkLibTest.DirectPacking
