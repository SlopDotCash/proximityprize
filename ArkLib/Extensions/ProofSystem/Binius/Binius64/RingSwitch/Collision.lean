/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitch
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Sampling
import ArkLib.ProofSystem.RingSwitching.Packing.Batching

/-!
# Collisions in Binius64 row batching

Distinct column tables give distinct transposed row tables. Their multilinear
extensions collide at a uniform row tuple with probability at most `7 / 2^128`.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open OracleComp Probability
open RingSwitching.Packing.TensorPrefix.Computable (Cube eqWeight_eq)
open scoped BigOperators Binius.Binius64 NNReal ENNReal

/-- The rows of the binary coordinate matrix whose columns are the transmitted field elements. -/
def transposeColumns (columns : BasisIndex → F) (row : Cube 7) : F :=
  ∑ column, coordinateWeight (finFunctionFinEquiv row) (basisVector column) (columns column)

/-- Row batching is the equality-weighted sum of the transposed row table. -/
theorem batchColumns_eq_sum_transpose (columns : BasisIndex → F) (point : Fin 7 → F) :
    batchColumns columns point =
      ∑ row : Cube 7,
        MvPolynomial.eqTilde (row : Fin 7 → F) point * transposeColumns columns row := by
  unfold batchColumns foldVertical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finFunctionFinEquiv (m := 2) (n := 7)).symm _ _ ?_
  intro row
  rw [transposeColumns, Finset.mul_sum, ← eqWeight_eq, Equiv.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro column _
  simp only [coordinateWeight_apply]
  split <;> simp_all

private theorem coordinateWeight_transposeColumns
    (columns : BasisIndex → F) (row column : BasisIndex) :
    coordinateWeight column 1 (transposeColumns columns (finFunctionFinEquiv.symm row)) =
      coordinateWeight row 1 (columns column) := by
  simp only [transposeColumns, Equiv.apply_symm_apply, map_sum]
  rw [Finset.sum_eq_single column]
  · have hZero : coordinate 0 column = false := by simp [coordinate]
    cases h : coordinate (columns column) row <;>
      simp [coordinateWeight_apply, h, hZero]
  · intro i _ hi
    have hZero : coordinate 0 column = false := by simp [coordinate]
    cases h : coordinate (columns i) row <;>
      simp [coordinateWeight_apply, h, hZero, hi]
  · simp

private theorem coordinate_eq_of_coordinateWeight_one_eq (i : BasisIndex) {x y : F}
    (h : coordinateWeight i 1 x = coordinateWeight i 1 y) : coordinate x i = coordinate y i := by
  simp only [coordinateWeight_apply] at h
  cases hx : coordinate x i <;> cases hy : coordinate y i
  all_goals
    first
    | rfl
    | simp only [hx, hy, Bool.false_eq_true, ite_false, ite_true, zero_ne_one, one_ne_zero] at h

/-- The transposed row table still determines all columns. -/
theorem transposeColumns_injective : Function.Injective transposeColumns := by
  intro lhs rhs h
  funext column
  apply BF128Ghash.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let row : BasisIndex := ⟨i, hi⟩
  have hw : coordinateWeight row 1 (lhs column) = coordinateWeight row 1 (rhs column) := calc
    _ = coordinateWeight column 1 (transposeColumns lhs (finFunctionFinEquiv.symm row)) :=
      (coordinateWeight_transposeColumns lhs row column).symm
    _ = coordinateWeight column 1 (transposeColumns rhs (finFunctionFinEquiv.symm row)) :=
      congrArg (fun t : Cube 7 → F =>
        coordinateWeight column 1 (t (finFunctionFinEquiv.symm row))) h
    _ = _ := coordinateWeight_transposeColumns rhs row column
  exact coordinate_eq_of_coordinateWeight_one_eq row hw

attribute [local instance] sampleableGhash

/-- Distinct columns collide under the native uniform row challenge with probability
at most seven divided by the field cardinality. -/
theorem pr_batchColumns_collision_le {columns other : RingSwitch.BasisIndex → Ghash}
    (h : columns ≠ other) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      RingSwitch.batchColumns columns row = RingSwitch.batchColumns other row] ≤
      ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  let bat := RingSwitching.Packing.BatchingStrategy.eqFold Ghash 7
  have hSep := bat.separates (RingSwitch.transposeColumns columns)
    (RingSwitch.transposeColumns other)
    (RingSwitch.transposeColumns_injective.ne h)
  change Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      (∑ i : Fin 7 → Fin 2, MvPolynomial.eqTilde (i : Fin 7 → Ghash) row *
        RingSwitch.transposeColumns columns i) =
      (∑ i : Fin 7 → Fin 2, MvPolynomial.eqTilde (i : Fin 7 → Ghash) row *
        RingSwitch.transposeColumns other i)] ≤
      ((7 : ℝ≥0) / (Fintype.card Ghash : ℝ≥0) : ℝ≥0) at hSep
  rw [card_ghash] at hSep
  simp_rw [RingSwitch.batchColumns_eq_sum_transpose]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hSep

end Binius.Binius64.RingSwitch
