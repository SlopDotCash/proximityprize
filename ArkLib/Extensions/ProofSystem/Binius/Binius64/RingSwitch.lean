/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
public import ArkLib.Extensions.ProofSystem.RingSwitching.Packing.TensorPrefix.Table
public import CompPoly.Fields.Binary.BF128Ghash.Impl

/-!
# Binius64 ring switching on a supported prefix

The packed witness is a Boolean table over the GHASH field. The reduction uses only the
first `nPack` entries in low-bit-first order. The source query may have more coordinates than
the packed table. The remaining coordinates supply a factor evaluated at zero; this factor
multiplies the vertical tensor element before row batching.

The multiplier evaluator uses multilinear interpolation of the supported table. It computes
the same expression as folding the prefix equality indicator in tensor coordinates, without
using the verifier's optimized recurrence.

## References

* [Binius64 ring-switching verifier](https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs)
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)
open RingSwitching.Packing.TensorPrefix.Computable (Cube eqWeight)
open BF128Ghash (ConcreteBF128Ghash ofBitVec)
open scoped BigOperators

/-- The concrete polynomial-basis GHASH field. -/
abbrev F := ConcreteBF128Ghash

/-- The column and row indices of the polynomial-basis tensor. -/
abbrev BasisIndex := Fin 128

/-- Pack two witness words into polynomial coordinates. Word `lo` supplies coefficients
0 through 63, and word `hi` supplies coefficients 64 through 127. -/
def packWordPair (lo hi : UInt64) : F :=
  ofBitVec (hi.toBitVec ++ lo.toBitVec)

/-- Pack successive witness words in low-word-first order, padding with zeros up to the
requested length. If the final pair contains only one word, its high word is zero.
Reject if the words do not fit. -/
def packWitness (logLen : ℕ) (words : Array UInt64) : Option (Array F) :=
  if words.size ≤ 2 * 2 ^ logLen then
    some (Array.ofFn fun (i : Fin (2 ^ logLen)) =>
      packWordPair (words[2 * i.val]?.getD 0) (words[2 * i.val + 1]?.getD 0))
  else none

@[simp] theorem toBitVec_packWordPair (lo hi : UInt64) :
    (packWordPair lo hi).toBitVec = hi.toBitVec ++ lo.toBitVec :=
  BF128Ghash.toBitVec_ofBitVec _

/-- A packed witness that fits has exactly the requested number of field elements. -/
theorem packWitness_size (logLen : ℕ) (words : Array UInt64)
    (h : words.size ≤ 2 * 2 ^ logLen) :
    (packWitness logLen words).map Array.size = some (2 ^ logLen) := by
  simp [packWitness, h]

/-- Read a packed array using its little-endian Boolean index. -/
def packedTable {n : ℕ} (packed : Array F) (y : Cube n) : F :=
  packed[(finFunctionFinEquiv y).val]?.getD 0

/-- Read the polynomial coefficient whose index is the encoded Boolean tuple. -/
def coordinate (x : F) (i : BasisIndex) : Bool :=
  x.toBitVec.getLsbD i.val

/-- The polynomial-basis vector at index `i`. -/
def basisVector (i : BasisIndex) : F :=
  ofBitVec (BitVec.twoPow 128 i.val)

/-- Select a fixed weight by a binary coordinate. Selection is additive in the field input. -/
def coordinateWeight (i : BasisIndex) (w : F) : F →+ F where
  toFun x := if coordinate x i then w else 0
  map_zero' := by simp [coordinate]
  map_add' x y := by
    change (if coordinate (x + y) i then w else 0) =
      (if coordinate x i then w else 0) + (if coordinate y i then w else 0)
    have htwo : w + w = 0 := by
      have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [← two_mul, h, zero_mul]
    unfold coordinate
    rw [BF128Ghash.toBitVec_add, BitVec.getLsbD_xor]
    cases x.toBitVec.getLsbD i.val <;>
      cases y.toBitVec.getLsbD i.val <;> simp [htwo]

/-- A set coordinate selects the weight; an unset coordinate contributes zero. -/
theorem coordinateWeight_apply (i : BasisIndex) (w x : F) :
    coordinateWeight i w x = if coordinate x i then w else 0 := rfl

/-- The vertical equality-kernel weight at a supported Boolean vertex. -/
def prefixWeight {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (y : Cube m) : F :=
  if (finFunctionFinEquiv y).val < nPack then (∏ i : Fin s, (1 - surplus i)) * eqWeight y z else 0

@[simp] theorem prefixWeight_eq_zero_of_le {m s : ℕ} {nPack : ℕ} {y : Cube m}
    (z : Fin m → F) (surplus : Fin s → F) (h : nPack ≤ (finFunctionFinEquiv y).val) :
    prefixWeight nPack z surplus y = 0 := by
  rw [prefixWeight, ite_eq_right (Nat.not_lt.mpr h)]

/-- The prover's tensor columns. Each column is the weighted sum of the corresponding bit
of each packed witness entry. -/
def honestColumns {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (packed : Cube m → F) (v : BasisIndex) : F :=
  ∑ y, coordinateWeight v (prefixWeight nPack z surplus y) (packed y)

/-- Batch the coordinates of a vertical tensor element at the row challenge. -/
def foldVertical (challenge : Fin 7 → F) (x : F) : F :=
  ∑ u, coordinateWeight u (eqWeight (finFunctionFinEquiv.symm u) challenge) x

/-- Transpose and batch the received columns. Summing columns against their basis vectors
gives the same scalar as transposing first and taking the row-weighted inner product. -/
def batchColumns (columns : BasisIndex → F) (challenge : Fin 7 → F) : F :=
  ∑ v, foldVertical challenge (columns v) * basisVector v

/-- The opening claim reconstructed from the received columns and the low seven query
coordinates. -/
def reconstruct (zLow : Fin 7 → F) (columns : BasisIndex → F) : F :=
  ∑ v, eqWeight (finFunctionFinEquiv.symm v) zLow * columns v

/-- Evaluate the source bit table at the split query, interpreting unused entries as zero.
Each packed field element supplies the 128 coefficients of a slice of the bit table. -/
def sourceEvaluation {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F) (z : Fin m → F)
    (surplus : Fin s → F) (packed : Cube m → F) : F :=
  ∑ y, prefixWeight nPack z surplus y * foldVertical zLow (packed y)

/-- Check the supplied evaluation, then return the target for the product sumcheck. -/
def headVerify (zLow : Fin 7 → F) (claim : F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) : Option F :=
  if claim = reconstruct zLow columns then some (batchColumns columns challenge) else none

/-- The public multiplier as a Boolean table. The surplus factor belongs to the vertical
weight supplied to `foldVertical`, since row batching is only linear over the bit field. -/
def multiplierTable {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (challenge : Fin 7 → F) (y : Cube m) : F :=
  foldVertical challenge (prefixWeight nPack z surplus y)

/-- Evaluate the public multiplier at the final opening point. -/
def evaluateMultiplier {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (challenge : Fin 7 → F) (query : Fin m → F) : F :=
  evalTable (multiplierTable nPack z surplus challenge) query

/-- The verifier evaluates the multilinear extension of the prover's multiplier table. -/
theorem evaluateMultiplier_eq_eval_mle {m s : ℕ} (nPack : ℕ) (z : Fin m → F)
    (surplus : Fin s → F) (challenge : Fin 7 → F) (query : Fin m → F) :
    evaluateMultiplier nPack z surplus challenge query =
        MvPolynomial.eval query (MvPolynomial.MLE (multiplierTable nPack z surplus challenge)) :=
  evalTable_eq _ _

/-- A Boolean location beyond the prefix has zero multiplier. -/
theorem multiplierTable_eq_zero_of_le {m s : ℕ} {nPack : ℕ} {y : Cube m}
    (z : Fin m → F) (surplus : Fin s → F) (challenge : Fin 7 → F)
    (h : nPack ≤ (finFunctionFinEquiv y).val) :
    multiplierTable nPack z surplus challenge y = 0 := by
  simp [multiplierTable, prefixWeight_eq_zero_of_le z surplus h, foldVertical]

@[simp] private theorem coordinate_zero (i : BasisIndex) : coordinate 0 i = false := by
  simp [coordinate]

/-- A polynomial-basis vector has a single nonzero coordinate, at its own index. -/
@[simp] theorem coordinate_basisVector (u v : BasisIndex) :
    coordinate (basisVector u) v = decide (u = v) := by
  simp [coordinate, basisVector, Fin.val_inj, eq_comm]

private theorem sum_coordinateWeight_basisVector (x : F) :
    (∑ v, coordinateWeight v (basisVector v) x) = x := by
  apply BF128Ghash.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let v : BasisIndex := ⟨i, hi⟩
  have hw :
      coordinateWeight v 1 (∑ u, coordinateWeight u (basisVector u) x) =
        coordinateWeight v 1 x := by
    rw [map_sum, Finset.sum_eq_single v]
    · cases h : coordinate x v <;> simp [coordinateWeight_apply, h]
    · intro u _ huv
      rw [coordinateWeight_apply u]
      split
      · simp [coordinateWeight_apply, huv]
      · exact map_zero _
    · simp
  change (if coordinate (∑ u, coordinateWeight u (basisVector u) x) v then (1 : F) else 0) =
    (if coordinate x v then 1 else 0) at hw
  have hbits : coordinate (∑ u, coordinateWeight u (basisVector u) x) v = coordinate x v := by
    cases h₁ : coordinate (∑ u, coordinateWeight u (basisVector u) x) v <;>
      cases h₂ : coordinate x v <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_ne_one] at hw <;>
      rfl
  exact hbits

private theorem foldVertical_sum {ι : Type} (challenge : Fin 7 → F)
    (s : Finset ι) (f : ι → F) :
    foldVertical challenge (∑ i ∈ s, f i) = ∑ i ∈ s, foldVertical challenge (f i) := by
  simp only [foldVertical, map_sum]
  exact Finset.sum_comm

private theorem foldVertical_coordinateWeight (challenge : Fin 7 → F)
    (v : BasisIndex) (x w : F) :
    foldVertical challenge (coordinateWeight v w x) =
      coordinateWeight v (foldVertical challenge w) x := by
  rw [coordinateWeight_apply v w x, coordinateWeight_apply v (foldVertical challenge w) x]
  split
  · rfl
  · simp [foldVertical]

/-- The sumcheck target derived from honest columns is the sum of the packed table times
the prefix multiplier on the Boolean cube. -/
theorem batchColumns_honestColumns {m s : ℕ} (nPack : ℕ) (z : Fin m → F)
    (surplus : Fin s → F) (challenge : Fin 7 → F) (packed : Cube m → F) :
    batchColumns (honestColumns nPack z surplus packed) challenge =
      ∑ y, packed y * multiplierTable nPack z surplus challenge y := by
  simp only [batchColumns, honestColumns, foldVertical_sum, Finset.sum_mul,
    foldVertical_coordinateWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  conv_rhs => rw [← sum_coordinateWeight_basisVector (packed y), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  cases h : coordinate (packed y) v <;> simp [coordinateWeight_apply, h, multiplierTable, mul_comm]

/-- Honest columns reconstruct the evaluation of the original bit table. -/
theorem reconstruct_honestColumns {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F)
    (z : Fin m → F) (surplus : Fin s → F) (packed : Cube m → F) :
    reconstruct zLow (honestColumns nPack z surplus packed) =
      sourceEvaluation nPack zLow z surplus packed := by
  simp only [reconstruct, honestColumns, sourceEvaluation, foldVertical, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro v _
  simp only [coordinateWeight_apply]
  split <;> simp [mul_comm]

/-- A valid column message produces the batched target. -/
theorem headVerify_reconstruct (zLow : Fin 7 → F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) :
    headVerify zLow (reconstruct zLow columns) columns challenge =
      some (batchColumns columns challenge) := by
  simp [headVerify]

/-- An inconsistent reconstruction is rejected by the head. -/
theorem headVerify_eq_none_of_ne (zLow : Fin 7 → F) (claim : F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) (h : claim ≠ reconstruct zLow columns) :
    headVerify zLow claim columns challenge = none := by
  simp [headVerify, h]

/-- On an honest tensor message and the true source claim, the head accepts and emits the
initial target of the product sumcheck. -/
theorem headVerify_honestColumns {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F)
    (z : Fin m → F) (surplus : Fin s → F) (challenge : Fin 7 → F) (packed : Cube m → F) :
    headVerify zLow (sourceEvaluation nPack zLow z surplus packed)
        (honestColumns nPack z surplus packed) challenge =
      some (∑ y, packed y * multiplierTable nPack z surplus challenge y) := by
  rw [← reconstruct_honestColumns, headVerify_reconstruct, batchColumns_honestColumns]

end Binius.Binius64.RingSwitch
