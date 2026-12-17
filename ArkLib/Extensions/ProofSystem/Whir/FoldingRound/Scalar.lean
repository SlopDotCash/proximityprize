/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1824 at ae05ef379c103134d7cc2c4529fa738f70bce0ea
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
public import ArkLib.Extensions.ProofSystem.Whir.FoldingRound
public import ArkLib.ProofSystem.Sumcheck.Codec

/-! # Scalar folding and the Boolean Sum-check codec -/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset Polynomial ReedSolomon

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

section OmitCoeff

open Sumcheck Sumcheck.Impl.Representation

/-- For a fixed claim `σ`, the WHIR wire pair `(a, b)` corresponds bijectively to the
`omitCoeff 1` message `![a, σ - b]`. The inverse sends `![a, c]` to `(a, σ - c)`. -/
def scalarMsgEquivOmitCoeffOne (σ : F) : F × F ≃ (Fin 2 → F) :=
  (Equiv.prodCongr (Equiv.refl F) (Equiv.subLeft σ)).trans (finTwoArrowEquiv F).symm

/-- The missing linear coefficient of the Boolean quadratic is `b - 2 * a`.
This identity holds over fields in any universe. -/
theorem scalarFoldValue_eq_quadratic (σ r a b : F) :
    a + (b - 2 * a) * r + (σ - b) * r ^ 2 = scalarFoldValue σ r a b := by
  unfold scalarFoldValue
  ring

-- The pinned Sum-check codec takes its coefficient field in Type.
variable {K : Type} [Field K]

/-- At every challenge `r`, the polynomial that D21's Boolean `omitCoeff 1` decoder reads from
`![a, σ - b]` evaluates to the scalar fold value for the WHIR wire pair `(a, b)`.
`scalarMsgEquivOmitCoeffOne` gives the bijection between these message formats. -/
theorem scalarFoldValue_eq_omitCoeff_one [DecidableEq K] (σ r a b : K) :
    evaluate K 2
        ((Codec.omitCoeff (1 : Fin 3)).decode (Rule.grid ![(0 : K), 1]) σ ![a, σ - b]) r =
      scalarFoldValue σ r a b := by
  have e0 (x : K) : Fin.insertNth (α := fun _ : Fin 3 => K) 1 x ![a, σ - b] 0 = a := rfl
  have e1 (x : K) : Fin.insertNth (α := fun _ : Fin 3 => K) 1 x ![a, σ - b] 1 = x := by
    simp
  have e2 (x : K) : Fin.insertNth (α := fun _ : Fin 3 => K) 1 x ![a, σ - b] 2 = σ - b := rfl
  rw [Codec.omitCoeff_decode, evaluate_ofFn, Fin.sum_univ_three, e0, e1, e2]
  simp [Rule.coeffWeight_grid, Fin.sum_univ_two, scalarFoldValue, Fin.succAbove]
  ring

end OmitCoeff

variable [Fintype F] [DecidableEq F] [Fintype ι]

/-! ### Folding by a history of challenges -/

/-- **The scalar fold of a column by a history is `Whir.foldColumn`.** Take the challenges `α`
as a history with trivial pre-challenges, oldest first. Folding a column by the history gives
the column folded by `α` in the data layer, its multilinear extension at `α`. -/
theorem FoldingRound.scalar_foldList {k : ℕ} (z : F) (α : Fin k → F) (col : Fin (2 ^ k) → F) :
    (scalar F ι c).foldList z (List.ofFn fun i => (PUnit.unit, α i)) col =
      Whir.foldColumn α col := by
  induction k with
  | zero => simp [FoldingRound.foldList, Whir.foldColumn, tableEval, eqKernel]
  | succ k ih =>
    rw [List.ofFn_succ, FoldingRound.foldList]
    refine (ih (Fin.tail α) (partialEvalLow (α 0) col)).trans ?_
    exact (tableEval_partialEvalLow (α 0) col (Fin.tail α)).trans
      (congrArg (tableEval col) (Fin.cons_self_tail α))

/-- **The scalar fold of a message by a history is `Whir.foldRows`.** Take the challenges `α`
as a history with trivial pre-challenges, oldest first. Folding a message with `k` row bits by
the history gives its rows combined by the multilinear weights at `α`. -/
theorem FoldingRound.scalar_foldMsgs {k : ℕ} (α : Fin k → F) (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, α i)) m = Whir.foldRows α m := by
  induction k with
  | zero =>
    funext w
    have hα : α = bitsOf ⟨0, Nat.two_pow_pos 0⟩ := funext fun i => i.elim0
    change _ = tableEval (fun u => rows 0 m u w) α
    rw [hα, tableEval_bitsOf]
    simp [FoldingRound.foldMsgs, rows]
  | succ k ih =>
    rw [List.ofFn_succ, FoldingRound.foldMsgs, foldRows_succ]
    exact ih (Fin.tail α) (partialEvalLow (α 0) (m ∘ Fin.cast (two_pow_succ_add_comm k c)))

/-- **The scalar case of `FoldingRound.consistent_interleavedWord`**, from the identity
`EvaluableCode.foldColumn_interleavedWord` of the data layer. For the scalar fold, the interleaved
word of every message is consistent with the folded message, under every evaluable code and every
field value of the positions. Unlike the general case, it needs no row bound. -/
theorem FoldingRound.scalar_consistent_interleavedWord {k : ℕ} (dom : ι → F)
    (C : EvaluableCode F c ι) (α : Fin k → F) (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).Consistent dom C (List.ofFn fun i => (PUnit.unit, α i))
      (C.interleavedWord k m)
      ((scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, α i)) m) := by
  intro x
  rw [scalar_foldList, scalar_foldMsgs, EvaluableCode.foldColumn_interleavedWord]

/-- **The bit order of the scalar fold on columns: the oldest challenge folds the lowest bit.**
If challenge `i` of the history, counted from the oldest, is bit `i` of the index `u`, the bit of
weight `2 ^ i`, then the fold of a column is its entry at `u`. -/
theorem FoldingRound.scalar_foldList_bitsOf {k : ℕ} (z : F) (u : Fin (2 ^ k))
    (col : Fin (2 ^ k) → F) :
    (scalar F ι c).foldList z (List.ofFn fun i => (PUnit.unit, bitsOf (F := F) u i)) col =
      col u := by
  rw [scalar_foldList, Whir.foldColumn, tableEval_bitsOf]

/-- **The bit order of the scalar fold on messages: the oldest challenge folds the lowest row
bit.** If challenge `i` of the history, counted from the oldest, is bit `i` of the row index `u`,
then the fold of a message with `k` row bits is its row `u`. -/
theorem FoldingRound.scalar_foldMsgs_bitsOf {k : ℕ} (u : Fin (2 ^ k))
    (m : Fin (2 ^ (k + c)) → F) :
    (scalar F ι c).foldMsgs (List.ofFn fun i => (PUnit.unit, bitsOf (F := F) u i)) m =
      rows k m u := by
  rw [scalar_foldMsgs]
  funext w
  exact tableEval_bitsOf (fun v => rows k m v w) u

end Whir
