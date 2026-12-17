/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1824 at ae05ef379c103134d7cc2c4529fa738f70bce0ea
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound
public import ArkLib.Extensions.ProofSystem.Whir.ProductEncoding
public import ArkLib.Extensions.ProofSystem.Whir.Claim

/-! # Folding a history of challenges -/

@[expose] public section

namespace Whir

open scoped BigOperators ENNReal
open Finset

universe u

variable {F : Type u} [Field F] {ι : Type*} {c : ℕ}

namespace FoldingRound

variable (R : FoldingRound F ι c)

/-! ## Folding by a list of challenges -/

/-- A column of row values folded by the challenges of a list, oldest first, at the position with
field value `z`. Each challenge folds the lowest row bit with `foldColumn`, and the result is the
value of the one row left. If the list is longer or shorter than the row bits, the result is
junk. An honest transcript has as many challenges as row bits. -/
def foldList (z : F) : List (R.PreChal × R.Chal) → {n : ℕ} → (Fin (2 ^ n) → F) → F
  | [], n, col => col ⟨0, Nat.two_pow_pos n⟩
  | _ :: _, 0, col => col ⟨0, Nat.two_pow_pos 0⟩
  | p :: hs, _ + 1, col => foldList z hs (R.foldColumn p.1 p.2 z col)

/-- A message with `k` row bits folded by the challenges of a list, oldest first. Each challenge
folds the lowest row bit with `foldMessage`, and the result is the message with no row bits. If
the list is longer or shorter than `k`, the result is junk. An honest transcript has `k`
challenges. -/
def foldMsgs : List (R.PreChal × R.Chal) → {k : ℕ} → (Fin (2 ^ (k + c)) → F) → Fin (2 ^ c) → F
  | [], k, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c k))⟩
  | _ :: _, 0, m => fun w =>
      m ⟨w.val, w.2.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left c 0))⟩
  | p :: hs, k + 1, m =>
      foldMsgs hs (R.foldMessage p.1 p.2 (m ∘ Fin.cast (two_pow_succ_add_comm k c)))

/-- The word `f` is consistent with the message `m` under the challenges `hist`: folding the column
of `f` at every position `x` by `hist`, with `dom x` as the field value of `x`, gives the encoding
of `m` under the evaluable code `C` at `x`. This is the relation between the old word and the
folded message after a folding loop. The code need not be a product encoding. -/
def Consistent (dom : ι → F) (C : EvaluableCode F c ι) (hist : List (R.PreChal × R.Chal))
    {k : ℕ} (f : ι → Fin (2 ^ k) → F) (m : Fin (2 ^ c) → F) : Prop :=
  ∀ x, R.foldList (dom x) hist (f x) = C.enc m x

/-- **The folded word reads as the encoding of the folded message.** Take `k` row bits, a message
`m` whose rows are below `D`, and the row bound with room for `k` rounds of growth. Folding the
columns of the honest interleaved word by `k` challenges gives the encoding of the message folded
by the same challenges, at every position. This is the relation that the read phase of WHIR
assumes between the old word and the folded message. For the scalar fold it holds for every
message and every evaluable code (`FoldingRound.scalar_consistent_interleavedWord`). -/
theorem consistent_interleavedWord (E : ProductEncoding F c ι) (hC : ∀ j, R.Complete E j)
    (hist : List (R.PreChal × R.Chal)) (k D : ℕ) (hlen : hist.length = k)
    (hD : D + k * R.growth ≤ 2 ^ c) (m : Fin (2 ^ (k + c)) → F) (hm : RowsSupportLT k D m) :
    R.Consistent E.dom E.toEvaluableCode hist (E.toEvaluableCode.interleavedWord k m)
      (R.foldMsgs hist m) := by
  induction hist generalizing k D with
  | nil =>
    subst k
    intro x
    rw [foldList, EvaluableCode.interleavedWord]
    have hrow : rows 0 m ⟨0, Nat.two_pow_pos 0⟩ = R.foldMsgs [] m := by
      funext w
      simp [rows, foldMsgs]
    exact congrArg (fun v => E.toEvaluableCode.enc v x) hrow
  | cons p hist ih =>
    cases k with
    | zero => simp at hlen
    | succ j =>
      have hrest : D + R.growth + j * R.growth ≤ 2 ^ c := by
        rw [Nat.succ_mul] at hD
        omega
      have hstep : D + R.growth ≤ 2 ^ c := by omega
      let m' := m ∘ Fin.cast (two_pow_succ_add_comm j c)
      have hcol := (hC j).column p.1 p.2 m' D hstep hm
      have hrows := (hC j).headroom p.1 p.2 m' D hstep hm
      intro x
      rw [foldList, foldMsgs]
      exact (congrArg (R.foldList (E.dom x) hist) (hcol x)).trans
        (ih j _ (by simpa using hlen) hrest _ hrows x)

end FoldingRound

end Whir
