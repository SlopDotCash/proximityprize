/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Verified-zkEVM/ArkLib PR #1669 (b3511947445b3393d887344bb610ad42ff5f7cca).
-/
module

public import ArkLib.OracleReduction.Composition.Sequential.General

/-! # Reading messages from a composed verifier's output oracles -/

@[expose] public section

open ProtocolSpec OracleComp OracleSpec

namespace ProtocolSpec

variable {m n : ℕ} {pSpec₁ : ProtocolSpec m} {pSpec₂ : ProtocolSpec n}

/-- `Messages.fst` transports along `MessageIdx.inl`; the two agree up to the type transport. -/
theorem Messages.fst_heq (messages : (pSpec₁ ++ₚ pSpec₂).Messages) (i : pSpec₁.MessageIdx) :
    HEq (Messages.fst messages i) (messages (MessageIdx.inl i)) := by
  unfold Messages.fst
  exact cast_heq _ _

/-- `Messages.snd` transports along `MessageIdx.inr`; the two agree up to the type transport. -/
theorem Messages.snd_heq (messages : (pSpec₁ ++ₚ pSpec₂).Messages) (i : pSpec₂.MessageIdx) :
    HEq (Messages.snd messages i) (messages (MessageIdx.inr i)) := by
  unfold Messages.snd
  exact cast_heq _ _

end ProtocolSpec

namespace OracleVerifier

variable {ι : Type} {oSpec : OracleSpec ι}
    {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type}
    {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type}
    {n : ℕ} {pSpec : ProtocolSpec n}
    [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
    [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
    [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]

/-- An embedded output oracle that `embed` sends to a prover message carries exactly that
message. The equality is heterogeneous because `OStmtOut i` and `pSpec.Message j` are equal only
propositionally, via `output.hEq`. -/
theorem materializeOutputOracle_heq_messages
    (output : OracleOutputEmbedding OStmtIn pSpec.Message OStmtOut)
    (challenges : pSpec.Challenges) (oStmt : ∀ i, OStmtIn i) (messages : pSpec.Messages)
    (i : ιₛₒ) (j : pSpec.MessageIdx) (hij : output.embed i = Sum.inr j) :
    HEq (materializeOutputOracle (oSpec := oSpec) (Sum.inl output) challenges oStmt messages i)
      (messages j) := by
  unfold materializeOutputOracle
  dsimp only
  split
  · rename_i _ h
    rw [hij] at h
    exact absurd h (by simp)
  · rename_i _ h
    rw [hij] at h
    cases (Sum.inr.inj h).symm
    exact eqRec_heq_iff.mpr (eqRec_heq_iff.mpr HEq.rfl)

/-- Reading a round-local value out of the materialized output of a sequential composition.

If every component verifier exposes, in its output oracles, the message it indexes with `msg`
(hypothesis `hf`, phrased via the read-out `f`), then the composed verifier's materialized output
exposes the *last* component's message. This is the fact needed to relate an output-oracle
embedding that points at a late prover message to the composed verifier's semantics. -/
theorem seqCompose_materializeOutput_last :
    ∀ {m : ℕ}
      {Stmt : Fin (m + 2) → Type}
      {ιₛ : Fin (m + 2) → Type} {OStmt : (i : Fin (m + 2)) → ιₛ i → Type}
      (Oₛ : ∀ i, ∀ j, OracleInterface (OStmt i j))
      {arity : Fin (m + 1) → ℕ} {pSpec : ∀ i, ProtocolSpec (arity i)}
      (Oₘ : ∀ i, ∀ j, OracleInterface ((pSpec i).Message j))
      (V : (i : Fin (m + 1)) → OracleVerifier oSpec (Stmt i.castSucc) (OStmt i.castSucc)
        (Stmt i.succ) (OStmt i.succ) (pSpec i))
      {T : Type} (f : (i : Fin (m + 1)) → (∀ j, OStmt i.succ j) → T)
      (msg : (i : Fin (m + 1)) → (pSpec i).MessageIdx)
      (_hf : ∀ (i : Fin (m + 1)) ch oS ms,
        HEq (f i ((V i).materializeOutput (Oₛᵢ := Oₛ i.castSucc) (Oₘ := Oₘ i)
          (Oₛₒ := Oₛ i.succ) ch oS ms)) (ms (msg i)))
      (challenges : (ProtocolSpec.seqCompose pSpec).Challenges)
      (oStmt : ∀ j, OStmt 0 j)
      (messages : (ProtocolSpec.seqCompose pSpec).Messages),
      HEq (f (Fin.last m)
            ((seqCompose (Oₛ := Oₛ) (Oₘ := Oₘ) Stmt OStmt V).materializeOutput
              challenges oStmt messages))
        (messages (sigmaMessageIdxToSeqCompose (Fin.last m) (msg (Fin.last m)))) := by
  intro m
  induction m with
  | zero =>
    intro Stmt ιₛ OStmt Oₛ arity pSpec Oₘ V T f msg hf challenges oStmt messages
    have h1 : (seqCompose (Oₛ := Oₛ) (Oₘ := Oₘ) Stmt OStmt V).materializeOutput
          challenges oStmt messages
        = (V 0).materializeOutput (Oₛᵢ := Oₛ 0) (Oₘ := Oₘ 0) (Oₛₒ := Oₛ 1)
            (challenges.fst : (pSpec 0).Challenges) oStmt
            (messages.fst : (pSpec 0).Messages) := rfl
    rw [h1]
    exact HEq.trans (hf 0 _ _ _) (Messages.fst_heq messages (msg 0))
  | succ m ih =>
    intro Stmt ιₛ OStmt Oₛ arity pSpec Oₘ V T f msg hf challenges oStmt messages
    change (pSpec 0 ++ₚ ProtocolSpec.seqCompose (fun i => pSpec i.succ)).Challenges at challenges
    change (pSpec 0 ++ₚ ProtocolSpec.seqCompose (fun i => pSpec i.succ)).Messages at messages
    have h1 : (seqCompose (Oₛ := Oₛ) (Oₘ := Oₘ) Stmt OStmt V).materializeOutput
          challenges oStmt messages
        = (seqCompose (Oₛ := fun i => Oₛ i.succ) (Oₘ := fun i => Oₘ i.succ)
              (Stmt ∘ Fin.succ) (fun i => OStmt i.succ) (fun i => V i.succ)).materializeOutput
            challenges.snd
            ((V 0).materializeOutput (Oₛᵢ := Oₛ 0) (Oₘ := Oₘ 0) (Oₛₒ := Oₛ 1)
              challenges.fst oStmt messages.fst)
            messages.snd := rfl
    rw [h1]
    refine HEq.trans
      (ih (Stmt := Stmt ∘ Fin.succ) (ιₛ := fun i => ιₛ i.succ) (OStmt := fun i => OStmt i.succ)
        (arity := fun i => arity i.succ) (pSpec := fun i => pSpec i.succ)
        (fun i => Oₛ i.succ) (fun i => Oₘ i.succ) (fun i => V i.succ)
        (fun i => f i.succ) (fun i => msg i.succ)
        (fun i ch oS ms => hf i.succ ch oS ms) _ _ _) ?_
    exact Messages.snd_heq messages _

end OracleVerifier
