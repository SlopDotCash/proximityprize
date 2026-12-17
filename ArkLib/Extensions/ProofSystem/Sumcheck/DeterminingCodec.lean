/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from nicarq/ArkLib (bef974e0aa6a683dd35ad07795db9d5462d7dde3).
-/
module

public import ArkLib.ProofSystem.Sumcheck.WeightedLoop

/-!
# Acceptance for weighted Sum-check with determining codecs

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Sumcheck.WeightedSummand

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ} (S : WeightedSummand R deg d)
  (C : Codec R deg)

variable [Nontrivial R]

/-- When decoding determines the rule at every round, every transcript passes all round
checks. This says nothing about the truth of the final claim. -/
theorem eval_sumcheckWith_checks_of_determines (n : ℕ) (W : Type)
    (c : R × S.Stmt n) (o : (S.Oracle n).Data) (tr : OracleTranscript (C.sumcheckProtocolSpec n))
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Determines (S.rule x)) :
    ∀ chk ∈ ((S.sumcheckWith C n W c).eval o tr).1, chk.holds = true := by
  induction n with
  | zero => exact fun _ h ↦ (List.not_mem_nil h).elim
  | succ n ih =>
    obtain ⟨msg, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.roundWith C n W (t, x)) (S.sumcheckWith C n W) o
      (⟨msg, r, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) tr
    rw [show ((S.sumcheckWith C (n + 1) W (t, x)).eval o ⟨msg, r, tr⟩).1 = _ from
      congrArg Prod.fst h]
    simp only [S.check_roundWith_of_determines C n W t x (hC (Fin.last n) x) o msg r,
      List.singleton_append, List.forall_mem_cons]
    exact ⟨trivial, ih _ _ tr (fun k ↦ hC k.castSucc)⟩

/-- For a codec that determines every round rule, valid acceptance is equivalent to the
final claim on the decoded transcript belonging to the output language. -/
theorem validAcceptance_sumcheckWith_iff_of_determines (n : ℕ) (c : R × S.Stmt n)
    (o : (S.Oracle n).Data) (tr : OracleTranscript (C.sumcheckProtocolSpec n))
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Determines (S.rule x)) :
    (Choreo.oracleVerifier (S.sumcheckWith C n)).validAcceptance (c, o) tr (S.language 0) ↔
      let full := S.decodeTranscript C n c tr
      let r := sumcheckChallenges R deg n full
      ((sumcheckTarget R deg n c.1 full, S.fixStmts r c.2), (S.fixOracles r).f o) ∈
        S.language 0 := by
  rw [Choreo.oracleVerifier_validAcceptance_iff,
    and_iff_right (S.eval_sumcheckWith_checks_of_determines C n Unit c o tr hC),
    S.eval_sumcheckWith, S.eval_sumcheckWith_output]

end Sumcheck.WeightedSummand
