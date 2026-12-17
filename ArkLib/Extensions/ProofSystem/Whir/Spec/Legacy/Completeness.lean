/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

The theorem statements are adapted from NethermindEth/ArkLibFri,
branch Ferinko/newWhir, revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
The proofs are downstream contributions.
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.StepCompleteness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.ProtocolSoundness
public import ArkLib.OracleReduction.Composition.Sequential.IsPure

/-! # Perfect completeness across the WHIR folding schedule -/

@[expose] public section

namespace Whir.Spec.Completeness

open OracleComp OracleSpec ProtocolSpec MvPolynomial LinearMvExtension ReedSolomon

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

variable [Inhabited F] [NeZero degZ] [NeZero degX]

omit [Inhabited F] [NeZero degZ] [NeZero degX] in
private theorem sumcheck_pure (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F) (k : Fin (num_vars + 1)) :
    (sumcheckReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k).prover
      |>.OutputIsPure := by
  simp only [sumcheckReduction, OracleReduction.liftContext]
  refine Prover.instOutputIsPureLiftContext _ _ (h := ?_)
  simp only [sumcheckRounds, OracleReduction.seqCompose, OracleProver.seqCompose_def]
  apply Prover.OutputIsPure.seqCompose
  intro i
  exact Sumcheck.Spec.SingleRound.instOutputIsPureReduction F num_vars (degZ + degX)
    (booleanDomain F) oSpec (i.castLE (by omega))

private theorem round_pure (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) :
    (oracleReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k t).prover
      |>.OutputIsPure := by
  refine Prover.OutputIsPure.append
    (sumcheckReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k).prover
    (foldReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k t).prover
    (sumcheck_pure oSpec domain k) ?_
  constructor
  refine ⟨?_, ?_⟩
  swap
  · intro st
    rfl

/-- An ordinary round carries the honest relation from one domain to its folded image. -/
theorem oracleReduction_perfectCompleteness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (hd : num_vars ≤ log_order) :
    (oracleReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k t).perfectCompleteness
      init impl (relationPre domain num_vars) (relationPre (domain.subdomain k) (num_vars - k)) :=
  OracleReduction.append_perfectCompleteness_of_guarded_verifiers
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k)
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t)
    (Soundness.sumcheckGuarded oSpec domain k) (Soundness.foldGuarded oSpec domain k t hd)
    (fun _ ↦ Or.inr rfl)
    (sumcheckReduction_perfectCompleteness init impl domain k hd)
    (fun st ↦ foldReduction_perfectCompleteness (pure st) impl domain k t hd)

private theorem domain_le (params : FoldingParams num_vars) (hd : num_vars ≤ log_order) (i : ℕ) :
    numVarsRec num_vars params.num_sumcheck_rounds i ≤
      subdomainRec_aux log_order params.num_sumcheck_rounds i := by
  rw [numVarsRec_eq, subdomainRec_aux_eq]
  exact Nat.sub_le_sub_right hd _

private theorem chain_pure (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F) (params : FoldingParams num_vars) :
    (reduction (degZ := degZ) (degX := degX) oSpec domain params).prover.OutputIsPure := by
  simp only [reduction, OracleReduction.seqCompose, OracleProver.seqCompose_def]
  apply Prover.OutputIsPure.seqCompose
  intro i
  exact round_pure (degZ := degZ) (degX := degX) oSpec
    (subdomainRec domain params.num_sumcheck_rounds i)
    ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
    (params.num_queries i)

/-- Perfect completeness of WHIR. -/
theorem reductionFinalFull_perfectCompleteness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinalFull (degZ := degZ) (degX := degX) oSpec domain params).perfectCompleteness
      init impl (relationPre domain num_vars) Set.univ := by
  let r := params.num_whir_rounds
  let step := params.num_sumcheck_rounds
  let D := subdomainRec domain step
  let m := numVarsRec num_vars step
  let k (i : Fin (r + 1)) : Fin (m i + 1) :=
    ⟨step i, params.num_sumcheck_rounds_lt (round := i)⟩
  let T (i : Fin (r + 1)) := relationPre (degZ := degZ) (degX := degX) (D i) (m i)
  let L := Fin.last r
  let R := reductionRound (degZ := degZ) (degX := degX) oSpec domain params
  let G (i : Fin r) := Soundness.roundGuarded (degZ := degZ) (degX := degX) oSpec
    (D i) (k i.castSucc) (params.num_queries i) (domain_le params h_domain i)
  let A := reduction (degZ := degZ) (degX := degX) oSpec domain params
  let B := lastRound (degZ := degZ) (degX := degX) oSpec domain params
  let H : A.verifier.toVerifier.GuardedForm := by
    simp only [A, reduction, OracleReduction.seqCompose]
    erw [OracleVerifier.seqCompose_toVerifier]
    apply Verifier.GuardedForm.seqCompose
    exact G
  have hchain : A.perfectCompleteness init impl (T 0) (T L) :=
    OracleReduction.seqCompose_perfectCompleteness_of_guarded_verifiers
      (StatementRound F num_vars degZ degX step) (OracleStatementRound domain step)
      (WitnessRound F num_vars step) init impl T R
      (fun i ↦ round_pure (degZ := degZ) (degX := degX) oSpec (D i) (k i.castSucc)
        (params.num_queries i)) G
      (fun i st ↦ oracleReduction_perfectCompleteness (degZ := degZ) (degX := degX)
        (pure st) impl (D i) (k i.castSucc) (params.num_queries i) (domain_le params h_domain i))
  let J : B.verifier.toVerifier.GuardedForm :=
    Soundness.sumcheckGuarded (degZ := degZ) (degX := degX) oSpec (D r) (k L)
  have hlast : (A.append B).perfectCompleteness init impl (T 0)
      (relationMid (D r) (m r) (k L)) :=
    OracleReduction.append_perfectCompleteness_of_guarded_verifiers A B H J
      (fun _ ↦ Or.inl (chain_pure oSpec domain params)) hchain
      (fun st ↦ sumcheckReduction_perfectCompleteness (pure st) impl (D r) (k L)
        (domain_le params h_domain r))
  exact OracleReduction.append_perfectCompleteness_of_guarded_verifiers
    (A.append B) (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params)
    (OracleVerifier.appendGuardedForm (V₁ := A.verifier) (V₂ := B.verifier) H J)
    (Soundness.finalGuarded oSpec domain params h_domain)
    (fun _ ↦ Or.inr rfl) hlast
    (fun st ↦ reductionFinal_perfectCompleteness (pure st) impl domain params h_domain)

end Whir.Spec.Completeness
