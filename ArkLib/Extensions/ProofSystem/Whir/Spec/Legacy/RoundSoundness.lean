/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Ferinko/newWhir (20d8b00d1aa47d366829a6a5281b9de9fda4dbd3).
-/
module

public import ArkLib.OracleReduction.Security.BadEvents
public import ArkLib.Extensions.ProofSystem.Whir.Spec.SoundnessRelations
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Soundness

/-!
# Conditional WHIR round soundness

The fold and final rounds reduce to local bounds on challenge probabilities and to
specifications of the two verifiers. The reduction proofs take these as explicit hypotheses.
The error schedule covers the sumcheck rounds as well. The complete composition
proof in `Legacy.ProtocolSoundness` discharges these local hypotheses.
-/

@[expose]
public section

namespace Whir

namespace Spec

namespace Soundness

open NNReal ENNReal OracleComp OracleSpec ProtocolSpec LinearMvExtension

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

section Definitions

/-- The statement output by `foldVerifier`, with `g = Fold(f, α)`. -/
noncomputable abbrev foldOutputStatement
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (g : Fin (2 ^ (log_order - k)) → F)
    (z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ (log_order - k)))
    (γ : F) :
    Statement F (num_vars - k) degZ degX :=
  nextStatement domain k statement sumcheckStatement.target sumcheckStatement.challenges
    z0 y0 shiftPoints γ (g ∘ shiftPoints)

/-- The checks of `verifierFinal`, with `g = Fold(f, α)`. -/
abbrev finalChecks
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (g : Fin (2 ^ (log_order - k)) → F)
    (f_hat : MvPolynomial.restrictDegree (Fin (num_vars - k)) F 1)
    (rs : Fin t → Fin (2 ^ (log_order - k))) :
    Prop :=
  finalCheck domain k statement sumcheckStatement.target sumcheckStatement.challenges
    f_hat rs (g ∘ rs)

end Definitions

section Assumptions

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Out-of-domain sample (Theorem 5.2 item 2, Lemma 4.25 of [ACFY24b]). -/
def OutOfDomainBound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (δ ℓ : ℝ≥0) : Prop :=
  ∀ (_h_domain : m ≤ log_order)
    (_h_list : Code.IsListDecodable
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) δ ℓ)
    (f : Fin (2 ^ log_order) → F),
    Pr{let z ← $ᵗ F}[OodCollision domain m f δ z] ≤
      (outOfDomainError F m ℓ : ℝ≥0)

/-- Shift queries and combination randomness (Theorem 5.2 item 3, Claim 5.4 of [ACFY24b]). -/
def ShiftBound
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0) : Prop :=
  ∀ (_h_domain : num_vars ≤ log_order)
    (_h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (oracleStatement' : ∀ i, OracleStatementPre (domain.subdomain k) i)
    (z0 y0 : F)
    (_h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language)
    (_h_ood : ¬ OodCollision (domain.subdomain k) (num_vars - k)
      (OracleStatement.codewordWord (domain.subdomain k) (oracleStatement' .CodeWord)) δ' z0),
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ (log_order - k))) × F)}[
      (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
            k sumcheckStatement.challenges)
          z0 y0 c.1 c.2,
        oracleStatement') ∈
        (relationPre (domain.subdomain k) (num_vars - k) δ').language] ≤
      (shiftError F t δ ℓ : ℝ≥0)

/-- Final queries (Theorem 5.2 item 5 of [ACFY24b]). -/
def FinalBound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ : ℝ≥0) : Prop :=
  ∀ (_h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (f_hat : MvPolynomial.restrictDegree (Fin (num_vars - k)) F 1)
    (_h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars k δ).language),
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ (log_order - k)))}[
      finalChecks domain k statement sumcheckStatement
        (ProximityGap.iteratedFoldWord domain
          (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
          k sumcheckStatement.challenges)
        f_hat rs] ≤
      (finalError t δ : ℝ≥0)

/-- `foldVerifier` outputs `foldOutputStatement` and the folded function. -/
def FoldVerifierSpec
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ) : Prop :=
  ∀ (_h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars k)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (transcript : FullTranscript (foldPSpec domain k t)),
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((foldVerifier oSpec domain num_vars k t).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      out ≠
        (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
            k sumcheckStatement.challenges)
          (transcript.challenges foldPSpec.outOfDomainSample)
          (transcript.messages foldPSpec.outOfDomainAnswer)
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).1
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).2,
        (fun i : OracleIdxPre ↦ match i with
          | .CodeWord => transcript.messages foldPSpec.foldedFunction :
          ∀ i, OracleStatementPre (domain.subdomain k) i))] = 0

/-- `verifierFinal` accepts only if `finalChecks` holds, and outputs its input. -/
def FinalVerifierSpec
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars) : Prop :=
  ∀ (_h_domain : num_vars ≤ log_order)
    (statement :
      StatementRound F num_vars degZ degX params.num_sumcheck_rounds
        (Fin.last params.num_whir_rounds))
    (sumcheckStatement :
      Sumcheck.Spec.StatementRound F
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
    (oracleStatement :
      ∀ i, OracleStatementPre
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds) i)
    (transcript :
      FullTranscript
        (pSpecFinal F
          (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds -
            params.num_sumcheck_rounds params.num_whir_rounds)
          (params.num_queries params.num_whir_rounds)
          (params.num_sumcheck_rounds params.num_whir_rounds)
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))),
    Pr{let out ← (OptionT.mk do
      (simulateQ impl ((verifierFinal oSpec domain params).toVerifier.run
        ((statement, sumcheckStatement), oracleStatement) transcript)).run' (← init))}[
      ¬ (finalChecks
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          statement sumcheckStatement
          (ProximityGap.iteratedFoldWord
            (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
            (OracleStatement.codewordWord
              (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
              (oracleStatement .CodeWord))
            (params.num_sumcheck_rounds params.num_whir_rounds)
            sumcheckStatement.challenges)
          (transcript.messages ⟨0, rfl⟩)
          (transcript.challenges ⟨1, rfl⟩) ∧
        out = ((statement, sumcheckStatement), oracleStatement))] = 0

end Assumptions

section RoundByRound

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Round-by-round soundness of the fold step (Theorem 5.2 items 2 and 3 of [ACFY24b]). -/
theorem foldReduction_rbrSoundness_of_bounds
    [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_ood_bound : OutOfDomainBound (domain.subdomain k) (num_vars - k) δ' ℓ)
    (h_shift : ShiftBound (degZ := degZ) (degX := degX) domain k t δ δ' ℓ)
    (h_verify : FoldVerifierSpec (degZ := degZ) (degX := degX) init impl domain k t)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationMid domain num_vars k δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (fun i ↦
        if i = foldPSpec.outOfDomainSample
        then outOfDomainError F (num_vars - k) ℓ
        else shiftError F t δ ℓ) := by
  refine Verifier.rbrSoundness_of_badEvents (pSpec := foldPSpec domain k t)
    (relationMid (degZ := degZ) (degX := degX) domain num_vars k δ).language
    (fun i stmt tr ↦
      (∃ h : i.val.val = 1,
        OodCollision (domain.subdomain k) (num_vars - k)
          (OracleStatement.codewordWord (domain.subdomain k) (tr.read 0 (by simp)))
          δ' (tr.read 1 (by simp [h]))) ∨
      (∃ h : i.val.val = 3,
        (foldOutputStatement domain k stmt.1.1 stmt.1.2
            (ProximityGap.iteratedFoldWord domain
              (OracleStatement.codewordWord domain (stmt.2 .CodeWord))
              k stmt.1.2.challenges)
            (tr.read 1 (by simp [h])) (tr.read 2 (by simp [h]))
            (tr.read 3 (by simp [h])).1 (tr.read 3 (by simp [h])).2,
          (fun i : OracleIdxPre ↦ match i with
            | .CodeWord => tr.read 0 (by simp) :
            ∀ i, OracleStatementPre (domain.subdomain k) i)) ∈
          (relationPre (domain.subdomain k) (num_vars - k) δ').language))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      h_verify h_domain statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    rintro out h_out rfl
    exact h_bad ⟨3, rfl⟩ (Or.inr ⟨rfl, h_out⟩)
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr h_state
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (h_ood_bound
          (Nat.sub_le_sub_right h_domain _) h_list
          (OracleStatement.codewordWord (domain.subdomain k) (tr.read 0 (by simp))))
      rintro c (⟨_, h_ood⟩ | ⟨h, _⟩)
      · simpa using h_ood
      · exact absurd h (by simp)
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (h_shift h_domain h_list statement sumcheckStatement
          oracleStatement
          (fun i : OracleIdxPre ↦ match i with
            | .CodeWord => tr.read 0 (by simp))
          (tr.read 1 (by simp)) (tr.read 2 (by simp)) h_stmt
          (fun h_ood ↦ h_state (Or.inr ⟨⟨1, rfl⟩, by simp, Or.inl ⟨rfl, h_ood⟩⟩)))
      rintro c (⟨h, _⟩ | ⟨_, h_out⟩)
      · exact absurd h (by simp)
      · simpa using h_out

omit [Fintype F] in
/-- Round-by-round soundness of the final step (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem reductionFinal_rbrSoundness_of_bounds
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ : ℕ → ℝ≥0)
    (h_query : FinalBound (degZ := degZ) (degX := degX)
      (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
      (num_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds))
    (h_verify : FinalVerifierSpec (degZ := degZ) (degX := degX) init impl domain params)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params).verifier.rbrSoundness
      init impl
      (relationLastRound domain params δ).language
      (relationFinal domain params).language
      (fun _ ↦
        finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) := by
  refine Verifier.rbrSoundness_of_badEvents
    (relationLastRound (degZ := degZ) (degX := degX) domain params δ).language
    (fun i stmt tr ↦ ∃ h : i.val.val = 1,
      finalChecks
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        stmt.1.1 stmt.1.2
        (ProximityGap.iteratedFoldWord
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          (OracleStatement.codewordWord
            (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
            (stmt.2 .CodeWord))
          (params.num_sumcheck_rounds params.num_whir_rounds)
          stmt.1.2.challenges)
        (tr.read 0 (by simp))
        (tr.read 1 (by simp [h])))
    init impl _ _ ?_ _ ?_
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ tr _ h_bad
    have h_spec :=
      h_verify h_domain statement sumcheckStatement
        oracleStatement tr
    refine le_antisymm (le_trans (prEvent_mono _ _ _ ?_) h_spec.le) bot_le
    intro out _ h_checks
    exact h_bad ⟨1, rfl⟩ ⟨rfl, h_checks.1⟩
  · rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ h_stmt ⟨⟨i, h_i⟩, h_dir⟩ tr _
    interval_cases i
    · exact nomatch h_dir
    · refine le_trans (prEvent_mono _ _ _ ?_)
        (h_query
          (by rw [numVarsRec_eq, subdomainRec_aux_eq]; exact Nat.sub_le_sub_right h_domain _)
          statement sumcheckStatement oracleStatement (tr.read 0 (by simp)) h_stmt)
      rintro c ⟨_, h_checks⟩
      simpa using h_checks

/-- Errors assigned to the challenges of a single iteration. -/
noncomputable def roundError
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0)
    (i : Fin params.num_whir_rounds) :
    (pSpecDefeqViable domain num_vars degZ degX params.num_sumcheck_rounds
      (params.num_queries i.1) i
      (params.num_sumcheck_rounds_lt (round := i.castSucc))).ChallengeIdx → ℝ≥0 :=
  Sum.elim
    (fun _ ↦ sumcheckError F degZ degX (ℓ i) (err i))
    (fun c ↦
      if c = foldPSpec.outOfDomainSample
      then outOfDomainError F (numVarsRec num_vars params.num_sumcheck_rounds (i + 1)) (ℓ (i + 1))
      else shiftError F (params.num_queries i) (δ i) (ℓ (i + 1))) ∘
    ChallengeIdx.sumEquiv.symm

/-- The errors of the WHIR protocol. -/
noncomputable def fullError
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0) :
    (pSpecFull domain degZ degX params).ChallengeIdx → ℝ≥0 :=
  Sum.elim
    (Sum.elim
      (fun c ↦
        letI ij := seqComposeChallengeIdxToSigma c
        roundError domain degZ degX params δ ℓ err ij.1 ij.2)
      (fun _ ↦
        sumcheckError F degZ degX (ℓ params.num_whir_rounds) (err params.num_whir_rounds)) ∘
      ChallengeIdx.sumEquiv.symm)
    (fun _ ↦
      finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) ∘
    ChallengeIdx.sumEquiv.symm

end RoundByRound

end Soundness

end Spec

end Whir

end
