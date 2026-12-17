/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors

Legacy soundness statements adapted from NethermindEth/ArkLibFri, Ferinko/newWhir,
revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.SumcheckSoundness

/-! # Legacy WHIR soundness across the folding schedule -/

@[expose]
public section

namespace Whir.Spec.Soundness

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Each WHIR iteration checks the sumcheck transcript and computes a fresh
statement using the supplied messages and input word. -/
noncomputable def roundGuarded (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (hd : num_vars ≤ log_order) :
    (oracleReduction (degZ := degZ) (degX := degX) oSpec domain num_vars k t).verifier
      |>.toVerifier.GuardedForm :=
  OracleVerifier.appendGuardedForm
    (V₁ := (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).verifier)
    (V₂ := (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier)
    (sumcheckGuarded oSpec domain k) (foldGuarded oSpec domain k t hd)

/-- One complete iteration, including the sumcheck and the fold. -/
theorem oracleReduction_rbrSoundness
    [Fintype F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j < k.val, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F)
        (2 ^ (num_vars - j)) : Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j < k.val, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j < k.val, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (h_list' : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ') :
    (oracleReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationPre domain num_vars δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (Sum.elim
        (fun _ ↦ sumcheckError F degZ degX ℓ err)
        (fun i ↦
          if i = foldPSpec.outOfDomainSample
          then outOfDomainError F (num_vars - k) ℓ'
          else shiftError F t δ ℓ') ∘
        ChallengeIdx.sumEquiv.symm) := by
  simp only [oracleReduction, OracleReduction.append, OracleVerifier.rbrSoundness]
  erw [OracleVerifier.append_toVerifier]
  exact append_guarded (sumcheckGuarded oSpec domain k)
    (sumcheckReduction_rbrSoundness init impl domain k δ ℓ err h_domain h_list h_mca h_rate)
    (foldReduction_rbrSoundness init impl domain k t δ δ' ℓ' h_domain h_list')

/-- The full WHIR oracle reduction is round-by-round sound at the scheduled
challenge errors under list decoding, correlated agreement and rate hypotheses. -/
theorem reductionFinalFull_rbrSoundness
    [Fintype F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ ℓ err : ℕ → ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j ≤ params.num_sumcheck_rounds i,
      Code.IsListDecodable
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain j :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - j)) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - j)) :
          Set (Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - j)) → F))
        (δ i) (ℓ i))
    (h_mca : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain (j + 1) :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1))))
        (δ i) ≤ err i)
    (h_rate : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      δ i < 1 - (LinearCode.rate
        (ReedSolomon.code
          ((subdomainRec domain params.num_sumcheck_rounds i).subdomain (j + 1) :
            Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0)) :
    (reductionFinalFull (degZ := degZ) (degX := degX) oSpec domain params).verifier.rbrSoundness
      init impl
      (relationRound domain params δ 0).language
      (relationFinal domain params).language
      (fullError domain degZ degX params δ ℓ err) := by
  let r := params.num_whir_rounds
  let step := params.num_sumcheck_rounds
  have hd (i : ℕ) : numVarsRec num_vars step i ≤ subdomainRec_aux log_order step i := by
    rw [numVarsRec_eq, subdomainRec_aux_eq]
    exact Nat.sub_le_sub_right h_domain _
  let G (i : Fin r) :=
    roundGuarded (degZ := degZ) (degX := degX) oSpec (subdomainRec domain step i)
      ⟨step i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
      (params.num_queries i) (hd i)
  let K : Fin (numVarsRec num_vars step r + 1) :=
    ⟨step r, params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
  let H := sumcheckGuarded (degZ := degZ) (degX := degX) oSpec (subdomainRec domain step r) K
  let V := (reduction (degZ := degZ) (degX := degX) oSpec domain params).verifier
  let A : V.toVerifier.GuardedForm := by
    simp only [V, reduction, OracleReduction.seqCompose]
    erw [OracleVerifier.seqCompose_toVerifier]
    apply Verifier.GuardedForm.seqCompose
    exact G
  have hround (i : Fin r) :
      (reductionRound (degZ := degZ) (degX := degX) oSpec domain params i).verifier.rbrSoundness
        init impl (relationRound domain params δ i.castSucc).language
        (relationRound domain params δ i.succ).language
        (roundError domain degZ degX params δ ℓ err i) := by
    have hl := h_list (i.val + 1) i.isLt 0 (Nat.zero_le _)
    rw [Domain.CosetFftDomain.subdomain_zero_eq_self] at hl
    exact oracleReduction_rbrSoundness (degZ := degZ) (degX := degX) init impl
      (subdomainRec domain step i)
      ⟨step i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
      (params.num_queries i) (δ i) (δ (i.val + 1)) (ℓ i) (ℓ (i.val + 1)) (err i)
      (hd i) (fun j hj => h_list i i.isLt.le j hj.le) (h_mca i i.isLt.le)
      (h_rate i i.isLt.le) hl
  have hchain : V.toVerifier.rbrSoundness init impl
      (relationRound (degZ := degZ) (degX := degX) domain params δ 0).language
      (relationRound domain params δ (Fin.last r)).language
      (fun c => let ij := seqComposeChallengeIdxToSigma c
                roundError domain degZ degX params δ ℓ err ij.1 ij.2) := by
    simp only [V, reduction, OracleReduction.seqCompose]
    erw [OracleVerifier.seqCompose_toVerifier]
    exact chain_guarded _ (fun i => (relationRound domain params δ i).language)
      (fun i => (reductionRound (degZ := degZ) (degX := degX) oSpec domain params i).verifier
        |>.toVerifier)
      G (roundError domain degZ degX params δ ℓ err) hround
  have hlast := sumcheckReduction_rbrSoundness (degZ := degZ) (degX := degX) init impl
    (subdomainRec domain step r) K (δ r) (ℓ r) (err r) (hd r)
    (fun j hj => h_list r le_rfl j hj.le) (h_mca r le_rfl) (h_rate r le_rfl)
  simp only [reductionFinalFull, reductionWithLastRound, OracleReduction.append,
    OracleVerifier.rbrSoundness]
  erw [OracleVerifier.append_toVerifier, OracleVerifier.append_toVerifier]
  exact append_guarded (A.append H) (append_guarded A hchain hlast)
    (reductionFinal_rbrSoundness init impl domain params δ h_domain)

end Whir.Spec.Soundness

end
