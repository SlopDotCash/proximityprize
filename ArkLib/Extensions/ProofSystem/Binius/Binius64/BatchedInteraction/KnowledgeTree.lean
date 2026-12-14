/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.HeadCertificate
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.QueryReachability
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Sampling

/-!
# Knowledge tree for the native batched suffix

The shared certificate uses the actual schedule and carries the original round witness,
including the mask tables. Its last challenge samples the query tuple on the shared
Reed–Solomon domain. The terminal implication uses the original input-oracle readers.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening Interactive _root_.Interaction
open OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] sampleableGhash

/-- The claim handed to the suffix consists of the batched statement and the unchanged input
oracles. -/
abbrev SuffixClaim (config : Config) :=
  OracleVerifier.Output (SuffixStatement Ghash config) (inputOracle Ghash config)

/-- Local rules on the native suffix, with the original round witness as the state witness. -/
abbrev SuffixRules (config : Config) (fieldError : ℕ → ℝ≥0∞) (queryError : ℝ≥0∞) :=
  Interaction.ScheduledSuffixRules Ghash config.toFri (preQuerySuffixSchedule config)
    (RoundWitness Ghash config) fieldError queryError

/-- Compile local rules into knowledge soundness of the actual batched suffix verifier. The
caller proves the root relation and that the local query predicate includes actual acceptance. -/
theorem suffix_rbrKnowledgeSoundness_of_executableRules (config : Config)
    [NeZero config.toFri.logInvRate] (hValid : config.toFri.isValid = true)
    (hDomain : config.toFri.logLength < 128)
    {fieldError : ℕ → ℝ≥0∞} {queryError : ℝ≥0∞}
    (rules : SuffixClaim config → SuffixRules config fieldError queryError)
    (hRoot : ∀ claim w,
      (rules claim).good (preQuerySuffixSchedule config) (.empty Ghash) w →
        suffixClaimProximity config hDomain claim w)
    (hAccept : ∀ claim p qs,
      (verifyPrefix config gaoMateerTwiddle claim.1 claim.2 p qs).isSome →
      (rules claim).accepts p qs) :
    (suffixVerifier config gaoMateerTwiddle).rbrKnowledgeSoundnessOfNodes
      (suffixClaimProximity config hDomain) (W := fun _ _ => Unit) (fun _ _ _ _ => True)
      (Interaction.suffixDraw Ghash (suffixSchedule config))
      (Interaction.suffixErrors Ghash fieldError queryError (suffixSchedule config)) := by
  apply Interaction.rbrKnowledgeSoundness_of_equalSchedule
    (suffixSchedule_eq_preQuerySuffixSchedule config) (suffixVerifier config gaoMateerTwiddle)
    (not_query_in_preQuerySuffixSchedule config) (suffixClaimProximity config hDomain)
    rules hRoot
  intro claim tr hAccepts
  obtain ⟨_, hVerify, _⟩ := (OracleVerifier.validAcceptance_iff_verifyWith ..).mp hAccepts
  rw [suffix_verifyWith_eq_collected_queries config gaoMateerTwiddle claim.1 claim.2 tr hValid]
    at hVerify
  have hSuccess := congrArg Option.isSome hVerify
  rw [Option.isSome_map] at hSuccess
  exact hAccept claim _ _ hSuccess

end Binius.Binius64.BatchedInteraction
