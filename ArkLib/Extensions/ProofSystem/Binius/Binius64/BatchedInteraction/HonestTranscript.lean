/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.Schedule
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.HonestTranscript

/-!
# Honest transcripts of the batched Binius64 opening

The mask challenge, if present, is handled before the shared prover schedule. The observed
polynomials are those of the executable opening on the observed sumcheck challenges.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening
open Interactive _root_.Interaction OracleComp OracleSpec
open _root_.Interaction.TwoParty.Lens

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F]

/-- Sumcheck round-message specialization for the batched suffix statement. -/
abbrev suffixRoundStep (config : Config) (stmt : SuffixStatement F config)
    (witness : RoundWitness F config) :=
  Interaction.sumcheckRoundMessage (multiplierTable config (combinedTransparents stmt.relation))
    (witnessTable config (prepareRoundOracles witness stmt.relation) (stmt.mask.map Prod.snd))

/-- Next-word specialization for the batched suffix statement and input oracles. -/
abbrev suffixWordStep (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config) :=
  nextWord config twiddle (prepareInputs input) (stmt.mask.map Prod.snd)

/-- The suffix transcript follows the actual prover's sumcheck and oracle computations. -/
def SuffixIsHonest (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config))) : Prop :=
  Interaction.IsHonestWith (suffixRoundStep config stmt witness)
    (suffixWordStep config twiddle stmt input) (suffixSchedule config) ⟨#[], none⟩ tr

/-- Replay the suffix strategy under arbitrary draws of the scheduled challenges. -/
def replaySuffix {m : Type → Type} [Monad m] (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Interaction.Draw m F (suffixSchedule config)) :
    m (OracleTranscript (Interaction.protocolOf F (suffixSchedule config))) :=
  Interaction.transcriptWith (suffixRoundStep config stmt witness)
    (suffixWordStep config twiddle stmt input) (suffixSchedule config) ⟨#[], none⟩ draw

/-- The library runner for the actual suffix prover agrees with replay under the same draws. -/
theorem run_suffixProver_eq_replaySuffix {m : Type → Type} [Monad m] [LawfulMonad m]
    [DecidableEq F] (impl : QueryImpl unifSpec m) (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Interaction.Draw m F (suffixSchedule config)) :
    run (Interaction.protocolOf F (suffixSchedule config))
        (((suffixProof config twiddle).prover stmt input witness).simulate impl)
        (sampler oracleRoles (Interaction.protocolOf F (suffixSchedule config)) draw) =
      (do
        let tr ← replaySuffix config twiddle stmt input witness draw
        pure ⟨tr, (((), ()), ()), ()⟩) :=
  Interaction.run_honestStrategyWith_eq impl _ _ _ _ _

/-- Every transcript in the support of suffix replay is honest for the supplied witness. -/
theorem replaySuffix_isHonest {ι : Type} {spec : OracleSpec ι}
    (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (draw : Interaction.Draw (OracleComp spec) F (suffixSchedule config))
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config)))
    (h : tr ∈ support (replaySuffix config twiddle stmt input witness draw)) :
    SuffixIsHonest config twiddle stmt input witness tr :=
  Interaction.mem_support_transcriptWith _ _ _ _ _ tr h

/-- The batched suffix schedule has balanced polynomial and challenge counts. -/
theorem suffixSchedule_balanced (config : Config) :
    Interaction.Balanced (suffixSchedule config) 0 0 := by
  have h := Interaction.schedule_balanced config.toFri
  cases hMasked : isMasked config with
  | false => simpa only [unmasked_suffixSchedule config hMasked] using h
  | true =>
    rw [masked_schedule config hMasked] at h
    exact (Interaction.balanced_add_iff (suffixSchedule config) 0 0 1).mp h.2

/-- Both masked and unmasked honest suffixes send the same round array as executable proving,
using the sumcheck challenges observed by the verifier. -/
theorem suffix_honestRounds (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config)))
    (hProfile : hasOpeningProfile config = true)
    (hHonest : SuffixIsHonest config twiddle stmt input witness tr) :
    let data := Interaction.viewData (suffixSchedule config)
      (toView (Interaction.protocolOf F (suffixSchedule config)) tr)
    data.rounds.toArray = Sumcheck.honestRounds
      (multiplierTable config (combinedTransparents stmt.relation))
      (witnessTable config (prepareRoundOracles witness stmt.relation) (stmt.mask.map Prod.snd))
      data.challenges.toArray := by
  let view := toView (Interaction.protocolOf F (suffixSchedule config)) tr
  have hCount := (Interaction.viewData_lengths (suffixSchedule config) view).1
  exact Interaction.honestRounds_of_isHonest (suffixWordStep config twiddle stmt input) _ _
    (suffixSchedule config) tr (suffixSchedule_balanced config)
    (hCount.symm.trans (suffix_view_lengths config hProfile view).1) hHonest

/-- If the array prover succeeds on the same supplied input words and challenges, its proof
contains exactly the honest interactive suffix's sumcheck messages. -/
theorem suffix_rounds_eq_prove_rounds (config : Config) (twiddle : ℕ → ℕ → F)
    (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config)))
    (hProfile : hasOpeningProfile config = true)
    (hHonest : SuffixIsHonest config twiddle stmt input witness tr)
    (proof : BatchedOpening.Proof F) :
    let data := Interaction.viewData (suffixSchedule config)
      (toView (Interaction.protocolOf F (suffixSchedule config)) tr)
    BatchedOpening.prove config twiddle (prepareRoundOracles witness stmt.relation)
        (Array.ofFn fun i => Array.ofFn (input i)) (stmt.mask.map Prod.snd)
        data.challenges.toArray = some proof →
      data.rounds.toArray = proof.messages.rounds := by
  let data := Interaction.viewData (suffixSchedule config)
    (toView (Interaction.protocolOf F (suffixSchedule config)) tr)
  let prepared := prepareRoundOracles witness stmt.relation
  let γ := stmt.mask.map Prod.snd
  change BatchedOpening.prove config twiddle prepared (prepareInputs input) γ
    data.challenges.toArray = some proof → data.rounds.toArray = proof.messages.rounds
  intro hProve
  have hRounds := suffix_honestRounds config twiddle stmt input witness tr hProfile hHonest
  change data.rounds.toArray = Sumcheck.honestRounds
    (multiplierTable config (combinedTransparents stmt.relation))
    (witnessTable config prepared γ) data.challenges.toArray at hRounds
  rw [← prepareRoundOracles_transparents witness stmt.relation] at hRounds
  unfold BatchedOpening.prove at hProve
  split at hProve
  · contradiction
  · cases hFri : Fri.Batch.prove config twiddle (prepareInputs input)
        (γ.toArray ++ data.challenges.toArray) with
    | none => simp [hFri] at hProve
    | some folds =>
      simp only [hFri] at hProve
      rw [← Option.some.inj hProve]
      exact hRounds

end Binius.Binius64.BatchedInteraction
