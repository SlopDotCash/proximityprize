/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.ProximityRelation
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.MaskSoundness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.RelationBatchingSoundness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.Encoding

/-!
# Soundness of the Binius64 batching and mask challenges

Each transition uses the same compatible witness determined by the original input oracles.
Relation batching acts on the fixed original claims. The mask check acts on the combined
claim and a mask claim that has already been sent before the mask challenge.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening OracleComp OracleSpec
open scoped BigOperators ENNReal

/-- The combined claim holds for a compatible witness of the original input words. -/
def combinedClaimGood (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (relation : LiteralRelation Ghash config) : Prop :=
  ∃ witness, oracleCompatible config hDomain input witness ∧ relation.holds witness

/-- The effective verifier target is the product sum for the witness after the optional
mask fold, and the multiplier is the one in the actual verifier statement. -/
def suffixClaimHolds {config : Config} (stmt : SuffixStatement Ghash config)
    (witness : RoundWitness Ghash config) : Prop :=
  let prepared := prepareRoundOracles witness stmt.relation
  let gamma := stmt.mask.map Prod.snd
  openingTarget stmt.relation.claim gamma (stmt.mask.map Prod.fst) =
    some (∑ b, witnessTable config prepared gamma b *
      multiplierTable config (combinedTransparents stmt.relation) b)

/-- The public suffix statement has the right initial target for a compatible witness. -/
def suffixClaimGood (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) (stmt : SuffixStatement Ghash config) : Prop :=
  ∃ witness, oracleCompatible config hDomain input witness ∧ suffixClaimHolds stmt witness

/-- With no mask challenge, the suffix starts with the exact combined claim. -/
theorem suffixClaimGood_unmasked_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (input : InputWords Ghash config) (relation : LiteralRelation Ghash config) :
    suffixClaimGood config hDomain input ⟨relation, none⟩ ↔
      combinedClaimGood config hDomain input relation := by
  apply exists_congr
  intro witness
  apply and_congr_right
  intro hCompatible
  obtain ⟨_, hEncode, _⟩ :=
    (oracleCompatible_iff_encode config hDomain input witness relation).mp hCompatible
  let prepared := prepareRoundOracles witness relation
  have hShape : inputsMatch config prepared = true := (encode_conditions config _ hEncode).2
  unfold suffixClaimHolds
  change openingTarget relation.claim none none =
    some (∑ b, witnessTable config prepared none b *
      multiplierTable config (combinedTransparents relation) b) ↔ relation.holds witness
  rw [← prepareRoundOracles_transparents witness relation,
    openingTarget_none_eq_witnessSum_iff config prepared relation.claim hProfile hShape,
    honestClaim_prepareRoundOracles]
  rfl

/-- An invalid input cannot become a true combined claim except at a root of the
batching discrepancy. The witness is selected from the input before the draw. -/
theorem pr_combinedClaimGood_of_invalid (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (claim : Claim config)
    (hInvalid : ¬ ∃ witness, (claim, witness) ∈ proximityRelation config hDomain) :
    Pr{let μ ← @uniformSample Ghash sample}[
      combinedClaimGood config hDomain claim.2 (combineRelations claim.1 μ)] ≤
      ((claim.1.length - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash := by
  let : SampleableType Ghash := sample
  refine pr_relation_batch_exists_collision_le id
    (oracleCompatible config hDomain claim.2) claim.1
    (fun _ _ => oracleCompatible_witness_unique config hDomain) ?_
  intro witness hCompatible
  by_contra hFalse
  push Not at hFalse
  exact hInvalid ⟨witness, hFalse, hCompatible⟩

/-- A false combined claim can give the right suffix target at at most one mask challenge.
The arbitrary mask claim is fixed before that draw. -/
theorem pr_suffixClaimGood_of_invalid (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (input : InputWords Ghash config)
    (relation : LiteralRelation Ghash config) (maskClaim : Ghash)
    (hInvalid : ¬ combinedClaimGood config hDomain input relation) :
    Pr{let gamma ← @uniformSample Ghash sample}[
      suffixClaimGood config hDomain input ⟨relation, some (maskClaim, gamma)⟩] ≤
      1 / (Fintype.card Ghash : ℝ≥0∞) := by
  let : SampleableType Ghash := sample
  cases hSelected : compatibleWitness config hDomain input with
  | none =>
    have hNone := (compatibleWitness_eq_none_iff config hDomain input).mp hSelected
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro gamma ⟨witness, hCompatible, _⟩
      exact hNone ⟨witness, hCompatible⟩
  | some witness =>
    have hCompatible := (compatibleWitness_eq_some_iff config hDomain input witness).mp hSelected
    refine (prEvent_mono _ _
      (fun gamma => suffixClaimHolds ⟨relation, some (maskClaim, gamma)⟩ witness) ?_).trans ?_
    · rintro gamma ⟨other, hOther, hClaim⟩
      simpa only [oracleCompatible_witness_unique config hDomain hOther hCompatible] using hClaim
    · obtain ⟨_, hEncode, _⟩ :=
        (oracleCompatible_iff_encode config hDomain input witness relation).mp hCompatible
      let prepared := prepareRoundOracles witness relation
      have hShape : inputsMatch config prepared = true := (encode_conditions config _ hEncode).2
      have hFalse : relation.claim ≠ honestClaim prepared := by
        intro hClaim
        exact hInvalid ⟨witness, hCompatible,
          hClaim.trans (honestClaim_prepareRoundOracles witness relation)⟩
      simpa only [suffixClaimHolds, Option.map_some, ← prepareRoundOracles_transparents
        witness relation] using
        prob_openingTarget_eq_witnessSum_le config prepared relation.claim maskClaim
          hProfile hShape hFalse

end Binius.Binius64.BatchedInteraction
