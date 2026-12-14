/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction
import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.Encoding

/-!
# Exact input relation for the Binius64 batched opening

The input words encode the message and mask tables, independently of the public multipliers.
Reweighting the multipliers at the batching challenge therefore leaves the input encoding
unchanged.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening

/-- Encoding `prepareRoundOracles` is independent of the public multiplier relation. -/
theorem encode_prepareRoundOracles_eq {config : Config}
    (witness : RoundWitness Ghash config)
    (left right : LiteralRelation Ghash config)
    (hMask : ∀ i : Fin config.oracles.size, config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0) :
    encode config (prepareRoundOracles witness left) =
      encode config (prepareRoundOracles witness right) := by
  by_cases hProfile : hasOpeningProfile config = true
  · rw [encode_eq_mapM _ _ hProfile (prepareRoundOracles_inputsMatch witness left hMask),
      encode_eq_mapM _ _ hProfile (prepareRoundOracles_inputsMatch witness right hMask)]
    let buffers := fun (r : LiteralRelation Ghash config) =>
      (config.oracles.zip (prepareRoundOracles witness r)).map fun slot =>
        (slot.1, slot.2.encodeBuffer)
    let encodeBuffer := fun (slot : Fri.Batch.OracleLayout × Array Ghash) =>
      Encoding.encodeInterleaved (config.logDimension - slot.1.logLift)
        config.logInvRate slot.1.logBatchSize slot.2
    have congrBuffers (r : LiteralRelation Ghash config) :
        (config.oracles.zip (prepareRoundOracles witness r)).mapM (encodeSlot config) =
        (buffers r).mapM encodeBuffer := by
      simp only [buffers, Array.mapM_map]
      rfl
    rw [congrBuffers left, congrBuffers right]
    congr 1
    apply Array.ext
    · simp only [buffers, Array.size_map, Array.size_zip, prepareRoundOracles, Array.size_ofFn]
    · intro i hiLeft hiRight
      simp only [buffers, Array.getElem_map, Array.getElem_zip, prepareRoundOracles,
        Array.getElem_ofFn, RoundOracle.encodeBuffer]
  · have hFalse : hasOpeningProfile config = false := Bool.eq_false_iff.mpr hProfile
    simp only [encode, hFalse, Bool.not_false, Bool.true_or, ite_true]
    rfl

/-- Changing the public multiplier relation preserves a successful batched encoding. -/
theorem encode_prepareRoundOracles_of_eq {config : Config}
    (witness : RoundWitness Ghash config)
    (left right : LiteralRelation Ghash config) {words : Array (Array Ghash)}
    (hEncode : encode config (prepareRoundOracles witness left) = some words) :
    encode config (prepareRoundOracles witness right) = some words := by
  have hInputs := (encode_conditions config _ hEncode).2
  have hMask (i : Fin config.oracles.size) : config.oracles[i].logEarlyBatchSize =
      if (witness.mask i).isSome then 1 else 0 := by
    have hi : i.val < (prepareRoundOracles witness left).size := by
      simpa only [prepareRoundOracles, Array.size_ofFn] using i.isLt
    let oracle := (prepareRoundOracles witness left)[i.val]
    have h := inputsMatch_mask_arity config (prepareRoundOracles witness left) hInputs i
      oracle (getElem?_pos (prepareRoundOracles witness left) i.val hi)
    simpa [oracle, prepareRoundOracles] using h
  rw [← encode_prepareRoundOracles_eq witness left right hMask]
  exact hEncode

/-- The public relations and the original heterogeneous input words. -/
abbrev Claim (config : Config) :=
  List (LiteralRelation Ghash config) × InputWords Ghash config

/-- Every public claim holds on the witness's message tables, and the input words are the
exact encodings of the witness's message and mask tables. -/
def exactEncodingRelation (config : Config) : Set (Claim config × RoundWitness Ghash config) :=
  {p | let ⟨⟨relations, input⟩, witness⟩ := p
       (∀ relation ∈ relations, relation.holds witness) ∧
         encode config (prepareRoundOracles witness ⟨0, fun _ _ => 0⟩) =
           some (Array.ofFn fun i => Array.ofFn (input i))}

/-- A successful encoding in the exact input relation also succeeds with the multiplier
of any public relation, in particular the relation chosen by the batching challenge. -/
theorem encode_of_exactEncodingRelation {config : Config} {claim : Claim config}
    {witness : RoundWitness Ghash config} (h : (claim, witness) ∈ exactEncodingRelation config)
    (relation : LiteralRelation Ghash config) :
    encode config (prepareRoundOracles witness relation) =
      some (Array.ofFn fun i => Array.ofFn (claim.2 i)) :=
  encode_prepareRoundOracles_of_eq witness _ relation h.2

end Binius.Binius64.BatchedInteraction
