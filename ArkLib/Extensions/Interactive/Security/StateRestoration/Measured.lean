/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1849 at ddd63ce13b355f7f35d6e14571f5cd21d542cb02
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Measured

/-! # Changing the cost model of a state-restoration extractor -/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out WitOut : StmtIn → Path protocol → Type} {WitIn DecodedWit : Type}

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]

namespace Verifier.srKnowledgeSoundnessWithResources

variable {V world counts} {ω : Type} {inputRelation : Set (StmtIn × WitIn)}
  {outputRelation : Set (StmtOut × DecodedWit)}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
    Out stmt path → Option DecodedWit}
  {readWitness : ∀ stmt path, StmtOut → DecodedWit → WitOut stmt path}
  {E : SRExtractor ambient StmtIn protocol WitIn WitOut} {error error' : ℕ → ℝ≥0∞}
  {program : SRExtractor.Program ambient StmtIn protocol WitIn WitOut ω}
  {budget budget' : ℕ → StmtIn → ω}

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. For
example, the sum over a finite set of kinds of per-kind counts (a function from kinds to `ℕ`) gives
a form at `ℕ`. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.srKnowledgeSoundnessWithResources world counts inputRelation outputRelation statement
      witness readWitness E error (fun stmt path view => (program stmt path view).mapCost φ)
      (fun n stmt => φ (budget n stmt)) :=
  ⟨h.1, h.2.1, fun stmt path view => (h.2.2 stmt path view).mapCost φ hφ⟩

end Verifier.srKnowledgeSoundnessWithResources

end Interactive
