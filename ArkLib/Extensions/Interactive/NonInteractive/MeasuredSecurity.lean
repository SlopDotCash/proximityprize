/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1848 at d952e186d7335eec105c8e614a580ea930bf656f
  #1849 at ddd63ce13b355f7f35d6e14571f5cd21d542cb02
-/
module

public import ArkLib.Interactive.NonInteractive.MeasuredSecurity
public import ArkLib.Interactive.Security.StateRestoration.Measured

/-! # Query and cost bounds for measured NARG extractors -/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn ProofType : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

namespace NARG

/-- Let a prover make at most `Q` counted queries on every path. Then the public part of the log
of every outcome of its program has at most `Q` counted entries. `NARG.extractionProgram`
passes this public log to the extractor, and `NARG.adaptiveExtractionGame_eq` identifies the game
of `NARG.Verifier.knowledgeSoundnessWith` with that program, its queries routed through
`QueryImpl.proverWithCoins`. -/
theorem nargProgram_countedQueries_le {counts : ℕ ⊕ ι → Prop} [DecidablePred counts] {Q : ℕ}
    {adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut}
    (hadv : IsQueryBoundP adv.nargProgram counts Q)
    {z : (StmtIn × (proof : ProofType) × ProverOut ⟨proof, ()⟩) × QueryLog (unifSpec + ambient)}
    (hz : z ∈ support adv.nargProgram.withQueryLog) :
    countedQueries counts z.2.publicQueries ≤ Q :=
  (QueryLog.countQ_snd_le z.2 counts).trans (countQ_le_of_mem_support_withQueryLog hadv hz)

namespace Verifier

variable {StmtOut : Type}
  (V : NARG.Verifier ambient StmtIn ProofType StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
  {WitIn DecodedWit : Type} (inputRelation : Set (StmtIn × WitIn))
  (outputRelation : Set (StmtOut × DecodedWit))
  {WitOut : Transcript (ProtocolSpec.narg ProofType) → Type}

namespace knowledgeSoundnessWithResources

variable {V world counts inputRelation outputRelation} {ω : Type}
  {decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
    (WitOut := WitOut) StmtOut DecodedWit}
  {E : Extractor.StraightLine ambient (ProtocolSpec.narg ProofType) StmtIn WitIn WitOut}
  {error error' : ℕ → ℝ≥0∞}
  {program : Extractor.StraightLine.LogProgram ambient (ProtocolSpec.narg ProofType) StmtIn
    WitIn WitOut ω}
  {budget budget' : ℕ → StmtIn → ω}

/-- **Change of cost model.** Map every price of the program and the budget by a monotone additive
map `φ`. The same extractor, with the same error, then meets the measured form at `ω'`. For
example, the sum over a finite set of kinds of per-kind counts (a function from kinds to `ℕ`) gives
a form at `ℕ`. -/
theorem mapCost [AddMonoid ω] [Preorder ω] {ω' : Type} [AddMonoid ω'] [Preorder ω']
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget)
    (φ : ω →+ ω') (hφ : Monotone φ) :
    V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error (fun stmt tr => (program stmt tr).mapCost φ) (fun n stmt => φ (budget n stmt)) :=
  ⟨h.1, h.2.1, fun stmt tr => (h.2.2 stmt tr).mapCost φ hφ⟩

/-- **The cost at a query budget.** Let the budget be monotone in the number of counted queries.
Take a prover within query budget `Q` and an outcome of its logged program with statement `stmt`,
proof `proof` and log `log`. Run the program at that statement and transcript on the public part
of the log, with any output witness and any verifier log. Every completed path then costs at most
`budget Q stmt`. -/
theorem charge_le [Add ω] [Zero ω] [Preorder ω]
    (h : V.knowledgeSoundnessWithResources world counts inputRelation outputRelation decoder E
      error program budget)
    (hmono : ∀ stmt, Monotone fun n => budget n stmt) {Q : ℕ}
    {adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut}
    (hadv : IsQueryBoundP adv.nargProgram counts Q) {stmt : StmtIn} {proof : ProofType}
    {proverOut : ProverOut ⟨proof, ()⟩} {log : QueryLog (unifSpec + ambient)}
    (hz : ((stmt, ⟨proof, proverOut⟩), log) ∈ support adv.nargProgram.withQueryLog)
    (out : WitOut ⟨proof, ()⟩) (verifyLog : QueryLog ambient) :
    let M := program stmt ⟨proof, ()⟩
    ∀ p : Path (M.program (M.view (out, log.publicQueries, verifyLog))),
      Path.charge M.cost _ p ≤ budget Q stmt := fun p =>
  (h.2.2 stmt ⟨proof, ()⟩ _ p).trans (hmono stmt (nargProgram_countedQueries_le hadv hz))

end knowledgeSoundnessWithResources

end Verifier

end NARG

end Interactive
