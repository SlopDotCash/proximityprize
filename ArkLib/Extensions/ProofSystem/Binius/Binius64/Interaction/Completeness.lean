/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Relations
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.HonestTranscript
import ArkLib.Extensions.ProofSystem.Binius.Binius64.SingleOracle.Correctness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.VerifierCorrectness

/-!
# Perfect completeness of the native Binius64 opening

An exact encoded witness and true product-sum claim give an accepting outcome
for every field-challenge sequence and query tuple drawn by the native sampler.
-/

@[expose] public section

namespace Binius.Binius64.Interaction

open Interactive _root_.Interaction OracleComp OracleSpec
open _root_.Interaction.TwoParty.Lens
open Encoding (PackedWitness encodeWitness encodeWitness_getD)
open scoped BigOperators

private theorem encode_exact_array (config : Fri.Config)
    (witness : PackedWitness config) (input : Word Ghash config.logInputLength)
    (hEncoding : encodeWitness config witness = some input) :
    Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some (Array.ofFn input) := by
  obtain ⟨word, hWord, hSymbols⟩ := encodeWitness_getD config witness hEncoding
  have hSize : word.size = 2 ^ config.logInputLength := Encoding.size_of_encode_interleaved hWord
  have hArray : word = Array.ofFn input := by
    apply Array.ext
    · simpa using hSize
    · intro i hi hi'
      have h := hSymbols ⟨i, hSize ▸ hi⟩
      simpa [Array.getD_eq_getD_getElem?, getElem?_pos word i hi] using h.symm
  simpa only [hArray] using hWord

/-- The native verifier accepts an exact input when the transcript contains the honest
sumcheck messages and FRI words for its recorded challenges. -/
private theorem verifyWith_honest_words (config : Fri.Config)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    (witness : PackedWitness config)
    (tr : OracleTranscript (protocol Ghash config)) (hConfig : config.isValid = true)
    (hDomain : config.logLength < 128)
    (hEncoding : encodeWitness config witness = some input)
    (hTarget : stmt.target = ∑ y, stmt.multiplier y * witness y)
    (hChallenges : (viewData (schedule config)
      (toView (protocol Ghash config) tr)).challenges.length = config.challengeCount)
    (hQueryCount : (viewData (schedule config) (toView (protocol Ghash config) tr)).queries.length =
      config.queryCount)
    (hQueries : ∀ q ∈ (viewData (schedule config) (toView (protocol Ghash config) tr)).queries,
      q < 2 ^ config.logLength)
    (hWords : committedWords (schedule config) tr = Fri.honestTrace config gaoMateerTwiddle
      (Array.ofFn input)
      (viewData (schedule config) (toView (protocol Ghash config) tr)).challenges.toArray)
    (hRounds :
      let data := viewData (schedule config) (toView (protocol Ghash config) tr)
      data.rounds.toArray = Sumcheck.honestRounds stmt.multiplier witness data.challenges.toArray) :
    (verifier config gaoMateerTwiddle).verifyWith stmt (toView (protocol Ghash config) tr)
      (input, viewMessages (protocol Ghash config) tr) = some () := by
  refine (verifyWith_eq_verify_of_honest_words config gaoMateerTwiddle stmt input tr
    hConfig hChallenges hWords).trans ?_
  let data := viewData (schedule config) (toView (protocol Ghash config) tr)
  let words := committedWords (schedule config) tr
  let evaluate := fun challenges : Array Ghash =>
    stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
  let packed := Array.ofFn (witness ∘ finFunctionFinEquiv.symm)
  let point : Fin config.challengeCount → Ghash := fun i =>
    data.challenges.toArray[i.val]?.getD 0
  have hCount : data.challenges.toArray.size = config.challengeCount := by
    simpa [data] using hChallenges
  have hQueryCount' : data.queries.toArray.size = config.queryCount := by
    simpa [data] using hQueryCount
  have hQueries' : ∀ q ∈ data.queries.toArray, q < 2 ^ config.logLength := by
    simpa [data] using hQueries
  have hInputSize : (Array.ofFn input).size = 2 ^ config.logInputLength := Array.size_ofFn
  have hProve : Fri.prove config gaoMateerTwiddle (Array.ofFn input)
      data.challenges.toArray = some words.toArray := by
    rw [Fri.prove_eq_honest_trace _ _ _ _ hConfig hInputSize hCount]
    exact congrArg (fun x : List (Array Ghash) => some x.toArray) hWords.symm
  obtain ⟨folds, terminal, hFolds, hLast, _⟩ :=
    Fri.verify_queries_eq_check_repetition_word_of_prove config gaoMateerTwiddle (Array.ofFn input)
      data.challenges.toArray data.queries.toArray hConfig hInputSize hCount hQueryCount' hQueries'
  have hFoldsEq : folds = words.toArray := Option.some.inj (hFolds.symm.trans hProve)
  have hTerminal' : words.toArray.back? = some terminal := hFoldsEq ▸ hLast
  have hTerminal : words.getLast? = some terminal := by
    simpa only [List.back?_toArray] using hTerminal'
  have hTraceLast : (Fri.honestTrace config gaoMateerTwiddle (Array.ofFn input)
      data.challenges.toArray).getLast? = some terminal := hWords ▸ hTerminal
  have hEval := Encoding.check_repetition_word_of_encoded_trace config hDomain hConfig hCount
    (encode_exact_array config witness input hEncoding) hTraceLast
  have hPacked : RingSwitch.packedTable (n := config.challengeCount) packed = witness := by
    funext y
    have hIn : (finFunctionFinEquiv y).val < packed.size := by
      rw [Array.size_ofFn]
      exact (finFunctionFinEquiv y).isLt
    change packed[(finFunctionFinEquiv y).val]?.getD 0 = witness y
    rw [getElem?_pos packed _ hIn, Option.getD_some]
    dsimp only [packed]
    rw [Array.getElem_ofFn]
    change (witness ∘ finFunctionFinEquiv.symm) (finFunctionFinEquiv y) = witness y
    exact congrArg witness (Equiv.symm_apply_apply _ y)
  have hEval' :=
    SingleOracle.eval_table_packed_eq_evalMle packed data.challenges.toArray hCount
  rw [hPacked] at hEval'
  rw [← hEval'] at hEval
  have hFri := Fri.verify_eq_check_repetition_word_of_prove config gaoMateerTwiddle
    (Array.ofFn input) data.challenges.toArray data.queries.toArray words.toArray hConfig hInputSize
    hCount hQueryCount' hQueries' hProve
  rw [hTerminal'] at hFri
  have hFriEval : Fri.verify config gaoMateerTwiddle (Array.ofFn input)
    data.challenges.toArray words.toArray data.queries.toArray =
      some (RingSwitching.Packing.ProductSumcheck.Computable.evalTable witness point) :=
    hFri.trans hEval
  have hOpening := Opening.verify_honest_rounds config gaoMateerTwiddle
    stmt.multiplier witness (Array.ofFn input) data.challenges.toArray words.toArray
    data.queries.toArray hCount evaluate (stmt.evaluateMultiplier_eq point) hFriEval
  rw [← hRounds, ← hTarget] at hOpening
  exact congrArg (Option.map (fun _ => ())) hOpening

variable {F : Type} [CommRing F] [BEq F] [LawfulBEq F]

private theorem mem_support_transcript {ι : Type} {spec : OracleSpec ι}
    (config : Fri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :
    ∀ (moves : List Move) (state : ProverState F) (draw : Draw (OracleComp spec) F moves)
      (tr : OracleTranscript (protocolOf F moves)),
      tr ∈ support (transcript config twiddle input multiplier witness moves state draw) →
        IsHonest config twiddle input multiplier witness moves state tr :=
  mem_support_transcriptWith _ _

private def openingDraw (F : Type) (config : Fri.Config) :
    Draw (OracleComp (unifSpec + challengeSpec oracleRoles (protocol F config))) F
      (schedule config) :=
  fun node => (unifSpec + challengeSpec oracleRoles (protocol F config)).query (.inr node)

variable [DecidableEq F]

private theorem opening_runOutcome_eq (config : Fri.Config) (twiddle : ℕ → ℕ → F)
    (stmt : Opening.Statement F config.challengeCount) (input : Word F config.logInputLength)
    (witness : (Fin config.challengeCount → Fin 2) → F) :
    (oracleProof config twiddle).runOutcome stmt input witness = (do
      let tr ← transcript config twiddle (Array.ofFn input) stmt.multiplier witness
        (schedule config) ⟨#[], none⟩ (openingDraw F config)
      let view := toView (protocol F config) tr
      let verdict := (verifier config twiddle).verifyWith stmt view
        (input, viewMessages (protocol F config) tr)
      pure ⟨tr, (((), ()), ()), verdict.map (fun t => (t, ()))⟩) := by
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  change (run (protocolOf F (schedule config))
    ((honestStrategy config twiddle (Array.ofFn input) stmt.multiplier witness (schedule config)
      ⟨#[], none⟩).simulate _) (sampler oracleRoles _ (openingDraw F config)) >>= _) = _
  erw [run_honestStrategy_eq, bind_assoc]
  refine bind_congr fun tr => ?_
  erw [LawfulMonad.pure_bind]
  rfl

private abbrev OpeningOutcome (F : Type) (config : Fri.Config) :=
  Outcome oracleRoles (protocol F config)
    (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
    (OracleVerifier.Output Unit OracleBundle.empty)

private theorem verifyWith_of_isHonest (config : Fri.Config)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength) (witness : PackedWitness config)
    (tr : OracleTranscript (protocol Ghash config))
    (hRel : ((stmt, input), witness) ∈ productClaimRelation config)
    (hHonest : IsHonest config gaoMateerTwiddle (Array.ofFn input) stmt.multiplier witness
      (schedule config) ⟨#[], none⟩ tr) :
    (verifier config gaoMateerTwiddle).verifyWith stmt (toView (protocol Ghash config) tr)
      (input, viewMessages (protocol Ghash config) tr) = some () := by
  obtain ⟨hConfig, _, hDomain, hTarget, hEncoding⟩ := hRel
  have lengths := schedule_view_lengths config (toView (protocol Ghash config) tr)
  have hWords := schedule_honest_words config gaoMateerTwiddle (Array.ofFn input)
    stmt.multiplier witness tr hHonest hConfig
  have hRounds := schedule_honest_rounds config gaoMateerTwiddle (Array.ofFn input)
    stmt.multiplier witness tr hHonest
  exact verifyWith_honest_words config stmt input witness tr hConfig hDomain hEncoding
    (by simpa only [mul_comm] using hTarget) lengths.2.1 lengths.2.2
    (schedule_view_query_bounds config (toView (protocol Ghash config) tr))
    hWords hRounds

/-- The native Binius64 opening has perfect completeness for a true product-sum claim and its exact
encoded witness, for any implementation of the verifier challenges. -/
theorem oracleProof_perfectCompleteness (config : Fri.Config)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (protocol Ghash config))) :
    (oracleProof config gaoMateerTwiddle).completeness oracle (productClaimRelation config)
      Set.univ 0 := by
  let : MeasurableSpace (OpeningOutcome Ghash config) := ⊤
  rintro ⟨stmt, input⟩ witness hRel
  change 1 - 0 ≤ 𝒟[oracle.experiment
    ((oracleProof config gaoMateerTwiddle).runOutcome stmt input witness)] _
  rw [opening_runOutcome_eq, ← prEvent_eq_evalDist_of_discrete,
    prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hObs
    have hSupport := StatefulOracle.support_experiment_subset _ _ hObs
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hSupport
    obtain ⟨tr, hTr, rfl⟩ := hSupport
    have hHonest := mem_support_transcript config gaoMateerTwiddle (Array.ofFn input)
      stmt.multiplier witness (schedule config) ⟨#[], none⟩ (openingDraw Ghash config) tr hTr
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨((), ()), ?_, rfl, Set.mem_univ _⟩
    change ((verifier config gaoMateerTwiddle).verifyWith stmt (toView (protocol Ghash config) tr)
      (input, viewMessages (protocol Ghash config) tr)).map (fun t => (t, ())) = some ((), ())
    rw [verifyWith_of_isHonest config stmt input witness tr hRel hHonest]
    rfl

end Binius.Binius64.Interaction
