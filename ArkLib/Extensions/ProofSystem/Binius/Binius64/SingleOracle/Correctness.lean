/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding.Trace
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.Correctness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening.Correctness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.SingleOracle

/-!
# Completeness of the executable single-oracle opening

The ring-switching head reduces the source evaluation to a product sum. On an exact
encoding, the generated FRI words pass the query checks and yield the packed witness's
evaluation. The opening verifier then accepts the honest sumcheck messages.
-/

@[expose] public section

namespace Binius.Binius64.SingleOracle

open CompPoly
open RingSwitch (packedTable)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq_evalMle)
open RingSwitching.Packing.TensorPrefix.Computable (materialize_eq)

/-- Evaluating a packed table on a padded challenge array agrees with CompPoly's `evalMle`. -/
theorem eval_table_packed_eq_evalMle {n : ℕ} (packed challenges : Array Ghash)
    (hCount : challenges.size = n) :
    evalTable (packedTable packed) (fun (i : Fin n) => challenges[i.val]?.getD 0) =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => packed.getD i.val 0)
        (⟨challenges, hCount⟩ : Vector Ghash n) := by
  let point := fun (i : Fin n) => challenges[i.val]?.getD 0
  have hPoint : Vector.ofFn point = (⟨challenges, hCount⟩ : Vector Ghash n) := by
    apply Vector.ext
    intro i hi
    simp [point, getElem?_pos challenges i (hCount.symm ▸ hi)]
  rw [← hPoint, evalTable_eq_evalMle]
  congr 1
  apply Vector.ext
  intro i hi
  simp [packedTable, Array.getD_eq_getD_getElem?]

/-- The truthful input, honest ring-switching and sumcheck messages, and successful FRI
evaluation produce an accepted opening returning the packed witness's evaluation. -/
theorem prove_verify_of_fri_evaluation (config : Fri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed input : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash)
    (folds : Array (Array Ghash)) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hEncode : encode config packed = some input)
    (hChallenges : challenges.size = config.challengeCount)
    (hFolds : Fri.prove config gaoMateerTwiddle input challenges = some folds)
    (hFri : Fri.verify config gaoMateerTwiddle input challenges folds queries =
      some (evalTable (packedTable packed)
        (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0))) :
    ∃ messages, prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  let witness := packedTable (n := config.challengeCount) packed
  let columns := RingSwitch.honestColumns statement.packedLength statement.packedPoint
    statement.surplusPoint witness
  let multiplier := RingSwitch.multiplierTable statement.packedLength statement.packedPoint
    statement.surplusPoint rowChallenge
  let rounds := Sumcheck.honestRounds multiplier witness challenges
  let messages : Messages := ⟨columns, ⟨rounds, folds⟩⟩
  have hPaddingCheck :
      (packed.extract statement.packedLength packed.size).all (· == 0) = true := by
    exact Array.all_eq_true_iff_forall_mem.mpr (by simpa using hPadding)
  have hProve : prove statement config packed rowChallenge challenges = some (input, messages) := by
    unfold prove
    rw [hCompatible, hPaddingCheck]
    simp [hEncode, Opening.prove, hFolds, materialize_eq,
      messages, columns, rounds, multiplier, witness]
  have hHead : RingSwitch.headVerify statement.packingPoint statement.value columns rowChallenge =
      some (∑ y, multiplier y * witness y) := by
    rw [hValue]
    simpa only [columns, multiplier, witness, mul_comm] using
      RingSwitch.headVerify_honestColumns statement.packedLength statement.packingPoint
        statement.packedPoint statement.surplusPoint rowChallenge witness
  let target := ∑ y, multiplier y * witness y
  let claim := statement.productClaim target rowChallenge
  let evaluate (point : Array Ghash) := claim.evaluateMultiplier fun i => point[i.val]?.getD 0
  have hEvaluate : evaluate challenges =
      evalTable multiplier (fun i => challenges[i.val]?.getD 0) :=
    claim.evaluateMultiplier_eq _
  refine ⟨messages, hProve, ?_⟩
  simp only [verify, hCompatible, Bool.not_true, Bool.false_eq_true, ite_false]
  change (RingSwitch.headVerify statement.packingPoint statement.value columns rowChallenge >>= _) =
    _
  rw [hHead]
  exact Opening.verify_honest_rounds config gaoMateerTwiddle multiplier witness input challenges
    folds queries hChallenges evaluate hEvaluate hFri

private theorem compatible_domain {n s : ℕ} (statement : Statement n s) (config : Fri.Config)
    (h : compatible statement config = true) :
    config.isValid = true ∧ 0 < config.logLength ∧ config.logLength < 128 := by
  simp [compatible] at h
  tauto

private theorem verify_prove_eq_evalTable_of_encode (config : Fri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed input : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hEncode : encode config packed = some input)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength) :
    ∃ messages, prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  have hParams := compatible_domain statement config hCompatible
  have hSize : input.size = 2 ^ config.logInputLength :=
    Encoding.size_of_encode_interleaved hEncode
  obtain ⟨folds, terminal, hFolds, hLast, _⟩ :=
    Fri.verify_queries_eq_check_repetition_word_of_prove config gaoMateerTwiddle input
      challenges queries hParams.1 hSize hChallenges hQueryCount hQueries
  have hTerminal : (Fri.honestTrace config gaoMateerTwiddle input challenges).getLast? =
      some terminal := by
    have hTrace := Fri.prove_eq_honest_trace config gaoMateerTwiddle input challenges
      hParams.1 hSize hChallenges
    have hWords := Option.some.inj (hFolds.symm.trans hTrace)
    simpa [hWords] using hLast
  have hEval := Encoding.check_repetition_word_of_encoded_trace config hParams.2.2 hParams.1
    hChallenges hEncode hTerminal
  have hFri := Fri.verify_eq_check_repetition_word_of_prove config gaoMateerTwiddle input
    challenges queries folds hParams.1 hSize hChallenges hQueryCount hQueries hFolds
  rw [hLast] at hFri
  have hFriEval : Fri.verify config gaoMateerTwiddle input challenges folds queries =
      some (evalTable (packedTable packed)
        (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
    rw [eval_table_packed_eq_evalMle packed challenges hChallenges]
    exact hFri.trans hEval
  exact prove_verify_of_fri_evaluation config statement packed input rowChallenge challenges
    folds queries hCompatible hPadding hValue hEncode hChallenges hFolds hFriEval

/-- For any valid fold schedule, the prover encodes a correctly sized and zero-padded
witness and opens its true source claim. Every in-bounds query tuple accepts and returns
the packed witness's evaluation at the supplied field challenges. -/
theorem verify_prove_eq_evalTable (config : Fri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPacked : packed.size = 2 ^ config.challengeCount)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength) :
    ∃ input messages, encode config packed = some input ∧
      prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  have hParams := compatible_domain statement config hCompatible
  obtain ⟨input, hEncode⟩ := Encoding.exists_encode_interleaved packed hParams.2.1 hParams.2.2
    (logBatchSize := config.logBatchSize) (by simpa only [Fri.Config.challengeCount, Nat.add_comm]
      using hPacked)
  obtain ⟨messages, hProve, hVerify⟩ := verify_prove_eq_evalTable_of_encode config statement
    packed input rowChallenge challenges queries hCompatible hPadding hValue hEncode hChallenges
    hQueryCount hQueries
  exact ⟨input, messages, hEncode, hProve, hVerify⟩

end Binius.Binius64.SingleOracle
