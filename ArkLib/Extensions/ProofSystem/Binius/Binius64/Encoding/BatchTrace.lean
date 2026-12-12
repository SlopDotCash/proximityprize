/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding.Trace
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.Batch.Correctness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.Batch.FirstClaims

/-!
# Evaluation of batched Binius64 FRI traces

If the combined first word matches a lane encoding, the verifier accepts the
honest trace for every in-bounds query tuple and returns the multilinear
evaluation of that lane's coefficients.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open CompPoly Fri

/-- For a combined first word that agrees with a lane encoding, the batch verifier
on the prover's trace returns the evaluation at the Reed–Solomon challenge suffix. -/
theorem verify_batch_eq_evalMle_of_encoded_first_word (config : Fri.Batch.Config)
    (inputs : Array (Array Ghash)) (challenges first : Array Ghash)
    (folded : Array (Array Ghash)) (queries : Array Nat)
    (hDomain : config.toFri.logLength < 128)
    (coefficients : Fin (2 ^ config.logDimension) → Ghash)
    (hFirst : Fri.Batch.firstWord config inputs (challenges.extract 0 config.firstChallengeCount) =
      some first)
    (hEncoded : ∀ i : Fin (2 ^ config.toFri.logLength),
      first.getD i.val 0 = (encodeLane hDomain coefficients).getD i.val 0)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength)
    (hProve : Fri.Batch.prove config gaoMateerTwiddle inputs challenges = some folded) :
    Fri.Batch.verify config gaoMateerTwiddle inputs challenges folded queries =
      some (CMlPolynomialEval.evalMle (Vector.ofFn coefficients)
        (Vector.ofFn fun i : Fin config.logDimension =>
          challenges[config.firstChallengeCount + i.val]?.getD 0)) := by
  obtain ⟨hCount, honestFirst, hHonestFirst, hTrace⟩ :=
    Fri.Batch.first_word_of_prove config gaoMateerTwiddle inputs challenges folded hProve
  have hSame : honestFirst = first := Option.some.inj (hHonestFirst.symm.trans hFirst)
  subst honestFirst
  have hConfig : config.toFri.isValid = true := by
    have h := (Fri.Batch.firstWord_conditions config inputs _ first hFirst).2.1
    simp only [Fri.Batch.Config.isValid, Bool.and_eq_true] at h
    exact h.1.2
  let trace := foldTrace gaoMateerTwiddle challenges config.foldArities config.firstChallengeCount
    config.toFri.logLength first
  have hTraceNonempty : trace ≠ [] := by
    cases hArity : config.foldArities <;> simp [trace, hArity, foldTrace]
  let terminal := trace.getLast hTraceNonempty
  have hLast : trace.getLast? = some terminal := List.getLast?_eq_some_getLast hTraceNonempty
  have hTerminal : folded.back? = some terminal := by
    rw [hTrace]
    simpa [trace] using hLast
  have hEval := terminal_repetition_of_encoded_first_word config.toFri challenges first terminal
    hDomain hConfig hCount coefficients hEncoded hLast
  rw [Fri.Batch.verify_eq_terminal_repetition_of_prove config gaoMateerTwiddle inputs
    challenges queries folded hQueryCount hQueries hProve, hTerminal, Option.bind_some, hEval]
  congr 2
  have hSuffixSize :
      (challenges.extract config.firstChallengeCount challenges.size).size =
        config.logDimension := by
    simp [hCount, Fri.Config.challengeCount, Fri.Batch.Config.toFri]
  change (⟨_, hSuffixSize⟩ : Vector Ghash config.logDimension) = _
  apply Vector.ext
  intro i hi
  have hBound : config.firstChallengeCount + i < challenges.size := by
    rw [hCount]
    exact Nat.add_lt_add_left hi _
  rw [Vector.getElem_ofFn hi, Vector.getElem_mk, Array.getElem_extract]
  change challenges[config.firstChallengeCount + i] =
    (challenges[config.firstChallengeCount + i]?).getD 0
  rw [getElem?_pos challenges (config.firstChallengeCount + i) hBound]
  rfl

end Binius.Binius64.Encoding
