/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.HonestTranscript
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.Batch.Correctness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.Batch.FirstClaims

/-!
# Folded words of the native batched opening

The honest typed prover sends the same words as the executable batched FRI
prover. An early mask challenge contributes to the first fold, but is not a
coordinate of any subsequent Reed–Solomon fold.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening (RoundWitness)
open Interactive
open Binius.Binius64.Interaction (Move)

private theorem commitDepthsFrom_add (offset start : ℕ) (moves : List Move) :
    Interaction.commitDepthsFrom (offset + start) moves =
      (Interaction.commitDepthsFrom start moves).map (fun (n, depth) => (offset + n, depth)) := by
  induction moves generalizing start with
  | nil => rfl
  | cons move moves ih =>
    cases move <;> simp [Interaction.commitDepthsFrom, Nat.add_assoc, ih]

private theorem scanl_add_from_add (offset start : ℕ) (arities : List ℕ) :
    arities.scanl (· + ·) (offset + start) =
      (arities.scanl (· + ·) start).map (offset + ·) := by
  induction arities generalizing start with
  | nil => simp
  | cons arity arities ih =>
    simp [List.scanl_cons, Nat.add_assoc, ih]

private theorem suffix_commit_depths {F : Type} (config : Config) (γ : Option F)
    (hMask : γ.isSome = isMasked config) (hValid : config.toFri.isValid = true)
    (hOffset : γ.toArray.size ≤ config.firstChallengeCount) :
    Interaction.commitDepthsFrom 0 (suffixSchedule config) =
      (config.foldArities.scanl (· + ·) (config.firstChallengeCount - γ.toArray.size)).map
        (fun n => (n, config.toFri.logInputLength - γ.toArray.size - n)) := by
  let offset := γ.toArray.size
  have hDepth : Interaction.commitDepthsFrom offset (suffixSchedule config) =
      Interaction.commitDepthsFrom 0 (Interaction.schedule config.toFri) := by
    cases hMasked : isMasked config
    · have hZero : offset = 0 := by cases γ <;> simp_all [offset]
      rw [unmasked_suffixSchedule config hMasked, hZero]
    · have hOne : offset = 1 := by cases γ <;> simp_all [offset]
      rw [masked_schedule config hMasked, hOne]
      rfl
  rw [Interaction.schedule_commit_depths config.toFri hValid] at hDepth
  change Interaction.commitDepthsFrom offset (suffixSchedule config) =
    (config.foldArities.scanl (· + ·) config.firstChallengeCount).map
      (fun n => (n, config.toFri.logInputLength - n)) at hDepth
  have hFirst : offset + (config.firstChallengeCount - offset) = config.firstChallengeCount := by
    omega
  have hShift := commitDepthsFrom_add offset 0 (suffixSchedule config)
  rw [Nat.add_zero] at hShift
  rw [hShift, ← hFirst, scanl_add_from_add] at hDepth
  let unshift := fun (p : ℕ × ℕ) => (p.1 - offset, p.2)
  have hId : unshift ∘ (fun p : ℕ × ℕ => (offset + p.1, p.2)) = id := by
    funext p
    simp [unshift]
  have hPair : unshift ∘ (fun n => (n, config.toFri.logInputLength - n)) ∘ (offset + ·) =
      fun n => (n, config.toFri.logInputLength - offset - n) := by
    funext n
    simp [unshift, Nat.sub_sub]
  simpa only [List.map_map, hId, hPair, List.map_id] using congrArg (List.map unshift) hDepth

private theorem foldTrace_append_at {F : Type} [CommRing F] (twiddle : ℕ → ℕ → F)
    (early challenges : Array F) (arities : List ℕ) (start depth : ℕ) (word : Array F) :
    Fri.foldTrace twiddle (early ++ challenges) arities (early.size + start) depth word =
      Fri.foldTrace twiddle challenges arities start depth word := by
  induction arities generalizing start depth word with
  | nil => rfl
  | cons arity arities ih =>
    have hExtract : (early ++ challenges).extract (early.size + start)
        (early.size + (start + arity)) = challenges.extract start (start + arity) := by
      rw [Array.extract_append, Array.extract_empty_of_size_le_start (Nat.le_add_right _ _)]
      simp
    simp only [Fri.foldTrace, hExtract, Nat.add_assoc, ih (start + arity)]

variable {F : Type} [CommRing F]

private theorem committedWords_eq_of_batch_prove_aux (config : Config)
    (twiddle : ℕ → ℕ → F) (inputs : Array (Array F)) (γ : Option F)
    (round : ℕ → Array F → Sumcheck.RoundMessage F)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config)))
    (folded : Array (Array F)) (hMask : γ.isSome = isMasked config)
    (hHonest : Interaction.IsHonestWith round (nextWord config twiddle inputs γ)
      (suffixSchedule config) ⟨#[], none⟩ tr)
    (hProve : Fri.Batch.prove config twiddle inputs
      (γ.toArray ++ (Interaction.viewData (suffixSchedule config) (toView _ tr)).challenges.toArray)
      = some folded) :
    (Interaction.committedWords (suffixSchedule config) tr).toArray = folded := by
  let challenges := (Interaction.viewData (suffixSchedule config) (toView _ tr)).challenges.toArray
  let offset := γ.toArray.size
  let start := config.firstChallengeCount - offset
  let baseLength := config.toFri.logInputLength - offset
  obtain ⟨hCount, first, hFirst, hTrace⟩ :=
    Fri.Batch.first_word_of_prove config twiddle inputs (γ.toArray ++ challenges) folded hProve
  obtain ⟨hInput, hConfig, hPrefixSize⟩ := Fri.Batch.firstWord_conditions config inputs _ first
    hFirst
  have hValid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hConfig).1).2
  have hArity : config.foldArities.sum ≤ config.logDimension :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hValid).2
  have hOffset : offset ≤ config.firstChallengeCount := by
    cases hγ : γ with
    | none => simp [offset, hγ]
    | some value =>
      have hm : isMasked config = true := by simpa [hγ] using hMask.symm
      have hEarly : config.maxEarly = 1 := by simpa [isMasked] using hm
      simp [offset, hγ, Fri.Batch.Config.firstChallengeCount, hEarly]
      omega
  have hFirstCount : offset + start = config.firstChallengeCount := by omega
  have hFullCount : offset + challenges.size = config.firstChallengeCount + config.logDimension :=
    by simpa only [offset, Array.size_append, Fri.Batch.Config.toFri, Fri.Config.challengeCount]
      using hCount
  have hBudget : start + config.foldArities.sum ≤ challenges.size := by omega
  have hDepth : baseLength - start = config.toFri.logLength := by
    have hLength : config.toFri.logInputLength =
        config.toFri.logLength + config.firstChallengeCount := rfl
    omega
  have hSize : first.size = 2 ^ (baseLength - start) := by
    have hw := Fri.Batch.firstWord_eq_map_pointwiseClaim config inputs _ hConfig hInput hPrefixSize
    rw [Option.some.inj (hFirst.symm.trans hw), hDepth]
    simp
  have hPrefix : (γ.toArray ++ challenges.extract 0 start).extract 0 config.firstChallengeCount =
      (γ.toArray ++ challenges).extract 0 config.firstChallengeCount := by
    simp [Array.extract_extract, offset, start]
  have hFirstStep : nextWord config twiddle inputs γ
      ⟨challenges.extract 0 start, none⟩ = first := by
    rw [nextWord, hPrefix, hFirst]
    rfl
  rw [Interaction.honest_wordsFromCommits round (nextWord config twiddle inputs γ) _ _ _ hHonest]
  change (Interaction.wordsFromCommits (nextWord config twiddle inputs γ) (#[] ++ challenges)
    (Interaction.commitDepthsFrom 0 (suffixSchedule config)) none).toArray = _
  rw [Array.empty_append, suffix_commit_depths config γ hMask hValid hOffset]
  rw [Interaction.wordsFromCommits_eq_foldTrace (nextWord config twiddle inputs γ) twiddle
    baseLength challenges (fun _ _ _ _ => rfl) config.foldArities start first
    hFirstStep hSize hBudget, hDepth, hTrace, ← hFirstCount, foldTrace_append_at]

/-- The words sent by the honest suffix exactly match the executable batched FRI
prover's output on the same input words and field challenges. -/
theorem suffix_committedWords_eq_of_batch_prove [BEq F] [LawfulBEq F] (config : Config)
    (twiddle : ℕ → ℕ → F) (stmt : SuffixStatement F config) (input : InputWords F config)
    (witness : RoundWitness F config)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config)))
    (folded : Array (Array F)) (hMask : stmt.mask.isSome = isMasked config)
    (hHonest : SuffixIsHonest config twiddle stmt input witness tr)
    (hProve : Fri.Batch.prove config twiddle (Array.ofFn fun i => Array.ofFn (input i))
      ((stmt.mask.map Prod.snd).toArray ++
        (Interaction.viewData (suffixSchedule config) (toView _ tr)).challenges.toArray) =
      some folded) :
    (Interaction.committedWords (suffixSchedule config) tr).toArray = folded :=
  committedWords_eq_of_batch_prove_aux config twiddle (prepareInputs input) (stmt.mask.map Prod.snd)
    _ tr folded (by simpa using hMask) hHonest hProve

end Binius.Binius64.BatchedInteraction
