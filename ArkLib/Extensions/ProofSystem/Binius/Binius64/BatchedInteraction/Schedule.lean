/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.CommitDepths

/-!
# Binius64 batched opening schedule

Each suffix view has the configured number of sumcheck rounds and ends with the joint query
challenge. Its oracle messages have the lengths required by the shared FRI verifier.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening
open Interactive
open Binius.Binius64.Interaction (Move)
open Binius.Binius64.Interaction.Move

/-- The prefix supplies the entire early challenge window: none or the mask challenge. -/
theorem maxEarly_eq_maskBit (config : Config) (hProfile : hasOpeningProfile config = true) :
    config.maxEarly = (if isMasked config then 1 else 0) := by
  cases hMasked : isMasked config
  · have hMax := BatchedOpening.opening_profile_maxEarly_le config hProfile
    have hNot : config.maxEarly ≠ 1 := by simpa [isMasked] using hMasked
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have hOne : config.maxEarly = 1 := by simpa [isMasked] using hMasked
    simpa using hOne

private theorem suffix_counts (config : Config) (hProfile : hasOpeningProfile config = true) :
    (suffixSchedule config).countP Move.isPolynomial = sumcheckChallengeCount config ∧
    (suffixSchedule config).countP Move.isFieldChallenge = sumcheckChallengeCount config ∧
    ((suffixSchedule config).map Move.queryCount).sum = config.queryCount := by
  have hFull := Interaction.schedule_counts config.toFri
  cases hMasked : isMasked config
  · have hEarly : config.maxEarly = 0 := by
      simpa only [hMasked, Bool.false_eq_true, ite_false] using maxEarly_eq_maskBit config hProfile
    rw [← unmasked_suffixSchedule config hMasked, fri_challenge_count, hEarly,
      Nat.zero_add] at hFull
    exact hFull
  · have hEarly : config.maxEarly = 1 := by
      simpa only [hMasked, ite_true] using maxEarly_eq_maskBit config hProfile
    rw [masked_schedule config hMasked, fri_challenge_count, hEarly] at hFull
    simp only [List.countP_cons, Move.isPolynomial, Move.isFieldChallenge,
      Move.queryCount, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false,
      ite_true, Nat.add_zero, Nat.zero_add] at hFull
    change _ ∧ _ ∧ _ = config.queryCount at hFull
    omega

/-- The batched suffix has one polynomial per non-mask challenge and the configured query count. -/
theorem suffix_view_lengths {F : Type} (config : Config)
    (hProfile : hasOpeningProfile config = true)
    (view : ViewTranscript (Interaction.protocolOf F (suffixSchedule config))) :
    (Interaction.viewData (suffixSchedule config) view).rounds.length =
      sumcheckChallengeCount config ∧
    (Interaction.viewData (suffixSchedule config) view).challenges.length =
      sumcheckChallengeCount config ∧
    (Interaction.viewData (suffixSchedule config) view).queries.length = config.queryCount := by
  obtain ⟨hRound, hChallenge, hQuery⟩ :=
    Interaction.viewData_lengths (suffixSchedule config) view
  obtain ⟨hR, hC, hQ⟩ := suffix_counts config hProfile
  exact ⟨hRound.trans hR, hChallenge.trans hC, hQuery.trans hQ⟩

/-- The batched suffix before its independent query tuple. -/
def preQuerySuffixSchedule (config : Config) : List Move :=
  if isMasked config then (Interaction.preQuerySchedule config.toFri).drop 2
  else Interaction.preQuerySchedule config.toFri

/-- Both batched profiles end in the same query tuple as the shared FRI schedule. -/
theorem suffixSchedule_eq_preQuerySuffixSchedule (config : Config) :
    suffixSchedule config =
      preQuerySuffixSchedule config ++ [Interaction.queryMove config.toFri] := by
  cases hMasked : isMasked config
  · simp [preQuerySuffixSchedule, unmasked_suffixSchedule config hMasked, hMasked,
      Interaction.schedule_eq_preQuerySchedule]
  · have hLen : 2 ≤ (Interaction.preQuerySchedule config.toFri).length := by
      have h := masked_schedule config hMasked
      rw [Interaction.schedule_eq_preQuerySchedule] at h
      cases he : Interaction.preQuerySchedule config.toFri with
      | nil => simp [he, Interaction.queryMove] at h
      | cons first tail =>
        cases tail with
        | nil => simp [he, Interaction.queryMove] at h
        | cons second rest => simp
    simp only [suffixSchedule, preQuerySuffixSchedule, hMasked, ite_true]
    rw [Interaction.schedule_eq_preQuerySchedule, List.drop_append_of_le_length hLen]

/-- The suffix draws one field challenge for each sumcheck variable. -/
theorem preQuerySuffix_fieldCount (config : Config) (hProfile : hasOpeningProfile config = true) :
    (preQuerySuffixSchedule config).countP Interaction.Move.isFieldChallenge =
      sumcheckChallengeCount config := by
  have hCount := (suffix_counts config hProfile).2.1
  rw [suffixSchedule_eq_preQuerySuffixSchedule, List.countP_append] at hCount
  simpa [Interaction.queryMove, Interaction.Move.isFieldChallenge] using hCount

/-- No query draw precedes the batched suffix's final query tuple. -/
theorem not_query_in_preQuerySuffixSchedule (config : Config) (n c : ℕ) :
    Move.queryChallenge n c ∉ preQuerySuffixSchedule config := by
  intro h
  apply Interaction.not_query_in_preQuerySchedule config.toFri n c
  cases hMasked : isMasked config
  · simpa [preQuerySuffixSchedule, hMasked] using h
  · exact (List.drop_sublist 2 _).subset (by simpa [preQuerySuffixSchedule, hMasked] using h)

/-- Every query received by the verifier belongs to the shared Reed–Solomon domain. -/
theorem suffix_view_query_bounds {F : Type} (config : Config)
    (view : ViewTranscript (Interaction.protocolOf F (suffixSchedule config))) :
    ∀ q ∈ (Interaction.viewData (suffixSchedule config) view).queries,
      q < 2 ^ config.toFri.logLength := by
  apply Interaction.viewData_query_bounds
  intro n c h
  rw [suffixSchedule_eq_preQuerySuffixSchedule, List.mem_append, List.mem_singleton] at h
  rcases h with hPre | hFinal
  · exact (not_query_in_preQuerySuffixSchedule config n c hPre).elim
  · cases hFinal
    exact le_rfl

/-- Removing the initial mask slot does not change the scheduled FRI word lengths. -/
theorem suffix_wordLengths (config : Config) (hValid : config.toFri.isValid = true) :
    (suffixSchedule config).filterMap (fun move => match move with
      | .word n => some n
      | _ => none) = config.toFri.foldedLogLengths := by
  change (suffixSchedule config).filterMap Move.wordLength = _
  have hFull : (Interaction.schedule config.toFri).filterMap Move.wordLength =
      config.toFri.foldedLogLengths := by
    rw [Interaction.schedule_eq_preQuerySchedule]
    have h := Interaction.preQuerySchedule_wordLengths config.toFri hValid
    simpa only [List.filterMap_append, List.filterMap_cons, Interaction.queryMove, Move.wordLength,
      List.filterMap_nil, List.append_nil] using h
  cases hMasked : isMasked config
  · rwa [unmasked_suffixSchedule config hMasked]
  · rw [masked_schedule config hMasked] at hFull
    exact hFull

/-- Every sent array has exactly the number of symbols required by its shared FRI level. -/
theorem suffix_foldedWordsMatch {F : Type} (config : Config) (hValid : config.toFri.isValid = true)
    (tr : OracleTranscript (Interaction.protocolOf F (suffixSchedule config))) :
    config.toFri.foldedWordsMatch (Interaction.committedWords (suffixSchedule config) tr).toArray =
      true := by
  have h := (Interaction.committedWords_sizes (suffixSchedule config) tr).trans
    (congrArg (List.map (2 ^ ·)) (suffix_wordLengths config hValid))
  unfold Fri.Config.foldedWordsMatch
  apply beq_iff_eq.mpr
  simpa using congrArg List.toArray h

end Binius.Binius64.BatchedInteraction
