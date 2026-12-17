/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.QuerySoundness

/-!
# Query acceptance for the Binius64 opening

Fix the reader and the terminal word before sampling query indices. The opening runs the
FRI query test on those words and checks the returned value against the last sumcheck claim.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open OracleComp OracleSpec Probability
open scoped ENNReal

variable {F : Type} [CommRing F] [DecidableEq F]

private theorem verifyQueries_eq_bind (config : Fri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (Sumcheck.RoundMessage F)) (terminal challenges : Array F)
    (queries : Array ℕ)
    (hReadTerminal : (Fri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      if config.isValid then (roundTarget target rounds challenges).bind fun running =>
        (Fri.verifyQueries config twiddle read terminal challenges queries).bind fun value =>
          checkFinal running (evaluateMultiplier challenges) value
      else none := by
  unfold verifyQueries verifyQueriesM
  by_cases hValid : config.isValid = true
  · simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show Fri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength) = some terminal from hReadTerminal]
    unfold verifyWithFri
    cases roundTarget target rounds challenges
    · rfl
    · unfold Fri.verifyQueries
      cases Fri.verifyQueriesM (m := Id) config twiddle read (some terminal) challenges queries <;>
        rfl
  · have hInvalid : config.isValid = false := Bool.eq_false_of_not_eq_true hValid
    simp only [hInvalid, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Acceptance requires the FRI query test to return the same value, and the product of that
value and the multiplier evaluation to equal the last sumcheck claim. -/
theorem verifyQueries_eq_some_iff (config : Fri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (Sumcheck.RoundMessage F)) (terminal challenges : Array F)
    (queries : Array ℕ) (answer : F)
    (hReadTerminal : (Fri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      some answer ↔ config.isValid = true ∧ ∃ running,
        roundTarget target rounds challenges = some running ∧
        Fri.verifyQueries config twiddle read terminal challenges queries = some answer ∧
        answer * evaluateMultiplier challenges = running := by
  rw [verifyQueries_eq_bind config twiddle target evaluateMultiplier read rounds terminal
    challenges queries hReadTerminal]
  by_cases hValid : config.isValid = true
  · simp only [hValid, ↓reduceIte, true_and, Option.bind_eq_some_iff, check_final_eq_some_iff]
    constructor
    · rintro ⟨running, hRunning, value, hFri, hProduct, rfl⟩
      exact ⟨running, hRunning, hFri, hProduct⟩
    · rintro ⟨running, hRunning, hFri, hProduct⟩
      exact ⟨running, hRunning, answer, hFri, hProduct, rfl⟩
  · simp [hValid]

/-- With the reader and transcript fixed, the opening accepts with probability at most
that of the FRI query test on the same sampled indices. -/
theorem prob_verifyQueries_le_fri (config : Fri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (Sumcheck.RoundMessage F)) (terminal challenges : Array F)
    (hReadTerminal : (Fri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (verifyQueries config twiddle target evaluateMultiplier read rounds challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] ≤
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
      (Fri.verifyQueries config twiddle read terminal challenges
        (Array.ofFn (fun i => (qs i).val))).isSome] := by
  apply prEvent_mono
  intro qs hAccept
  obtain ⟨answer, hAnswer⟩ := Option.isSome_iff_exists.mp hAccept
  obtain ⟨_, _, _, hFri, _⟩ := (verifyQueries_eq_some_iff config twiddle target
    evaluateMultiplier read rounds terminal challenges _ answer hReadTerminal).mp hAnswer
  exact Option.isSome_iff_exists.mpr ⟨answer, hFri⟩

/-- If the fixed terminal decision cannot yield a value satisfying the last sumcheck claim,
the opening rejects every query tuple. -/
theorem verifyQueries_eq_none_of_final_check (config : Fri.Config) (twiddle : ℕ → ℕ → F)
    (target : F) (evaluateMultiplier : Array F → F) (read : ℕ → ℕ → Option F)
    (rounds : Array (Sumcheck.RoundMessage F)) (terminal challenges : Array F) (queries : Array ℕ)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueries : queries.size = config.queryCount)
    (hTerminal : terminal.size = 2 ^ config.logTerminalLength)
    (hReadTerminal : (Fri.readBlockM (m := Id) read (config.foldArities.length + 1) 0
      (2 ^ config.logTerminalLength)).run = some terminal)
    (hReject : ∀ running value, roundTarget target rounds challenges = some running →
      Fri.terminalRepetitionDecision config twiddle terminal challenges = some value →
      value * evaluateMultiplier challenges ≠ running) :
    verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries =
      none := by
  cases h : verifyQueries config twiddle target evaluateMultiplier read rounds challenges queries
  · rfl
  · rename_i answer
    obtain ⟨hConfig, running, hRunning, hFri, hProduct⟩ :=
      (verifyQueries_eq_some_iff config twiddle target evaluateMultiplier read rounds
        terminal challenges queries answer hReadTerminal).mp h
    rw [Fri.verifyQueries_eq_if_checkQueries config twiddle read terminal challenges queries
      hConfig hChallenges hQueries hTerminal] at hFri
    split at hFri
    · exact (hReject running answer hRunning hFri hProduct).elim
    · cases hFri

end Binius.Binius64.Opening
