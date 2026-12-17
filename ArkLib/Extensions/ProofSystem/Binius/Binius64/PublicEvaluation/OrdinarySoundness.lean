/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.PublicEvaluation.Soundness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.SumcheckState

/-!
# Ordinary soundness of Binius64 public evaluation

The prover sends its claim and ring-switching columns before the row challenge,
then sends each compressed sumcheck message before its field challenge. A false
claim can pass the first reduction with probability at most `7 / 2^128`. Each
subsequent challenge can make the running claim correct with probability at most
`2 / 2^128`. The final verifier computes both factors from public data.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open OracleSpec OracleComp MvPolynomial RingSwitching.Packing.ProductSumcheck
open scoped BigOperators ENNReal NNReal

attribute [local instance] sampleableGhash

/-- A randomized prover for public evaluation, with private state between messages.
The public statement may be captured by either program. -/
structure AdaptiveProver (State : Type) where
  /-- Send the claimed local evaluation and its columns, before the row draw. -/
  head : ProbComp (Ghash × (RingSwitch.BasisIndex → Ghash) × State)
  /-- Send the next compressed polynomial, given the row draw and previous challenges. -/
  round : (Fin 7 → Ghash) → Array Ghash → State →
    ProbComp (Sumcheck.RoundMessage Ghash × State)

/-- Collect the prescribed rounds, drawing each challenge after its message. -/
def AdaptiveProver.collectRounds {State : Type} (prover : AdaptiveProver State)
    (row : Fin 7 → Ghash) :
    ℕ → Array (Sumcheck.RoundMessage Ghash) → Array Ghash → State →
      ProbComp (Array (Sumcheck.RoundMessage Ghash) × Array Ghash)
  | 0, rounds, challenges, _ => pure (rounds, challenges)
  | remaining + 1, rounds, challenges, state => do
    let (message, next) ← prover.round row challenges state
    let challenge ← $ᵗ Ghash
    prover.collectRounds row remaining (rounds.push message) (challenges.push challenge) next

/-- Run the public evaluation protocol and apply its executable verifier to the transcript. -/
def AdaptiveProver.run {State : Type} (prover : AdaptiveProver State)
    (words : Array UInt64) (point : Array Ghash) : ProbComp (Option Evaluation) := do
  let (claim, columns, state) ← prover.head
  let row ← $ᵗ (Fin 7 → Ghash)
  (fun (rounds, challenges) => verify words point row challenges ⟨claim, columns, rounds⟩) <$>
    prover.collectRounds row (packedLog words.size) #[] #[] state

/-- Evaluate the public words at the full point, rejecting points shorter than its packed arity
plus the seven packing coordinates. -/
def expectedEvaluation (words : Array UInt64) (point : Array Ghash) : Option Ghash := do
  let n := packedLog words.size
  if point.size < 7 + n then failure
  let packed ← RingSwitch.packWitness n words
  pure (extensionFactor n point *
    RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) (packedPoint n point)
      Fin.elim0 (RingSwitch.packedTable packed))

private def residualMatches {n : ℕ} (a p : (Fin n → Fin 2) → Ghash) (target : Ghash)
    (rounds : Array (Sumcheck.RoundMessage Ghash)) (challenges : Array Ghash) : Prop :=
  Opening.roundTarget target rounds challenges =
    some (hypercubeSum n (MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev)))
      challenges.size (fun j => challenges.getD j.val 0))

private theorem prob_residual_matches_push_le {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (target : Ghash) (rounds : Array (Sumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (message : Sumcheck.RoundMessage Ghash) (hShape : rounds.size = challenges.size)
    (hIndex : challenges.size < n) (hBad : ¬ residualMatches a p target rounds challenges) :
    Pr{let c ← $ᵗ Ghash}[
      residualMatches a p target (rounds.push message) (challenges.push c)] ≤
      (2 : ℝ≥0∞) / 2 ^ 128 := by
  let i : Fin n := ⟨challenges.size, hIndex⟩
  have hBefore : ¬ Sumcheck.beforeChallenge i (fun b => a (b ∘ Fin.rev))
      (fun b => p (b ∘ Fin.rev)) (fun j => challenges.getD j.val 0) message
      (Sumcheck.finalClaim target (rounds.toList.zip challenges.toList)) := by
    intro h
    apply hBad
    simpa [residualMatches, Opening.roundTarget, hShape, i] using congrArg some h.1
  have h := prob_roundTarget_push_eq_residual_le i a p target rounds challenges
    message hShape rfl
  rw [ENNReal.coe_div (show (2 : ℝ≥0) ^ 128 ≠ 0 by positivity),
    ENNReal.coe_pow, ENNReal.coe_ofNat] at h
  refine (prEvent_mono _ _ _ ?_).trans h
  intro c hc
  refine ⟨hBefore, ?_⟩
  let H := MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev))
  refine hc.trans (congrArg some (?_ : hypercubeSum n H (challenges.push c).size _ =
    hypercubeSum n H (i.val + 1) _))
  refine (congrArg (fun k => hypercubeSum n H k (fun j => (challenges.push c).getD j.val 0))
    (Array.size_push c)).trans ?_
  rw [Interaction.challenge_values_push_eq_snoc]

private theorem prob_collect_matches_le {State : Type} (prover : AdaptiveProver State)
    (row : Fin 7 → Ghash) {n : ℕ} (a p : (Fin n → Fin 2) → Ghash) (target : Ghash)
    (remaining : ℕ) (rounds : Array (Sumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (state : State) (hShape : rounds.size = challenges.size)
    (hWidth : challenges.size + remaining = n)
    (hBad : ¬ residualMatches a p target rounds challenges) :
    Pr{let transcript ← prover.collectRounds row remaining rounds challenges state}[
      residualMatches a p target transcript.1 transcript.2] ≤
      (remaining : ℝ≥0∞) * (2 / 2 ^ 128) := by
  induction remaining generalizing rounds challenges state with
  | zero => simp [AdaptiveProver.collectRounds, hBad]
  | succ k ih =>
    rw [AdaptiveProver.collectRounds]
    apply prEvent_bind_le_of_forall_le
    rintro ⟨message, next⟩
    have hIndex : challenges.size < n := by omega
    refine (prEvent_bind_le_prEvent_add _ _
      (fun c => residualMatches a p target (rounds.push message) (challenges.push c))
      _ (ε := (k : ℝ≥0∞) * (2 / 2 ^ 128)) ?_).trans ?_
    · intro c hc
      apply ih _ _ _ (by simpa using hShape) ?_ hc
      simp only [Array.size_push]
      omega
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add_right
        (prob_residual_matches_push_le a p target rounds challenges message hShape hIndex hBad) _

private theorem residual_matches_empty_iff {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (target : Ghash) :
    residualMatches a p target #[] #[] ↔
      target = ∑ b : Fin n → Fin 2, a (b ∘ Fin.rev) * p (b ∘ Fin.rev) := by
  have hEmpty : (fun j : Fin 0 => (#[] : Array Ghash).getD j.val 0) = Fin.elim0 :=
    funext fun j => j.elim0
  change (some target = some (hypercubeSum n
    (MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev))) 0
    (fun j => (#[] : Array Ghash).getD j.val 0))) ↔ _
  rw [hEmpty, hypercubeSum_zero, Option.some.injEq]
  simp only [eval_mul, MLE_eval_zeroOne]

private theorem verify_false_eval_implies_residual (words : Array UInt64) (point : Array Ghash)
    (packed : Array Ghash)
    (hPack : RingSwitch.packWitness (packedLog words.size) words = some packed)
    (hPoint : 7 + packedLog words.size ≤ point.size)
    (row : Fin 7 → Ghash) (challenges : Array Ghash)
    (messages : Messages) (out : Evaluation) :
    let n := packedLog words.size
    let p := RingSwitch.packedTable (n := n) packed
    let z := packedPoint n point
    let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
    let honest := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) z Fin.elim0 p
    verify words point row challenges messages = some out →
      out.extended ≠ extensionFactor n point * honest →
      messages.claim ≠ honest ∧
        ∃ target, RingSwitch.headVerify (packingPoint point) messages.claim messages.columns row =
            some target ∧ residualMatches a p target messages.rounds challenges := by
  intro n p z a honest hAccept hFalse
  have hSize : challenges.size = packedLog words.size := by
    by_contra hSize
    simp [verify, hSize] at hAccept
  obtain ⟨target, hHead, hRunning, hOut⟩ :=
    (verify_eq_some_iff words point row challenges messages out packed hPack hPoint hSize).mp
      hAccept
  have hClaim : messages.claim ≠ honest := by
    intro hClaim
    apply hFalse
    rw [hOut]
    exact congrArg (extensionFactor n point * ·) hClaim
  refine ⟨hClaim, target, hHead, ?_⟩
  have hLength : challenges.size = n := hSize
  unfold residualMatches
  rw [hLength]
  simpa only [Array.getD_eq_getD_getElem?] using hRunning

private theorem prob_false_eval_of_pack_le {State : Type} (prover : AdaptiveProver State)
    (words : Array UInt64) (point : Array Ghash) (packed : Array Ghash)
    (hPack : RingSwitch.packWitness (packedLog words.size) words = some packed)
    (hPoint : 7 + packedLog words.size ≤ point.size) :
    Pr{let result ← prover.run words point}[
      ∃ out, result = some out ∧ expectedEvaluation words point ≠ some out.extended] ≤
      (7 : ℝ≥0∞) / 2 ^ 128 + packedLog words.size * (2 / 2 ^ 128) := by
  let n := packedLog words.size
  let p := RingSwitch.packedTable (n := n) packed
  let z := packedPoint n point
  let honest := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) z Fin.elim0 p
  let wrong : Option Evaluation → Prop := fun result =>
    ∃ out, result = some out ∧ expectedEvaluation words point ≠ some out.extended
  have hExpected : expectedEvaluation words point = some (extensionFactor n point * honest) := by
    simp [expectedEvaluation, n, Nat.not_lt.mpr hPoint, hPack, honest, z, p]
  change Pr{let result ← prover.run words point}[wrong result] ≤ _
  unfold AdaptiveProver.run
  apply prEvent_bind_le_of_forall_le
  rintro ⟨claim, columns, state⟩
  let a (row : Fin 7 → Ghash) := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
  let head (row : Fin 7 → Ghash) := RingSwitch.headVerify (packingPoint point) claim columns row
  let verifyTranscript (row : Fin 7 → Ghash) (tr : Array (Sumcheck.RoundMessage Ghash) ×
      Array Ghash) := verify words point row tr.2 ⟨claim, columns, tr.1⟩
  have hWrong (row : Fin 7 → Ghash)
      (tr : Array (Sumcheck.RoundMessage Ghash) × Array Ghash)
      (h : wrong (verifyTranscript row tr)) :
      claim ≠ honest ∧ ∃ target, head row = some target ∧
        residualMatches (a row) p target tr.1 tr.2 := by
    obtain ⟨out, hOut, hBad⟩ := h
    apply verify_false_eval_implies_residual words point packed hPack hPoint row tr.2
      ⟨claim, columns, tr.1⟩ out hOut
    rw [hExpected] at hBad
    exact fun hEq => hBad (congrArg some hEq.symm)
  change Pr{let result ← ($ᵗ (Fin 7 → Ghash)) >>= fun row =>
      verifyTranscript row <$> prover.collectRounds row n #[] #[] state}[wrong result] ≤ _
  by_cases hFalse : claim ≠ honest
  · let good (row : Fin 7 → Ghash) :=
      head row = some (∑ b : Fin n → Fin 2, a row (b ∘ Fin.rev) * p (b ∘ Fin.rev))
    refine (prEvent_bind_le_prEvent_add _ _ good wrong
      (ε := (n : ℝ≥0∞) * (2 / 2 ^ 128)) ?_).trans (add_le_add_left ?_ _)
    · intro row hNotGood
      rw [prEvent_map]
      cases hHead : head row with
      | none =>
        refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
        intro tr h
        obtain ⟨_, target, hTarget, _⟩ := hWrong row tr h
        simp [hHead] at hTarget
      | some target =>
        have hBad : ¬ residualMatches (a row) p target #[] #[] := by
          intro h
          have hGood := (residual_matches_empty_iff _ _ _).mp h
          exact hNotGood (hHead.trans (congrArg some hGood))
        refine (prEvent_mono _ _ _ ?_).trans
          (prob_collect_matches_le prover row (a row) p target n #[] #[] state rfl
            (by simp) hBad)
        intro tr h
        obtain ⟨_, target', hTarget, hResidual⟩ := hWrong row tr h
        exact (Option.some.inj (hTarget.symm.trans hHead)) ▸ hResidual
    · have h := pr_headVerify_eq_productSum_le (packingPoint point) z p claim columns hFalse
      rw [ENNReal.coe_div (show (2 : ℝ≥0) ^ 128 ≠ 0 by positivity),
        ENNReal.coe_pow, ENNReal.coe_ofNat] at h
      exact h
  · apply prEvent_bind_le_of_forall_le
    intro row
    rw [prEvent_map]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
    exact fun tr h => hFalse (hWrong row tr h).1

/-- An adaptive prover can make the verifier return an incorrect public evaluation
with probability at most the row error plus one degree-two error per sumcheck round. -/
theorem prob_false_eval_le {State : Type} (prover : AdaptiveProver State)
    (words : Array UInt64) (point : Array Ghash)
    (hPoint : 7 + packedLog words.size ≤ point.size) :
    Pr{let result ← prover.run words point}[
      ∃ out, result = some out ∧ expectedEvaluation words point ≠ some out.extended] ≤
      (7 : ℝ≥0∞) / 2 ^ 128 + packedLog words.size * (2 / 2 ^ 128) := by
  cases hPack : RingSwitch.packWitness (packedLog words.size) words with
  | some packed => exact prob_false_eval_of_pack_le prover words point packed hPack hPoint
  | none =>
    unfold AdaptiveProver.run
    apply prEvent_bind_le_of_forall_le
    rintro ⟨claim, columns, state⟩
    apply prEvent_bind_le_of_forall_le
    intro row
    rw [prEvent_map]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
    rintro ⟨rounds, challenges⟩ ⟨out, hOut, _⟩
    by_cases hSize : challenges.size = packedLog words.size
    · simp [verify, hPack, hSize] at hOut
    · simp [verify, hSize] at hOut

end Binius.Binius64.PublicEvaluation
