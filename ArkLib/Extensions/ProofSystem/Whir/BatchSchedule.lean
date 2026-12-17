/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1828 at ae1537945f4ee4241ebb3e64997d8bb634ec07e3
-/
module

public import ArkLib.ProofSystem.Whir.BatchSchedule
public import ArkLib.Extensions.ProofSystem.Whir.Claim
public import ArkLib.Extensions.ProofSystem.Whir.PositionSampler
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # Error bound for one combined claim -/

@[expose] public section

namespace Whir

open Finset

open OracleComp
open scoped ENNReal

variable {F : Type} [Field F] {n : ℕ}

/-- **A message that the combination hides.** The message `m` fails some claim of the list
`pending`, and yet it satisfies the combined claim `cb`. -/
def CombinedFails (pending : List (LinearClaim F n)) (cb : LinearClaim F n)
    (m : Fin (2 ^ n) → F) : Prop :=
  ¬ AllHold pending m ∧ cb.Holds m

/-- **The error of one message.** The zero-evasion error of the schedule `B` as an extended
nonnegative real. Let `B` be zero-evading, and let the message be fixed before the seed is drawn,
with a reachable error vector. Then the probability that the message fails a pending claim and
passes the combination is at most this error (`prob_combinedFails_le`). -/
def evasionError {C : Type} [Fintype C] {t : ℕ} (B : BatchSchedule F C t) : ℝ≥0∞ :=
  ENNReal.ofReal (B.evasionProbBound : ℝ)

variable [DecidableEq F] {C : Type} [Fintype C] [SampleableType C] {t : ℕ}
  {B : BatchSchedule F C t}

/-- **One fixed message fails a claim and passes the combination with probability at most
`evasionError B`.** Let the schedule be zero-evading, let the indexed claims cover the pending
list, and let the error vector of the message `m` be reachable. Then a uniform seed is such that
`m` fails a pending claim and satisfies the combined claim with probability at most
`evasionError B`. -/
theorem prob_combinedFails_le (hB : B.IsZeroEvading) {pending : List (LinearClaim F n)}
    {cls : Fin t → LinearClaim F n} (hcover : ∀ cl ∈ pending, ∃ i, cls i = cl)
    {m : Fin (2 ^ n) → F} (hreach : B.Reachable fun i => (cls i).error m) :
    Pr{let ρ ← $ᵗ C}[CombinedFails pending (LinearClaim.combine (B.coeffs ρ) cls) m] ≤
      evasionError B := by
  by_cases h : AllHold pending m
  · exact (prEvent_mono _ _ (fun _ => False) fun _ hb => hb.1 h).trans
      ((prEvent_false _).le.trans zero_le)
  let v := fun i => (cls i).error m
  have hne : v ≠ 0 := by
    intro hz
    apply h
    intro cl hcl
    obtain ⟨i, rfl⟩ := hcover cl hcl
    exact (LinearClaim.holds_iff_error_eq_zero _ _).mpr (congrFun hz i)
  refine (prEvent_mono _ _ (fun ρ => B.combine ρ v = 0) ?_).trans ?_
  · intro ρ hb
    have he := (LinearClaim.holds_iff_error_eq_zero _ _).mp hb.2
    rw [LinearClaim.error_combine] at he
    exact he
  · rw [SampleableType.prEvent_uniformSample]
    exact nat_div_le_of_rat_div_le (by positivity) (hB.evasion_prob_le v hreach hne)

end Whir
