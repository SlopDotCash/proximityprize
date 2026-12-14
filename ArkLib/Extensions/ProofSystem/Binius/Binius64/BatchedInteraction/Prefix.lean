/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.Schedule
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.KnowledgeTree

/-!
# Batched prefix in the shared folding schedule

The batched suffix starts after the optional mask challenge. For FRI, prepend that challenge
to its observed field challenges. A dummy round message tracks the shared schedule only; it
is not part of the batched transcript and does not enter the sumcheck state.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Binius.Binius64.Interaction (Move Payload SuffixPrefix)
open Fri.Batch (Config)

/-- The shared schedule's first two moves are absent from the masked suffix. -/
theorem preQuerySchedule_masked (config : Config) (hm : isMasked config = true) :
    Interaction.preQuerySchedule config.toFri =
      .polynomial :: .fieldChallenge :: preQuerySuffixSchedule config := by
  have h := masked_schedule config hm
  rw [Interaction.schedule_eq_preQuerySchedule, suffixSchedule_eq_preQuerySuffixSchedule] at h
  exact List.append_cancel_right h

/-- Restore the mask challenge for FRI's schedule, without changing the committed words. -/
def foldingPrefix {F : Type} [Zero F] (gamma : Option F) (p : SuffixPrefix F) : SuffixPrefix F :=
  ⟨gamma.toArray.map (fun _ => ⟨0, 0⟩) ++ p.rounds, gamma.toArray ++ p.challenges, p.words⟩

/-- The FRI schedule embedding commutes with every actual suffix move. -/
theorem foldingPrefix_push {F : Type} [Zero F] (gamma : Option F) (p : SuffixPrefix F)
    (move : Move) (x : Payload F move) :
    foldingPrefix gamma (p.push move x) = (foldingPrefix gamma p).push move x := by
  cases move <;> simp only [foldingPrefix, SuffixPrefix.push] <;> congr 1 <;>
    apply Array.append_push

/-- A reachable batched prefix gives a reachable shared FRI prefix. -/
theorem reachable_foldingPrefix {F : Type} [Zero F] (config : Config) (gamma : Option F)
    (hMask : gamma.isSome = isMasked config) {rest : List Move} {p : SuffixPrefix F}
    (h : SuffixPrefix.ReachableFrom F (preQuerySuffixSchedule config) rest p) :
    SuffixPrefix.Reachable F config.toFri rest (foldingPrefix gamma p) := by
  induction h with
  | root =>
    cases gamma with
    | none =>
      have hm : isMasked config = false := hMask.symm
      simpa [foldingPrefix, preQuerySuffixSchedule, hm] using
        (SuffixPrefix.Reachable.root (F := F) (config := config.toFri))
    | some gamma =>
      have hm : isMasked config = true := hMask.symm
      have hroot : SuffixPrefix.Reachable F config.toFri
          (.polynomial :: .fieldChallenge :: preQuerySuffixSchedule config) (.empty F) := by
        rw [← preQuerySchedule_masked config hm]
        exact .root
      have h1 := SuffixPrefix.ReachableFrom.step hroot (show Payload F .polynomial from ⟨0, 0⟩)
      have h2 := SuffixPrefix.ReachableFrom.step h1 (show Payload F .fieldChallenge from gamma)
      simpa [foldingPrefix, SuffixPrefix.empty, SuffixPrefix.push] using h2
  | @step p move rest hp value ih =>
    rw [foldingPrefix_push]
    exact .step ih value

end Binius.Binius64.BatchedInteraction
