/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.Soundness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.ErrorAccounting

/-!
# The Binius64 ordinary soundness error

Every path pays for one ring-switching row draw, `challengeCount` field draws in
the opening, and one draw of the full query tuple. The relation-batching draw
does not contribute error.
-/

@[expose] public section

open scoped ENNReal

namespace Binius.Binius64.Interaction

open Interactive _root_.Interaction PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped Binius.Binius64

private theorem opening_sum (config : Fri.Config) (path : Path (protocol Ghash config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocol Ghash config) path,
        openingRbrError config node =
      config.challengeCount • openingFieldError config + config.queryError := by
  unfold protocol at path ⊢
  unfold openingRbrError
  have hCount : (preQuerySchedule config).countP Move.isFieldChallenge = config.challengeCount := by
    have h := (SuffixPrefix.Reachable.root (F := Ghash) (config := config)).field_count
    simpa [SuffixPrefix.empty] using h
  generalize hMoves : schedule config = moves at path ⊢
  rw [schedule_eq_preQuerySchedule] at hMoves
  subst moves
  rw [sum_suffixErrors config _ _ _ (not_query_in_preQuerySchedule config), hCount]

end Binius.Binius64.Interaction

namespace Binius.Binius64.RingSwitchInteraction

open Interactive _root_.Interaction PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped Binius.Binius64 NNReal

private theorem head_sum (path : Path headProtocol) :
    ∑ node ∈ challengeNodesOn oracleRoles headProtocol path, headError node =
      (7 : ℝ≥0∞) / 2 ^ 128 := by
  obtain ⟨cols, ⟨⟩, ⟨⟩, rest⟩ := path
  erw [sum_challengeNodesOn_sender (roles := oracleRoles)
      (a := .message (RingSwitch.BasisIndex → Ghash)) rfl,
    sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge (Fin 7 → Ghash)) rfl,
    sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
  simp only [headError, OracleProtocolSpec.done, challengeNodesOn_pure, Finset.sum_empty, add_zero]
  rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
  simp

/-- The row, field, and query contributions to ordinary soundness. -/
noncomputable def ordinaryError (config : Fri.Config) : ℝ≥0∞ :=
  7 / 2 ^ 128 + config.challengeCount * Interaction.openingFieldError config + config.queryError

/-- All shape paths have the same sum of challenge errors. -/
theorem sum_rbrError (config : Fri.Config) (path : Path (protocol config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocol config) path,
        rbrError config (Interaction.openingRbrError config) node = ordinaryError config := by
  unfold protocol at path ⊢
  unfold rbrError ordinaryError
  erw [Interactive.sum_challengeNodesOn_combineDraw, head_sum, Interaction.opening_sum,
    nsmul_eq_mul, add_assoc]

/-- The path supremum in the ordinary soundness theorem is the sum for any single path. -/
theorem iSup_sum_rbrError (config : Fri.Config) :
    (⨆ path : Path (protocol config),
      ∑ node ∈ challengeNodesOn oracleRoles (protocol config) path,
        rbrError config (Interaction.openingRbrError config) node) = ordinaryError config := by
  have hNonempty : Nonempty (Path (protocol config)) :=
    ⟨Path.append headProtocol (fun _ => Interaction.protocol Ghash config)
      ⟨fun _ => 0, (), (), ⟨⟩⟩ (Interaction.zeroPath Ghash (Interaction.schedule config))⟩
  simp_rw [sum_rbrError]
  exact ciSup_const

/-- Under fresh challenges, the sum of the row, field, and query contributions bounds
acceptance of inputs outside the proximity language. -/
theorem oracleProof_soundness_concrete (config : Fri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.isValid = true) (hDomain : config.logLength < 128) :
    (oracleProof config s).verifier.nonAdaptiveSoundness (.ofStateless (uniformDraw config))
      {claim | ∃ w, (claim, w) ∈ proximityRelation config s} Set.univ
      (ordinaryError config) := by
  rw [← iSup_sum_rbrError]
  exact oracleProof_soundness config s hValid hDomain

end Binius.Binius64.RingSwitchInteraction
