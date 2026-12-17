/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at ba319344ff1c1c2ae96aa1387e774d13c216f578.
-/
import ArkLib.Extensions.ProofSystem.Sumcheck.CodecField
import Mathlib.Algebra.Field.ZMod

/-!
# The verifier check at zero coefficient weight

Over the field of two elements the Boolean sum assigns zero weight to the constant
coefficient. The unchecked round turns a false claim into a true one for every challenge.
The checked round rejects this example. Transport across the codec still works with
nontrivial prover state.
-/

namespace Sumcheck.InvariantCodecFieldTest

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
open Sumcheck.Impl.Representation (Message evaluate)

/-! ### A zero weight over `ZMod 2` -/

section ZeroWeight

/-- The round polynomial `X` over `ZMod 2`. -/
def gZ2 : Message (ZMod 2) 1 := Message.ofFn ![0, 1]
/-! #### The checked round and the unchecked round -/

/-- A one-round family over `ZMod 2`: the statement lists the challenges, the claim at one
variable is `1`, the honest polynomial is `X`, and the domain is `{0, 1}`. -/
def Φ₂ : InvariantFamily (ZMod 2) (fun _ => List (ZMod 2)) OracleBundle.empty Unit 1 where
  claim k x _ _ := match k with | 0 => x.headD 0 | _ + 1 => 1
  poly _ _ _ _ := gZ2
  domain _ _ := WeightedDomain.plain
  fix _ r x := r :: x
  inv _ _ _ _ := True

/-- The codec of the zero weight. -/
abbrev C₂ : Codec (ZMod 2) 1 := Codec.divCoeff 0

/-- `Φ₂` is consistent for one round: the honest polynomial `X` sums to `1` over `{0, 1}` and
evaluates to the challenge. -/
theorem Φ₂_consistent : Φ₂.Consistent 1 := by
  constructor
  · intro k hk x o w
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Φ₂, WeightedDomain.sum_plain, gZ2, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]
  · intro k hk x o w r
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    simp [Φ₂, gZ2, Impl.Representation.evaluate_ofFn, Fin.sum_univ_two]

-- The check of the verifier: the honest message `![1]` passes at the true claim `1` and fails at
-- the false claim `0`, since the decoded polynomial `X` sums to `1`.
/-- info: true -/
#guard_msgs in
#eval Φ₂.passes C₂ 0 (((1, []), C₂.encode gZ2)) &&
  !Φ₂.passes C₂ 0 (((0, []), C₂.encode gZ2))

-- The check does not detect every wrong claim. The message `![0]` decodes to `0`, the decoder
-- drops the omitted coefficient at weight `0`, and the decoded polynomial sums to the false
-- claim `0`, while the true claim is `1`. The same message fails at the claim `1`.
/-- info: true -/
#guard_msgs in
#eval Φ₂.passes C₂ 0 (((0, []), ![0])) && !Φ₂.passes C₂ 0 (((1, []), ![0]))

/-- The draw of a round of `Φ₂` with the check removed. -/
def uncheckedDraw :
    Choreo.OracleScript (InvariantFamily.MidStmt (fun _ => List (ZMod 2)) C₂ 0) OracleBundle.empty
      (ZMod 2 × List (ZMod 2)) OracleBundle.empty
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done) Unit Unit :=
  protocol
    input s
    run Choreo.sampleChallenge (ZMod 2) (fun _ => true) (Φ₂.advance C₂ 0)

/-- The round of `Φ₂` with the check removed: the message of `Φ₂.round`, then `uncheckedDraw`. -/
def uncheckedRound :
    Choreo.OracleScript (ZMod 2 × List (ZMod 2)) OracleBundle.empty (ZMod 2 × List (ZMod 2))
      OracleBundle.empty C₂.roundProtocolSpec Unit Unit :=
  protocol
    input s
    run Φ₂.sendMsg C₂ 0
    run uncheckedDraw

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : ZMod 2) (c : ChallengeNode oracleRoles C₂.roundProtocolSpec) :
    Id (challengeSpec oracleRoles C₂.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the checked round of `Φ₂` on the claim `t`, with challenge `r`. -/
def runChecked (t r : ZMod 2) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C₂.roundProtocolSpec) Id))
    ((Choreo.oracleReduction (Φ₂.round C₂ 0)).runOutcome (t, []) () ())

/-- Run the honest prover of the unchecked round on the claim `t`, with challenge `r`. -/
def runUnchecked (t r : ZMod 2) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles C₂.roundProtocolSpec) Id))
    ((Choreo.oracleReduction uncheckedRound).runOutcome (t, []) () ())

-- The checked round accepts the true claim `1` and outputs the claim `r` about `[r]`.
/-- info: true -/
#guard_msgs in
#eval match (runChecked 1 1).2.2 with
  | some ((claim, stmt), _) => claim == 1 && stmt == [1]
  | none => false

-- With the honest message `![1]`, the checked round rejects the false claim `0`.
/-- info: true -/
#guard_msgs in
#eval (runChecked 0 1).2.2.isNone

-- The unchecked round accepts the false claim `0` and outputs the claim `1`, which is the true
-- claim `r = 1` about `[1]`: the false claim has reached the next relation.
/-- info: true -/
#guard_msgs in
#eval match (runUnchecked 0 1).2.2 with
  | some ((claim, stmt), _) => claim == Φ₂.claim 0 stmt () () && stmt == [1]
  | none => false

/-- **The unchecked draw is not knowledge sound below error one.** The false claim `0` has no
witness in the relation of the message, it passes the unchecked draw, and every challenge carries
it into the next relation. -/
theorem uncheckedDraw_not_sound
    {draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done)) ProbComp}
    {ε : ChallengeNode oracleRoles
      (OracleProtocolSpec.challenge (ZMod 2) OracleProtocolSpec.done) → ℝ≥0∞}
    (hsound : (Choreo.oracleVerifier uncheckedDraw).rbrKnowledgeSoundnessUsing
      (fun c (w : Unit) => (c, w) ∈ Φ₂.relMid C₂ 0) (fun _ _ o (w : Unit) => (o, w) ∈ Φ₂.rel 0)
      draw ε) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ := by
  refine Choreo.sampleChallenge_one_le (check := fun _ => true) (f := Φ₂.advance C₂ 0)
    hsound ((0, []), ![1]) () ?_ rfl ?_
  · intro w h
    exact zero_ne_one (α := ZMod 2) h.1.2
  · intro r
    refine ⟨(), trivial, ?_⟩
    change evaluate (ZMod 2) 1 (C₂.decode (Φ₂.domain 0 []).toRule 0 ![1]) r = r
    have hw : (Φ₂.domain 0 []).toRule.coeffWeight (0 : Fin 2) = 0 := by
      rw [WeightedDomain.toRule_coeffWeight]
      change (1 : ZMod 2) * 0 ^ 0 + (1 * 1 ^ 0 + 0) = 0
      decide
    rw [Codec.divCoeff_decode, hw, div_zero, Impl.Representation.evaluate_ofFn,
      Fin.sum_univ_two]
    simp

/-- Even at weight zero, transport preserves zero error for the always-true relations.
The underlying prover state and the witnesses can both have more than one value. -/
example (Φ : InvariantFamily (ZMod 2) (fun _ => List (ZMod 2)) OracleBundle.empty Bool 1) :
    (Choreo.oracleVerifier (Φ.round C₂ 0)).rbrKnowledgeSoundnessUsing
      (fun _ (_ : Bool) => True) (fun _ _ _ (_ : Bool) => True)
      ⟨Choreo.uniformDraw C₂.roundProtocolSpec⟩ (fun _ => 0) := by
  apply Φ.round_divCoeff_rbrKnowledgeSoundness_transport 0 0
  refine RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun _ => ?_
  refine .ofTree <| .messageKeep fun _ => .oracleChallenge (fun _ => Bool)
    (fun _ _ => True) (fun _ => id) ?_ fun _ => .done id fun _ _ => trivial
  exact le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, h, _⟩ => h trivial)

end ZeroWeight

/--
info: 'Sumcheck.InvariantCodecFieldTest.uncheckedDraw_not_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantCodecFieldTest.uncheckedDraw_not_sound

/--
info: 'Sumcheck.WeightedDomain.toRule_coeffWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.WeightedDomain.toRule_coeffWeight

/--
info: 'Sumcheck.Codec.divCoeff_lawful_toRule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.Codec.divCoeff_lawful_toRule_iff

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_perfectlyComplete

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness

/--
info: 'Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sumcheck.InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport

end Sumcheck.InvariantCodecFieldTest
