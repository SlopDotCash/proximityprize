/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù

Additional position-bias lemmas from Verified-zkEVM/ArkLib PRs #1689 and #1692.
Adapted from Verified-zkEVM/ArkLib at e2e5f070c8d1b91d8c2c0521a22b3799dc527228.
-/
module

public import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Codec
public import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.StaticProtocol
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.DiscreteTVDistFintype
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Decoder bias for fixed schedules

`Codec.PositionBias` bounds the total-variation distance between a uniform verifier message
and the decoding of a uniform encoded word. The soundness proof uses a fixed bound per
verifier-message position, uniformly over the nodes at that position.

## Main definitions

* `Codec.PositionBias.total`: the sum of the bounds over the fixed schedule.
* `Codec.PositionBias.max`: the largest bound, used for adaptive oracle queries.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp MeasureTheory ProbabilityTheory Interaction.TwoParty.Lens
open scoped NNReal

namespace Interactive.DuplexSponge.Codec

variable {U : Type}

local instance instPositionBiasMeasurableSpace (α : Type) : MeasurableSpace α := ⊤

/-- A decoder-bias bound indexed by the fixed challenge position, for the uniform samplers
`sampleUnit` on sponge units and `sampleChallenge` on challenges. Indexing by position avoids
requiring a finite type of all message-dependent challenge nodes. -/
structure PositionBias (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) [sampleUnit : SampleableType U]
    [sampleChallenge : ∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    where
  /-- The total-variation allowance at each challenge position. -/
  bound : Fin schedule.challengeCount → ℝ≥0
  /-- Every node at a position obeys that position's bound. -/
  decode_isBiased : ∀ node : ChallengeNode plainRoles schedule.toProtocol,
    discreteTVDist ($ᵗ (challengeSpec plainRoles schedule.toProtocol node))
      (codec.decode node <$> ($ᵗ (Vector U (codec.challengeSize node)))) ≤
        bound (schedule.challengePosition node)

/-- The sum of fixed-position decoder-bias bounds. -/
def PositionBias.total {schedule : StaticProtocol}
    {codec : Codec schedule.toProtocol U} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (bias : PositionBias schedule codec) : ℝ≥0 :=
  ∑ i : Fin schedule.challengeCount, bias.bound i

/-- The largest fixed-position decoder-bias bound. -/
def PositionBias.max {schedule : StaticProtocol}
    {codec : Codec schedule.toProtocol U} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (bias : PositionBias schedule codec) : ℝ≥0 :=
  Finset.univ.sup bias.bound

/-- A decoder-bias bound stated with the uniform sampler `sampleUnit` holds with the same bounds
for any other uniform sampler `sampleUnit'`, since both have the same distribution. -/
def PositionBias.withUnitSampler {schedule : StaticProtocol}
    {codec : Codec schedule.toProtocol U}
    {sampleChallenge : ∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)}
    (sampleUnit sampleUnit' : SampleableType U)
    (bias : @PositionBias U schedule codec sampleUnit sampleChallenge) :
    @PositionBias U schedule codec sampleUnit' sampleChallenge where
  bound := @PositionBias.bound U schedule codec sampleUnit sampleChallenge bias
  decode_isBiased node := by
    refine (le_of_eq ?_).trans
      (@PositionBias.decode_isBiased U schedule codec sampleUnit sampleChallenge bias node)
    refine discreteTVDist.congr_evalDistEq EvalDistEq.rfl (EvalDistEq.map_congr _ ?_)
    exact EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)

/-- A uniform cap on the position biases controls their total, including empty schedules. -/
theorem PositionBias.total_le_count_mul_max {schedule : StaticProtocol}
    {codec : Codec schedule.toProtocol U} [SampleableType U]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (bias : PositionBias schedule codec) :
    bias.total ≤ schedule.challengeCount * bias.max := by
  calc
    bias.total ≤ ∑ _ : Fin schedule.challengeCount, bias.max :=
      Finset.sum_le_sum fun i _ => Finset.le_sup (f := bias.bound) (Finset.mem_univ i)
    _ = _ := by simp

end Interactive.DuplexSponge.Codec
