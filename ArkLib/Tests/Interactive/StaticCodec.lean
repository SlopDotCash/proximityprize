/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.StaticProtocol
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Nondegeneracy
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.StaticCodec
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Soundness.PositionBias

/-! # Kernel dependencies of StaticCodec -/

namespace Interactive.DuplexSponge.StaticCodecTest

private abbrev Word := Vector UInt8 1

private def schedule : StaticProtocol := .message Word (.challenge Word .done)
private def codec : StaticCodec UInt8 schedule :=
  .message 1 id some (fun _ => rfl) (fun h => (Option.some.inj h).symm)
    (.challenge 1 id Function.surjective_id .done)

example : schedule.challengeCount = 1 := rfl
example : StaticNondegenerateRounds schedule (StaticCodec.toCodec schedule codec) := by
  refine ⟨by trivial, ?_⟩
  rintro ⟨(_ | ⟨_, (_ | ⟨_, n⟩)⟩), h⟩
  · exact Nat.zero_lt_one
  · nomatch h
  · nomatch n

end Interactive.DuplexSponge.StaticCodecTest

run_cmd do
  for decl in [``Interactive.DuplexSponge.StaticCodec.toCodec,
      ``Interactive.DuplexSponge.Codec.PositionBias.withUnitSampler,
      ``Interactive.DuplexSponge.Codec.PositionBias.total_le_count_mul_max] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
