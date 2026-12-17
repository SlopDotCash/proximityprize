/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Collision
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Soundness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.RoundSoundness

/-! # The out-of-domain challenge bound in the interaction and legacy models -/

@[expose] public section

namespace Whir.Spec

open scoped NNReal

variable {F : Type} [Field F] [Fintype F] [SampleableType F] {n : ℕ}

/-- The interaction model satisfies the out-of-domain challenge bound. -/
theorem outOfDomainChallengeBound : OutOfDomainChallengeBound F :=
  fun D m δ ℓ _ hlist f ↦ oodCollision_probability D m δ ℓ hlist f

/-- The same bound for the legacy reduction. -/
theorem legacy_outOfDomainBound (D : Domain.SmoothCosetFftDomain n F)
    (m : ℕ) (δ ℓ : ℝ≥0) : Soundness.OutOfDomainBound D m δ ℓ :=
  outOfDomainChallengeBound D m δ ℓ

end Whir.Spec
