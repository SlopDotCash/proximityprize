import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.OutOfDomain

/-!
# Out-of-domain challenges for the two WHIR interfaces

The zero-variable test exercises the exact degree term. It must give no
collision even when the list size is large.
-/

namespace Whir.Spec.CollisionTest

open scoped NNReal

variable {F : Type} [Field F] [Fintype F] {n : ℕ}

example [SampleableType F] : OutOfDomainChallengeBound F :=
  outOfDomainChallengeBound

example [SampleableType F] (D : Domain.SmoothCosetFftDomain n F) (m : ℕ) (δ ℓ : ℝ≥0) :
    Soundness.OutOfDomainBound D m δ ℓ :=
  legacy_outOfDomainBound D m δ ℓ

open Classical in
example (D : Domain.SmoothCosetFftDomain n F) (f : Fin (2 ^ n) → F) (δ : ℝ≥0) :
    (Finset.univ.filter (OodCollision D 0 f δ)).card = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [pow_zero, Nat.sub_self, mul_zero] using card_oodCollision_le D 0 f δ

run_cmd do
  for decl in [``eval_codewordMle, ``card_oodCollision_le, ``outOfDomainChallengeBound,
      ``legacy_outOfDomainBound] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.CollisionTest
