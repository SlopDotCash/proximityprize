/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: the omitted coefficient is a `Codec` over a field, decoded by division by the
weight of any `Rule`, with the round trip, the zero-weight case and the rounds stated for it
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Sumcheck.lean

Adapted from Verified-zkEVM/ArkLib at ba319344ff1c1c2ae96aa1387e774d13c216f578.
-/
module

public import ArkLib.Extensions.ProofSystem.Sumcheck.InvariantRound
public import ArkLib.ProofSystem.Sumcheck.CodecField

/-!
# Division by a coefficient weight in an invariant Sum-check round

The canonical codec recovers one coefficient by division. In a weighted domain, the
denominator is the weighted sum of the corresponding monomial. Perfect completeness
needs this weight to be nonzero. The checked round retains the knowledge bound at
zero weight, and the transport theorem allows arbitrary prover state.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp
open Sumcheck.Impl.Representation (Message evaluate)

namespace WeightedDomain

variable {F : Type} [CommSemiring F]

/-- **The weight of the coefficient of `X ^ i` in the sum over a domain**:
`∑ (x, w) ∈ dom, w * x ^ i`. -/
def coeffWeight (dom : WeightedDomain F) (i : ℕ) : F :=
  (dom.map fun p => p.2 * p.1 ^ i).sum

/-- The weight of `X ^ j` in the rule of a domain is its weight in the sum over the domain. -/
theorem toRule_coeffWeight [DecidableEq F] {deg : ℕ} (dom : WeightedDomain F)
    (j : Fin (deg + 1)) : dom.toRule.coeffWeight j = dom.coeffWeight j := by
  rw [Rule.coeffWeight, apply_toRule]
  simp only [sum, Impl.Representation.evaluate_monomial, coeffWeight]

end WeightedDomain

namespace Codec

section DivCoeff

variable {F : Type} [Field F] [DecidableEq F] {deg : ℕ}

/-- **A weighted domain**: `divCoeff j` is lawful for the rule of the domain exactly when the
weight `∑ (x, w) ∈ dom, w * x ^ j` of `X ^ j` is nonzero. -/
theorem divCoeff_lawful_toRule_iff (dom : WeightedDomain F) (j : Fin (deg + 1)) :
    (divCoeff j : Codec F deg).Lawful dom.toRule ↔ dom.coeffWeight j ≠ 0 := by
  rw [divCoeff_lawful_iff, WeightedDomain.toRule_coeffWeight]

end DivCoeff

end Codec

section Rounds

variable {F : Type} [Field F] [DecidableEq F] {deg : ℕ}

/-- **Perfect completeness of a round with an invariant and `divCoeff j`**, when the family is
honest and every domain puts a nonzero weight on the coefficient of `X ^ j`. -/
theorem InvariantFamily.round_divCoeff_perfectlyComplete {Stmt : ℕ → Type} {In : OracleBundle}
    {W : Type} (Φ : InvariantFamily F Stmt In W deg) (j : Fin (deg + 1)) {n k : ℕ} (hk : k < n)
    (H : Φ.Honest n) (hw : ∀ x, (Φ.domain k x).coeffWeight j ≠ 0) :
    Choreo.PerfectlyComplete (Φ.round (Codec.divCoeff j) k) (Φ.rel (k + 1)) (Φ.rel k) := by
  exact Φ.round_perfectlyComplete (Codec.divCoeff j) k hk H
    (fun x => (Codec.divCoeff_lawful_toRule_iff _ j).mpr (hw x))

/-- **Round-by-round knowledge soundness of a round with an invariant and `divCoeff j`**, at error
`deg / |F|`, at every weight of the domains on `X ^ j`, zero included: the check stays in the round
(`InvariantFamily.round_rbrKnowledgeSoundness`). -/
theorem InvariantFamily.round_divCoeff_rbrKnowledgeSoundness [Fintype F] [SampleableType F]
    {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} [Subsingleton W]
    (Φ : InvariantFamily F Stmt In W deg) (j : Fin (deg + 1)) {n k : ℕ} (hk : k < n)
    (H : Φ.Consistent n) (S : Φ.Sound n) :
    (Choreo.oracleVerifier (Φ.round (Codec.divCoeff j) k)).rbrKnowledgeSoundnessUsing
      (fun c (w : W) => (c, w) ∈ Φ.rel (k + 1)) (fun _ _ o (w : W) => (o, w) ∈ Φ.rel k)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩
      (fun _ => (((deg : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact Φ.round_rbrKnowledgeSoundness (Codec.divCoeff j) k hk H S

/-- **Transport of knowledge soundness from the literal wire to `divCoeff j`.** If the round with
`Codec.coeffs` is round-by-round knowledge sound between any relations at the error `e` for its
challenge, then so is the round with `divCoeff j`, at the same error and between the same
relations. It needs no hypothesis on the weight of `X ^ j`, on the family or on the prover state,
and its extractor reads the original one on the decoded message
(`InvariantFamily.roundTransportKnowledgeStateFunction_extractAlong`). -/
theorem InvariantFamily.round_divCoeff_rbrKnowledgeSoundness_transport [SampleableType F]
    {Stmt : ℕ → Type} {In : OracleBundle} {W : Type} (Φ : InvariantFamily F Stmt In W deg)
    (j : Fin (deg + 1)) (k : ℕ) {Wit WitOut : Type}
    {relIn : (F × Stmt (k + 1)) × In.Data → Wit → Prop}
    {relOut : OracleVerifier.Output (F × Stmt k) In → WitOut → Prop} {e : ℝ≥0∞}
    (h : (Choreo.oracleVerifier (Φ.round Codec.coeffs k)).rbrKnowledgeSoundnessUsing
      relIn (fun _ _ => relOut)
      ⟨Choreo.uniformDraw (Codec.coeffs : Codec F deg).roundProtocolSpec⟩ (fun _ => e)) :
    (Choreo.oracleVerifier (Φ.round (Codec.divCoeff j) k)).rbrKnowledgeSoundnessUsing
      relIn (fun _ _ => relOut)
      ⟨Choreo.uniformDraw (Codec.divCoeff j : Codec F deg).roundProtocolSpec⟩ (fun _ => e) := by
  exact Φ.round_rbrKnowledgeSoundness_transport (Codec.divCoeff j) k h

end Rounds

end Sumcheck
