/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Sampling
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.SingleOracle

/-!
# Binius64 single-oracle ring-switching proof

The prover sends the tensor columns, then the verifier samples the seven row challenges and
the relation-batching challenge. Batching the sole relation with coefficient one leaves it
unchanged. The product-sumcheck opening uses the same input oracle as the ring-switching
reduction; the reduction does not query or replace it.

## References

* [Binius64 ring-switching verifier][binius64-ring-switch]
* [Binius64 relation batching][binius64-relation-batching]

[binius64-ring-switch]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs
[binius64-relation-batching]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/channel.rs
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Interactive _root_.Interaction OracleComp OracleSpec
open scoped BigOperators

/-- Send the columns, sample the row tuple, and sample the relation-batching challenge. -/
def headProtocol : OracleProtocolSpec :=
  .message (RingSwitch.BasisIndex → Ghash) fun _ =>
    .challenge (Fin 7 → Ghash) (.challenge Ghash .done)

/-- Compose the ring-switching head with the interactive product-sumcheck opening. -/
def protocol (config : Fri.Config) : OracleProtocolSpec :=
  headProtocol.append fun _ => Interaction.protocol Ghash config

/-- Check the columns against the source claim and forward the identical input oracle. -/
def headVerifier (config : Fri.Config) (s : ℕ) :
    OracleVerifier headProtocol (SingleOracle.Statement config.challengeCount s)
      (Opening.Statement Ghash config.challengeCount)
      (Interaction.inputOracle Ghash config) (Interaction.inputOracle Ghash config) where
  verify stmt view := do
    let ⟨columns, row, _, _⟩ := view
    if !(SingleOracle.compatible stmt config) then failure
    let target ← OptionT.mk (pure (RingSwitch.headVerify stmt.packingPoint stmt.value columns row))
    return stmt.productClaim target row
  outputMap _ _ := OracleMap.fst _ _

/-- The head outputs the product-sum claim selected by the column check. The decision does not
depend on the input oracle or on the later relation-batching challenge. -/
theorem headVerifier_verifyWith (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s)
    (input : (Interaction.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash) :
    (headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()) =
      if SingleOracle.compatible stmt config then
        (RingSwitch.headVerify stmt.packingPoint stmt.value columns row).map
          (fun target => stmt.productClaim target row)
      else none := by
  by_cases hCompat : SingleOracle.compatible stmt config = true
  · simp [OracleVerifier.verifyWith, headVerifier, hCompat]
    cases RingSwitch.headVerify stmt.packingPoint stmt.value columns row <;> rfl
  · simp [OracleVerifier.verifyWith, headVerifier, hCompat]
    rfl

/-- For the correct evaluation and honest columns, the decision accepts for every row tuple
and relation-batching challenge. The accepted target is the packed table's product sum. -/
theorem headVerifier_verify_honest (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s)
    (witness : (Fin config.challengeCount → Fin 2) → Ghash)
    (input : (Interaction.inputOracle Ghash config).Data) (row : Fin 7 → Ghash) (μ : Ghash)
    (hCompat : SingleOracle.compatible stmt config = true)
    (hValue : stmt.value = RingSwitch.sourceEvaluation stmt.packedLength stmt.packingPoint
      stmt.packedPoint stmt.surplusPoint witness) :
    let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
      stmt.surplusPoint witness
    (headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()) =
      some (stmt.productClaim (∑ y, witness y * RingSwitch.multiplierTable
        stmt.packedLength stmt.packedPoint stmt.surplusPoint row y) row) := by
  have hAccepted := RingSwitch.headVerify_honestColumns stmt.packedLength stmt.packingPoint
    stmt.packedPoint stmt.surplusPoint row witness
  rw [← hValue] at hAccepted
  dsimp only
  rw [headVerifier_verifyWith]
  simp [hCompat, hAccepted]

/-- The head's output oracle is the original interleaved input oracle on every view. -/
theorem headVerifier_output_input (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash)
    (input : (Interaction.inputOracle Ghash config).Data) :
    ((headVerifier config s).outputMap stmt ⟨columns, row, μ, ⟨⟩⟩).f (input, ()) = input := rfl

/-- Send the honest columns and pass the packed witness and input oracle to the opening. -/
def head (config : Fri.Config) (s : ℕ) :
    OracleReduction headProtocol (SingleOracle.Statement config.challengeCount s)
      (Interaction.inputOracle Ghash config) ((Fin config.challengeCount → Fin 2) → Ghash)
      (Opening.Statement Ghash config.challengeCount) (Interaction.inputOracle Ghash config)
      ((Fin config.challengeCount → Fin 2) → Ghash) where
  prover stmt data witness :=
    let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
      stmt.surplusPoint witness
    pure ⟨columns, pure fun row => pure fun _ =>
      pure ((stmt.productClaim (RingSwitch.batchColumns columns row) row, data), witness)⟩
  verifier := headVerifier config s

/-- The single-oracle proof of a source evaluation claim. The witness is the packed Boolean
table, and the input oracle is its interleaved encoding. -/
def oracleProof (config : Fri.Config) (s : ℕ) :
    OracleProof (protocol config) (SingleOracle.Statement config.challengeCount s)
      (Interaction.inputOracle Ghash config) ((Fin config.challengeCount → Fin 2) → Ghash) :=
  OracleProof.append (head config s) (fun _ => Interaction.oracleProof config gaoMateerTwiddle)
    { outputMap := fun _ _ => OracleMap.toEmpty _
      agrees := fun _ _ _ _ _ => rfl }

/-- The proof verifier appends the product-sumcheck opening to the ring-switching head. -/
theorem oracleProof_verifier_eq_append (config : Fri.Config) (s : ℕ) :
    ∃ compatible, (oracleProof config s).verifier =
      (headVerifier config s).append
        (fun _ => (Interaction.oracleProof config gaoMateerTwiddle).verifier) compatible := by
  unfold oracleProof
  exact ⟨_, rfl⟩

attribute [local instance] sampleableGhash

/-- Draw the head's row tuple and relation-batching challenge uniformly. -/
def headUniformDraw : QueryImpl (challengeSpec oracleRoles headProtocol) ProbComp :=
  ⟨fun node => match node with
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => $ᵗ (Fin 7 → Ghash)
    | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => $ᵗ Ghash
    | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, impossible⟩⟩⟩, _⟩ => impossible.elim⟩

/-- Draw the ring-switching challenges followed by the independent opening challenges. -/
@[no_expose]
def uniformDraw (config : Fri.Config) :
    QueryImpl (challengeSpec oracleRoles (protocol config)) ProbComp :=
  ⟨combineDraw oracleRoles headProtocol (fun _ => Interaction.protocol Ghash config)
    headUniformDraw (fun _ => Interaction.uniformDraw Ghash config)⟩

/-- The composed sampler uses the head sampler on the prefix and the opening sampler afterward. -/
theorem uniformDraw_eq (config : Fri.Config) :
    uniformDraw config =
      ⟨combineDraw oracleRoles headProtocol (fun _ => Interaction.protocol Ghash config)
        headUniformDraw (fun _ => Interaction.uniformDraw Ghash config)⟩ := by
  unfold uniformDraw
  rfl

end Binius.Binius64.RingSwitchInteraction
