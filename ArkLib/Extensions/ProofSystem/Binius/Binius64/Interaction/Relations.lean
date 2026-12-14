/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding.InterleavedWitness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction

/-!
# Input relations for the Binius64 product-sum opening

Both relations pair the public product-sum claim with a packed witness.
Completeness uses the exact witness encoding. Knowledge soundness allows an
input within the unique-decoding radius of that encoding.
-/

@[expose] public section

namespace Binius.Binius64.Interaction

open Encoding Interactive
open scoped BigOperators

/-- A true product-sum claim paired with the exact encoding of its witness, under the
supported fold schedule and GHASH domain size. -/
def productClaimRelation (config : Fri.Config) : Set
    (OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
      (inputOracle Ghash config) × PackedWitness config) :=
  { (claim, witness) | config.isValid = true ∧
      0 < config.logLength ∧ config.logLength < 128 ∧
      claim.1.target = ∑ y, witness y * claim.1.multiplier y ∧
      encodeWitness config witness = some claim.2 }

/-- The product-sum claim holds for a witness compatible with the opening's input oracle. -/
def productClaimProximity (config : Fri.Config)
    (claim : OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
      (inputOracle Ghash config)) (witness : PackedWitness config) : Prop :=
  claim.1.target = ∑ y, witness y * claim.1.multiplier y ∧
    oracleCompatible config claim.2 witness

end Binius.Binius64.Interaction
