/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitch

/-!
# Single-oracle Binius64 ring-switching opening

The input statement is an evaluation claim for the bit table. The prover uses the packed
witness to send a tensor column table and to run the product-sumcheck opening. The verifier
checks the columns against the original claim, batches them with seven challenges, then uses
the prefix ring-switching multiplier in the opening.

The executable replay consumes explicit verifier challenges. Its scope is the interactive
oracle layer: input and prover oracles are words, not Merkle commitments.
-/

@[expose] public section

namespace Binius.Binius64.SingleOracle

open RingSwitching.Packing.TensorPrefix.Computable (materialize)

/-- The source evaluation claim. The point is split into packing coordinates, packed-table
coordinates, and any extra coordinates above the length of that table. -/
structure Statement (n s : ℕ) where
  /-- The coordinates of the bits within a packed field element. -/
  packingPoint : Fin 7 → Ghash
  /-- The coordinates of the packed Boolean table. -/
  packedPoint : Fin n → Ghash
  /-- The evaluation coordinates whose Boolean indices are fixed to zero on the support. -/
  surplusPoint : Fin s → Ghash
  /-- The number of used packed cells, before padding. -/
  packedLength : ℕ
  /-- The claimed evaluation of the source bit table. -/
  value : Ghash

/-- The ring-switching column table followed by the product-sumcheck opening. -/
structure Messages where
  /-- The tensor columns sent before the row-batching challenge. -/
  columns : RingSwitch.BasisIndex → Ghash
  /-- The prover's product-sumcheck messages and folded oracle words. -/
  opening : Opening.Messages Ghash

/-- The product-sum claim obtained from the ring-switching head. The multiplier ignores
padding cells and accounts for the surplus source coordinates. -/
def Statement.productClaim {n s : ℕ} (stmt : Statement n s) (target : Ghash)
    (row : Fin 7 → Ghash) : Opening.Statement Ghash n where
  target := target
  multiplier := RingSwitch.multiplierTable stmt.packedLength stmt.packedPoint stmt.surplusPoint row
  evaluateMultiplier := RingSwitch.evaluateMultiplier stmt.packedLength stmt.packedPoint
    stmt.surplusPoint row
  evaluateMultiplier_eq point := by
    rw [RingSwitch.evaluateMultiplier_eq_eval_mle,
      RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq]

/-- Check the fold schedule, GHASH domain size, and shape of the source evaluation point. -/
def compatible {n s : ℕ} (statement : Statement n s) (config : Fri.Config) : Bool :=
  config.isValid && 0 < config.logLength && config.logLength < 128 &&
    config.challengeCount == n && statement.packedLength ≤ 2 ^ n

/-- Apply the configured interleaved encoder to the packed witness. The array includes the
zero padding out to the full Boolean cube. -/
def encode (config : Fri.Config) (packed : Array Ghash) : Option (Array Ghash) :=
  Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize packed

/-- Produce the honest column, sumcheck and folded-word messages from the packed witness.
The initial oracle is encoded from the same packed table used in sumcheck. -/
def prove {n s : ℕ} (statement : Statement n s) (config : Fri.Config)
    (packed : Array Ghash) (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) :
    Option (Array Ghash × Messages) := do
  if !compatible statement config ||
      !(packed.extract statement.packedLength packed.size).all (· == 0) then
    failure
  let input ← encode config packed
  let table := RingSwitch.packedTable (n := n) packed
  let columns := RingSwitch.honestColumns statement.packedLength statement.packedPoint
    statement.surplusPoint table
  let multiplier := RingSwitch.multiplierTable statement.packedLength statement.packedPoint
    statement.surplusPoint rowChallenge
  let opening ← Opening.prove config gaoMateerTwiddle (materialize multiplier) table input
    challenges
  return (input, ⟨columns, opening⟩)

/-- Check the source claim and return the packed polynomial's evaluation on acceptance.
The initial oracle and all prover words are read as ideal oracle words. -/
def verify {n s : ℕ} (statement : Statement n s) (config : Fri.Config)
    (input : Array Ghash) (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash)
    (messages : Messages) (queries : Array Nat) : Option Ghash := do
  if !compatible statement config then failure
  let target ← RingSwitch.headVerify statement.packingPoint statement.value messages.columns
    rowChallenge
  let claim := statement.productClaim target rowChallenge
  let evaluate (point : Array Ghash) := claim.evaluateMultiplier fun i => point[i.val]?.getD 0
  Opening.verify config gaoMateerTwiddle claim.target evaluate input challenges
    messages.opening queries

end Binius.Binius64.SingleOracle
