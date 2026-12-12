/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
import ArkLib.Extensions.ProofSystem.Binius.Binius64.PublicEvaluation.Correctness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.PublicEvaluation.OrdinarySoundness

/-!
# Public evaluation regression

Two packed coordinates distinguish high-to-low sumcheck order from low-to-high order.
The terminal check must reject both a false local claim and a changed round message.
-/

namespace Binius.Binius64.PublicEvaluation.Tests

run_cmd do
  let words : Array UInt64 := #[0, 0, 0, 0, 1]
  let point : Array Ghash := #[0, 0, 0, 0, 0, 0, 0, 0, 1]
  let row : Fin 7 → Ghash := fun _ => 0
  let challenges : Array Ghash := #[1, 0]
  let some messages := prove words point row challenges |
    throwError "The honest public prover did not produce messages."
  let check := verify words point row challenges
  unless check messages == some ⟨1, 1, 1⟩ do
    throwError "The public verifier evaluated the wrong packed coordinate."
  unless expectedEvaluation words point == some 1 do
    throwError "The public soundness relation evaluated the wrong packed coordinate."
  let shortPoint := point.pop
  if (prove words shortPoint row challenges).isSome ||
      (verify words shortPoint row challenges messages).isSome ||
      (expectedEvaluation words shortPoint).isSome then
    throwError "Public evaluation accepted a point shorter than the packed input arity."
  unless verify words (point.push 1) row challenges messages == some ⟨1, 1, 0⟩ do
    throwError "The public verifier did not extend the evaluation by zero."
  unless expectedEvaluation words (point.push 1) == some 0 do
    throwError "The public soundness relation did not extend the evaluation by zero."
  if (check { messages with claim := messages.claim + 1 }).isSome then
    throwError "The public verifier accepted a claim inconsistent with the columns."
  let rounds := messages.rounds.modify 1 fun msg => { msg with constant := msg.constant + 1 }
  if (check { messages with rounds }).isSome then
    throwError "The public verifier accepted a wrong terminal product."

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``exists_prove_verify, ``pr_headVerify_eq_productSum_le,
      ``prob_roundTarget_push_eq_residual_le, ``prob_false_eval_le] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end Binius.Binius64.PublicEvaluation.Tests
