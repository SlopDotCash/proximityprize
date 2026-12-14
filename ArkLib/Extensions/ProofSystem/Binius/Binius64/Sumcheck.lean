/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Compressed quadratic sumcheck messages

The Binius64 opening sends the constant and linear coefficients of each product-sumcheck
round. The verifier recovers the quadratic coefficient from the running claim, then evaluates
the recovered polynomial at the round challenge.

## References

* Binius64, `crates/ip/src/sumcheck/common.rs` and `crates/iop/src/basefold/opening.rs`.
-/

@[expose] public section

namespace Binius.Binius64.Sumcheck

open RingSwitching.Packing.ProductSumcheck

/-- The coefficients of degree zero and one of a quadratic sumcheck message. -/
structure RoundMessage (F : Type) where
  constant : F
  linear : F
  deriving Repr, BEq

variable {F : Type} [CommRing F]

/-- Recover the unique quadratic coefficient that makes the evaluations at zero and one
sum to the running claim. -/
def RoundMessage.quadratic (msg : RoundMessage F) (claim : F) : F :=
  claim - msg.constant - (msg.constant + msg.linear)

/-- Evaluate the reconstructed round polynomial at the verifier's challenge. -/
def RoundMessage.evaluate (msg : RoundMessage F) (claim challenge : F) : F :=
  msg.constant + challenge * (msg.linear + challenge * msg.quadratic claim)

/-- The reconstructed polynomial satisfies the sumcheck identity for every message. -/
theorem RoundMessage.evaluate_zero_add_evaluate_one (msg : RoundMessage F) (claim : F) :
    msg.evaluate claim 0 + msg.evaluate claim 1 = claim := by
  simp [RoundMessage.evaluate, RoundMessage.quadratic]
  ring

/-- If the full polynomial satisfies the sumcheck identity, reconstruction preserves its
quadratic coefficient. -/
theorem RoundMessage.quadratic_eq_of_claim (msg : RoundMessage F) (claim coeff : F)
    (h : claim = msg.constant + (msg.constant + msg.linear + coeff)) :
    msg.quadratic claim = coeff := by
  rw [h]
  simp [RoundMessage.quadratic]

/-- Send the first two coefficients of a degree-bounded polynomial. -/
def compress (full : _root_.Sumcheck.Impl.Representation.Message F 2) : RoundMessage F :=
  ⟨full.val.coeff 0, full.val.coeff 1⟩

/-- Compression preserves evaluation on polynomials that satisfy the sumcheck identity. -/
theorem evaluate_compress [BEq F] [LawfulBEq F]
    (full : _root_.Sumcheck.Impl.Representation.Message F 2) (claim challenge : F)
    (h : full.val.toPoly.eval 0 + full.val.toPoly.eval 1 = claim) :
    (compress full).evaluate claim challenge = full.val.toPoly.eval challenge := by
  have hdeg : full.val.toPoly.degree ≤ 2 := by
    rw [← CompPoly.CPolynomial.degree_toPoly]
    exact full.property
  have hnat : full.val.toPoly.natDegree < 3 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hdeg)
  have eval (x : F) : full.val.toPoly.eval x =
      full.val.coeff 0 + x * (full.val.coeff 1 + x * full.val.coeff 2) := by
    rw [Polynomial.eval_eq_sum_range' hnat]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      CompPoly.CPolynomial.coeff_toPoly, pow_zero, mul_one, pow_one]
    ring
  have hclaim : claim = (compress full).constant +
      ((compress full).constant + (compress full).linear + full.val.coeff 2) := by
    rw [← h, eval, eval]
    simp [compress, add_assoc]
  rw [eval, RoundMessage.evaluate, RoundMessage.quadratic_eq_of_claim _ _ _ hclaim]
  rfl

/-- The honest Binius64 message: truncate the quadratic product-sumcheck polynomial. -/
def honestMessage [BEq F] [LawfulBEq F] {n : ℕ} (i : Fin n)
    (a p : (Fin n → Fin 2) → F) (r : Fin i → F) :
    RoundMessage F :=
  compress (Computable.roundMessage i a p r)

/-- Generate all round messages, using only the earlier challenges for each message. -/
def honestRounds [BEq F] [LawfulBEq F] {n : ℕ} (a p : (Fin n → Fin 2) → F)
    (challenges : Array F) : Array (RoundMessage F) :=
  Array.ofFn fun i : Fin n => honestMessage i a p (fun j => challenges[j.val]?.getD 0)

/-- Compute the running claim after a sequence of challenge responses. -/
def finalClaim (target : F) (rounds : List (RoundMessage F × F)) : F :=
  rounds.foldl (fun claim (msg, challenge) => msg.evaluate claim challenge) target

end Binius.Binius64.Sumcheck
