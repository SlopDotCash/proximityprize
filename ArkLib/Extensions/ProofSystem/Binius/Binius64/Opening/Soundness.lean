/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Sumcheck.Soundness

/-!
# Compressed sumcheck steps of the Binius64 opening

The opening advances its sumcheck claim using one compressed message and one challenge
at a time. The degree-two collision bound applies to this executable update.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open MvPolynomial Probability OracleSpec OracleComp
open RingSwitching.Packing.ProductSumcheck
open scoped ENNReal NNReal

variable {F : Type} [CommRing F]

/-- Appending a sent message and its challenge advances the executable running claim by
exactly that round's evaluation. -/
theorem roundTarget_push (target : F) (rounds : Array (Sumcheck.RoundMessage F))
    (challenges : Array F) (msg : Sumcheck.RoundMessage F) (challenge : F)
    (hSize : rounds.size = challenges.size) :
    roundTarget target (rounds.push msg) (challenges.push challenge) =
      (roundTarget target rounds challenges).map fun running => msg.evaluate running challenge := by
  simp only [roundTarget, Array.size_push, hSize, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Array.toList_push]
  rw [List.zip_append (by simpa using hSize)]
  simp [Sumcheck.finalClaim]

/-- A fixed prefix of the executable opening changes a false sumcheck state to a true
residual claim with probability at most `2 / |F|` when the original oracle fixes the
witness. The event uses the same `roundTarget` as the opening verifier. -/
theorem prob_roundTarget_push_eq_residual_le [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] [SampleableType F] {n : ℕ} (i : Fin n)
    (a : (Fin n → Fin 2) → F) (target : F) (rounds : Array (Sumcheck.RoundMessage F))
    (challenges : Array F) (msg : Sumcheck.RoundMessage F)
    (hRounds : rounds.size = i.val) (hChallenges : challenges.size = i.val)
    (compatible : ((Fin n → Fin 2) → F) → Prop)
    (unique : ∀ ⦃p q⦄, compatible p → compatible q → p = q) :
    let earlier : Fin i → F := fun j => challenges.getD j.val 0
    let claim := Sumcheck.finalClaim target (rounds.toList.zip challenges.toList)
    Pr{let c ← $ᵗ F}[∃ p, compatible p ∧ ¬ Sumcheck.beforeChallenge i a p earlier msg claim ∧
      roundTarget target (rounds.push msg) (challenges.push c) =
        some (hypercubeSum n (MLE a * MLE p) (i + 1) (Fin.snoc earlier c))] ≤
        (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  let earlier : Fin i → F := fun j => challenges.getD j.val 0
  let claim := Sumcheck.finalClaim target (rounds.toList.zip challenges.toList)
  have hSize := hRounds.trans hChallenges.symm
  have hTarget : roundTarget target rounds challenges = some claim := by
    simp [roundTarget, hSize, claim]
  simp_rw [roundTarget_push target rounds challenges msg _ hSize, hTarget, Option.map_some,
    Option.some.injEq]
  exact Sumcheck.prob_afterChallenge_of_not_beforeChallenge_le i a earlier msg claim
    compatible unique

end Binius.Binius64.Opening
