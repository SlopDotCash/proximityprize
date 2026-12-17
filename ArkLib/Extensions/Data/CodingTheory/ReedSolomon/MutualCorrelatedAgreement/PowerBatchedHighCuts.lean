/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 323d1d0e319cc6c43cbceb8ed784dfa7c1c3456f.
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerBatchedSharpRegularAgreement

@[expose] public section

namespace ReedSolomon

open PolynomialDifferential Polynomial

variable {E : Type*} [Field E]

/-- A polynomial is a retained high cut exactly when it is a joint common Taylor numerator whose
Taylor index is at least `k`. -/
theorem mem_regularPowerBatchedHighCuts_iff {r : ℕ} (center : E)
    (Q : DifferentialPolynomial E[X] r) (K k τ : ℕ)
    (f : MvPolynomial (Option (Fin (r + 1))) E) :
    f ∈ regularPowerBatchedHighCuts center Q K k τ ↔
      ∃ l : Fin K, k ≤ l.val ∧ jointCommonTaylorNumerator center Q τ l = f := by
  simp only [regularPowerBatchedHighCuts, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The challenge side of the common Taylor cut rectangle is positive. -/
theorem regularPowerBatchedCutChallengeDegree_pos {ℓ K h τ : ℕ} (hτpos : 0 < τ)
    (hD : 0 < ℓ + h) : 0 < regularPowerBatchedCutChallengeDegree ℓ K h (τ := τ) := by
  unfold regularPowerBatchedCutChallengeDegree
  by_cases hℓ : 0 < ℓ
  · omega
  · exact Nat.add_pos_right ℓ (Nat.mul_pos hτpos (by omega))

/-- The jet side of the common Taylor cut rectangle is positive. -/
theorem regularPowerBatchedCutJetDegree_pos (K v τ : ℕ) :
    0 < regularPowerBatchedCutJetDegree K v (τ := τ) := by
  simp only [regularPowerBatchedCutJetDegree]
  omega

end ReedSolomon
