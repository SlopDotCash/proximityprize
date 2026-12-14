/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.RelationBatching
public import ArkLib.Data.Probability.Instances

/-!
# Collision bound for Binius64 relation batching

For fixed witness tables, the discrepancy of the combined claim is a polynomial in the
batching challenge. An invalid input relation gives a nonzero coefficient, so the number of
challenges at which it disappears is at most one less than the number of input relations.
-/

@[expose] public section

namespace Binius.Binius64.BatchedOpening

open Fri.Batch (Config)
open OracleComp Polynomial
open scoped BigOperators ENNReal

variable {F : Type} [CommRing F] {config : Config}

private noncomputable def discrepancyPolynomial (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config)) : Polynomial F :=
  ∑ j : Fin relations.length,
    Polynomial.monomial j.val
      ((relations.get j).claim - relationSum witness.message (relations.get j))

private theorem discrepancyPolynomial_eval (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config)) (μ : F) :
    (discrepancyPolynomial witness relations).eval μ =
      (combineRelations relations μ).claim -
        relationSum witness.message (combineRelations relations μ) := by
  rw [combineRelations_residual, discrepancyPolynomial]
  change Polynomial.evalRingHom μ (∑ j : Fin relations.length, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Polynomial.eval μ (Polynomial.monomial j.val _) = _
  rw [Polynomial.eval_monomial, mul_comm]

private theorem discrepancyPolynomial_coeff (witness : RoundWitness F config)
    (relations : List (LiteralRelation F config)) (i : Nat) :
    (discrepancyPolynomial witness relations).coeff i =
      if hi : i < relations.length then
        (relations.get ⟨i, hi⟩).claim - relationSum witness.message (relations.get ⟨i, hi⟩)
      else 0 := by
  unfold discrepancyPolynomial
  change Polynomial.lcoeff F i (∑ j : Fin relations.length, _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  split
  · rename_i hi
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin relations.length)]
    · simp
    · intro j _ hj
      simp [show j.val ≠ i from fun h => hj (Fin.ext h)]
    · simp
  · rename_i hi
    exact Finset.sum_eq_zero fun j _ => by
      simp [show j.val ≠ i from fun h => hi (h ▸ j.isLt)]

/-- If a claim fails for these fixed witness tables, the probability that its batch holds
at a uniform challenge is at most `(relations.length - 1) / |F|`. -/
theorem pr_relation_batch_collision_le [NoZeroDivisors F] [Fintype F] [SampleableType F]
    (witness : RoundWitness F config) (relations : List (LiteralRelation F config))
    (hFalse : ∃ relation ∈ relations, ¬ relation.holds witness) :
    Pr{let μ ← $ᵗ F}[(combineRelations relations μ).holds witness] ≤
      ((relations.length - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hdegree : (discrepancyPolynomial witness relations).natDegree ≤ relations.length - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [discrepancyPolynomial_coeff, dite_eq_right (by omega)]
  have hne : discrepancyPolynomial witness relations ≠ 0 := by
    obtain ⟨relation, hm, hBad⟩ := hFalse
    obtain ⟨i, rfl⟩ := List.get_of_mem hm
    intro h
    apply hBad
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff i.val) h
    rwa [discrepancyPolynomial_coeff, dite_eq_left i.isLt, Polynomial.coeff_zero,
      sub_eq_zero] at hcoeff
  simpa only [discrepancyPolynomial_eval, Polynomial.eval_zero, sub_eq_zero,
    LiteralRelation.holds] using
    Probability.prob_polynomial_eval_eq_le (q := 0) hne hdegree (by simp)

/-- The same bound holds for an existentially quantified witness when the pre-challenge
input oracles determine at most one compatible witness. -/
theorem pr_relation_batch_exists_collision_le {W : Type}
    [NoZeroDivisors F] [Fintype F] [SampleableType F]
    (witness : W → RoundWitness F config) (compatible : W → Prop)
    (relations : List (LiteralRelation F config))
    (unique : ∀ w₁ w₂, compatible w₁ → compatible w₂ → w₁ = w₂)
    (hFalse : ∀ w, compatible w → ∃ relation ∈ relations, ¬ relation.holds (witness w)) :
    Pr{let μ ← $ᵗ F}[∃ w, compatible w ∧ (combineRelations relations μ).holds (witness w)] ≤
      ((relations.length - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  by_cases hex : ∃ w, compatible w
  · obtain ⟨w₀, hw₀⟩ := hex
    refine (prEvent_mono _ _ (fun μ => (combineRelations relations μ).holds (witness w₀)) ?_).trans
      (pr_relation_batch_collision_le (witness w₀) relations (hFalse w₀ hw₀))
    rintro μ ⟨w, hw, hpass⟩
    simpa only [unique w w₀ hw hw₀] using hpass
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro μ ⟨w, hw, _⟩
      exact hex ⟨w, hw⟩

end Binius.Binius64.BatchedOpening
