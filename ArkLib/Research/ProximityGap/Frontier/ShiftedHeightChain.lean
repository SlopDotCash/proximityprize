/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ActualHeightAgreement
/-! # Decreasing scalar-height charges along a mixed separant chain
The class-cap induction of `ClassCapMixedChain` now carries the interpolation
height invariant. Its order-two stage at counter `z` pays height `H-z`.
-/
set_option autoImplicit false
namespace ProximityGap.ShiftedHeightChain
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open SharpMixedChain StratifiedSecondOrderProduction
/-- Sum of class-specific top charges and the lower-order quadratic budget. -/
def cost (k B v e z : ℕ) (C C₃ C₂ : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, high k (C₃ (i + z)) (C₂ (i + z)) (C (i + z) - (i + z))) +
    B * (∑ t ∈ range (v + 1), t ^ 2)
open Classical in
/-- The mixed chain charge respects any supplied support-cap profile. -/
theorem chain_bound {R : Type*} [CommRing R] [DecidableEq (SeparantStage R[X] 2)]
    {Q term : DifferentialPolynomial R[X] 2} {stages : List (SeparantStage R[X] 2)}
    (hc : SeparantChain Q stages term) {n k L A H B E : ℕ} {C₃ C₂ : ℕ → ℕ}
    (hk : 0 < k)
    (hC₃ : ∀ z < E, coeffThree n k L A (H - z) ≤ C₃ z)
    (hC₂ : ∀ z < E, coeffTwo n k L A (H - z) ≤ C₂ z)
    (hB : ∀ j : Fin 3, j.val < 2 → stageUnit j.val n k L A H ≤ B) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ClassCapMixedChain.Stays Q C z → ShiftedJetHeight.Stays Q H z → e + z ≤ E →
      ∑ s ∈ stages.toFinset, regularPowerBatchedAgreementSharpBound s.2.val n 1 k k L A
        (jetTotalDegree s.1) (ShiftedJetHeight.height s.1) ≤ (cost k B v e z C C₃ C₂ : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs hh hz
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have ht : 0 < jetTotalDegree Q := hdep.trans_le (jetDegree_le_total _ _)
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
        (hh.step _ (by omega)) (by omega)
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top := stage_le_high hh.height_le hv' (hC₃ z (by omega)) (hC₂ z (by omega))
      have hstep : high k (C₃ z) (C₂ z) (C z - z) + cost k B v e (z + 1) C C₃ C₂ ≤
          cost k B (v + 1) (e + 1) z C C₃ C₂ := by
        unfold cost
        rw [sum_range_succ' (fun i => high k (C₃ (i + z)) (C₂ (i + z)) (C (i + z) - (i + z))),
          sum_range_succ (fun t : ℕ => t ^ 2) (v + 1), mul_add B]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he)
        (hs.step _ _ (by rw [ite_eq_right hj'])) (hh.step _ (by omega)) hz
      have low : regularPowerBatchedAgreementSharpBound j.val n 1 k k L A
          (jetTotalDegree Q) (ShiftedJetHeight.height Q) ≤
          ((B * (v + 1) ^ 2 : ℕ) : ℚ) := by
        apply (stage_le_unit j.val n k L A H (jetTotalDegree Q) (ShiftedJetHeight.height Q)
          hk ht (hh.height_le.trans (Nat.sub_le ..))).trans
        have hp : (jetTotalDegree Q) ^ (j.val + 1) ≤ (v + 1) ^ 2 :=
          (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.cast_mul]
        exact mul_le_mul (hB j ho) (by exact_mod_cast hp) (by positivity) (by positivity)
      have hstep : B * (v + 1) ^ 2 + cost k B v e z C C₃ C₂ = cost k B (v + 1) e z C C₃ C₂ := by
        simp only [cost, sum_range_succ (fun t : ℕ => t ^ 2) (v + 1), mul_add]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)
#print axioms chain_bound
end ProximityGap.ShiftedHeightChain
