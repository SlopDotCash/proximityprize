/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TieredMca

/-! # Exact jet degrees in an order-two separant chain

At each stage of order two, use the actual cut jet degree
`J = 1 + 2*k*(t-1)`. The two rational coefficients are independent of
the current degree. Lower orders retain the quadratic charge of TieredMca.
-/

set_option autoImplicit false

namespace ProximityGap.SharpMixedChain

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks StratifiedSecondOrderProduction

/-- Incidence factor shared by both initial mixed-degree terms. -/
def factor (n k L A : ℕ) : ℚ :=
  (((n-L+1 : ℕ) : ℚ) / (A-L+1 : ℕ)) * dimensionSensitiveIncidenceProduct n A k 1 2

/-- Coefficient of the cube of the cut jet degree. -/
def coeffThree (n k L A H : ℕ) : ℚ := H * factor n k L A

/-- Coefficient of total degree times the square of the cut jet degree. -/
def coeffTwo (n k L A H : ℕ) : ℚ :=
  ((3 * (1 + 2*k*H) : ℕ) : ℚ) * factor n k L A +
    ((n-L : ℕ) : ℚ) * dimensionSensitiveIncidenceProduct n L k 1 2

/-- Integer charge for one order-two stage. -/
def high (k C₃ C₂ t : ℕ) : ℕ :=
  let J := 1 + 2*k*(t-1)
  C₃ * J^3 + C₂ * t * J^2

/-- The last jet degree caps the number of order-two stages. -/
def sharpCost (k C₃ C₂ B v e : ℕ) : ℕ :=
  (∑ i ∈ range e, high k C₃ C₂ (v-i)) + B * (∑ t ∈ range (v+1), t^2)

/-- Exact separation of the two contributions before rounding. -/
theorem stage_exact (n k L A h t : ℕ) :
    let J := 1 + 2*k*(t-1)
    regularPowerBatchedAgreementSharpBound 2 n 1 k k L A t h =
      coeffThree n k L A h * (J : ℚ)^3 + coeffTwo n k L A h * t * (J : ℚ)^2 := by
  simp only [regularPowerBatchedAgreementSharpBound, regularPowerBatchedInitialMixedDegree,
    regularPowerBatchedCutJetDegree, regularPowerBatchedCutChallengeDegree,
    coeffThree, coeffTwo, factor, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem high_mono (k C₃ C₂ : ℕ) : Monotone (high k C₃ C₂) := by
  intro x y h
  have hj : 1 + 2*k*(x-1) ≤ 1 + 2*k*(y-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h 1)) 1
  exact Nat.add_le_add (Nat.mul_le_mul_left C₃ (Nat.pow_le_pow_left hj 3))
    (Nat.mul_le_mul (Nat.mul_le_mul_left C₂ h) (Nat.pow_le_pow_left hj 2))

/-- A single rounded charge at any upper bound on the current degree. -/
theorem stage_le_high {n k L A H h t v C₃ C₂ : ℕ} (hh : h ≤ H) (ht : t ≤ v)
    (hC₃ : coeffThree n k L A H ≤ C₃) (hC₂ : coeffTwo n k L A H ≤ C₂) :
    regularPowerBatchedAgreementSharpBound 2 n 1 k k L A t h ≤ (high k C₃ C₂ v : ℚ) := by
  have hf : 0 ≤ factor n k L A := by
    unfold factor
    exact mul_nonneg (by positivity) (dimensionSensitiveIncidenceProduct_nonneg ..)
  have h3 : coeffThree n k L A h ≤ C₃ := by
    apply le_trans _ hC₃
    unfold coeffThree
    gcongr
  have h2 : coeffTwo n k L A h ≤ C₂ := by
    apply le_trans _ hC₂
    unfold coeffTwo
    gcongr
  apply le_trans _ (Nat.cast_le.mpr (high_mono k C₃ C₂ ht))
  rw [stage_exact]
  simp only [high, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  gcongr

private theorem high_step (k C₃ C₂ B v e : ℕ) :
    high k C₃ C₂ (v+1) + sharpCost k C₃ C₂ B v e ≤ sharpCost k C₃ C₂ B (v+1) (e+1) := by
  have he : ∑ i ∈ range (e+1), high k C₃ C₂ (v+1-i) =
      ∑ i ∈ range e, high k C₃ C₂ (v-i) + high k C₃ C₂ (v+1) := by
    rw [sum_range_succ']
    simp
  unfold sharpCost
  rw [he, sum_range_succ (fun t : ℕ => t^2) (v+1), mul_add B]
  omega

private theorem low_step (k C₃ C₂ B v e : ℕ) :
    B * (v+1)^2 + sharpCost k C₃ C₂ B v e ≤ sharpCost k C₃ C₂ B (v+1) e := by
  have ht : ∑ i ∈ range e, high k C₃ C₂ (v-i) ≤
      ∑ i ∈ range e, high k C₃ C₂ (v+1-i) :=
    sum_le_sum fun i _ => high_mono k C₃ C₂ (by omega)
  unfold sharpCost
  rw [sum_range_succ (fun t : ℕ => t^2) (v+1), mul_add B]
  omega

open Classical in
/-- A stage of order two decreases the degree in the last jet.
All stages strictly decrease the total degree. -/
theorem chain_bound {R : Type*} [CommRing R] [DecidableEq (SeparantStage R 2)]
    {Q term : DifferentialPolynomial R 2}
    {stages : List (SeparantStage R 2)} (hc : SeparantChain Q stages term)
    {n k L A H h C₃ C₂ B : ℕ} (hk : 0 < k) (hh : h ≤ H)
    (hC₃ : coeffThree n k L A H ≤ C₃) (hC₂ : coeffTwo n k L A H ≤ C₂)
    (hB : ∀ j : Fin 3, j.val < 2 → stageUnit j.val n k L A H ≤ B) :
    ∀ v e : ℕ, jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ∑ s ∈ stages.toFinset, regularPowerBatchedAgreementSharpBound s.2.val n 1 k k L A
        (jetTotalDegree s.1) h ≤ (sharpCost k C₃ C₂ B v e : ℚ) := by
  classical
  induction hc with
  | terminal =>
    intro v e _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro v e hv he
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have ht : 0 < jetTotalDegree Q := hdep.trans_le (jetDegree_le_total _ _)
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q,j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w+1 := ⟨v-1, by omega⟩
    have hunit := stage_le_unit j.val n k L A H (jetTotalDegree Q) h hk ht hh
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w+1 := ⟨e-1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih v e (by omega) hsep
      have top := stage_le_high hh hv hC₃ hC₂
      apply (add_le_add top tail_le).trans
      exact_mod_cast high_step k C₃ C₂ B v e
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih v e (by omega) ((jetDegree_separant_le Q j (Fin.last 2)).trans he)
      have low : regularPowerBatchedAgreementSharpBound j.val n 1 k k L A (jetTotalDegree Q) h ≤
          ((B * (v+1)^2 : ℕ) : ℚ) := by
        apply hunit.trans
        have hp : (jetTotalDegree Q)^(j.val+1) ≤ (v+1)^2 :=
          (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.cast_mul]
        exact mul_le_mul (hB j ho) (by exact_mod_cast hp) (by positivity) (by positivity)
      apply (add_le_add low tail_le).trans
      exact_mod_cast low_step k C₃ C₂ B v e

#print axioms stage_exact
#print axioms stage_le_high
#print axioms chain_bound

end ProximityGap.SharpMixedChain
