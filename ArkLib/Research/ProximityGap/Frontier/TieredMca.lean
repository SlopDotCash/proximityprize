/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StratifiedSecondOrderProduction
import ArkLib.Research.ProximityGap.Frontier.TieredSeparantLists

/-! # Charging only the high-order stages of a line certificate

A second-order equation of index at most `W` has at most `W / 2` stages
of order two. The list argument uses this to count direct jet stages.
Here the stage costs are the sharp mixed degrees for a line, including
the scalar height and the second incidence parameter `L`.
-/
set_option autoImplicit false
namespace ProximityGap.TieredMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks StratifiedSecondOrderProduction

/-- Cubic cost for at most `e` stages. The quadratic sum covers all lower orders. -/
def cost (C B v e : ℕ) : ℕ :=
  C * (∑ i ∈ range e, (v-i)^3) + B * (∑ t ∈ range (v+1), t^2)

private theorem high_step (C B v e : ℕ) :
    C * (v+1)^3 + cost C B v e ≤ cost C B (v+1) (e+1) := by
  have he : ∑ i ∈ range (e+1), (v+1-i)^3 = ∑ i ∈ range e, (v-i)^3 + (v+1)^3 := by
    rw [sum_range_succ']
    simp
  unfold cost
  rw [he, sum_range_succ (fun t : ℕ => t^2) (v+1), mul_add C, mul_add B]
  omega

private theorem low_step (C B v e : ℕ) :
    B * (v+1)^2 + cost C B v e ≤ cost C B (v+1) e := by
  have ht : C * (∑ i ∈ range e, (v-i)^3) ≤ C * (∑ i ∈ range e, (v+1-i)^3) := by
    apply Nat.mul_le_mul_left
    exact sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) _
  unfold cost
  rw [sum_range_succ (fun t : ℕ => t^2) (v+1), mul_add B]
  omega

open Classical in
/-- A stage of order two decreases the degree in the last jet.
All stages strictly decrease the total degree. -/
theorem chain_bound {R : Type*} [CommRing R] [DecidableEq (SeparantStage R 2)]
    {Q term : DifferentialPolynomial R 2}
    {stages : List (SeparantStage R 2)} (hc : SeparantChain Q stages term)
    {n k L A H h C B : ℕ} (hk : 0 < k) (hh : h ≤ H)
    (hC : stageUnit 2 n k L A H ≤ C)
    (hB : ∀ j : Fin 3, j.val < 2 → stageUnit j.val n k L A H ≤ B) :
    ∀ v e : ℕ, jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ∑ s ∈ stages.toFinset, regularPowerBatchedAgreementSharpBound s.2.val n 1 k k L A
        (jetTotalDegree s.1) h ≤ (cost C B v e : ℚ) := by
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
      have top : regularPowerBatchedAgreementSharpBound 2 n 1 k k L A (jetTotalDegree Q) h ≤
          ((C * (v+1)^3 : ℕ) : ℚ) := by
        apply hunit.trans
        push_cast
        exact mul_le_mul hC (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv) 3)
          (by positivity) (by positivity)
      apply (add_le_add top tail_le).trans
      exact_mod_cast high_step C B v e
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
      exact_mod_cast low_step C B v e

private abbrev length30 := 1073741824

/-- Numerical certificate for one agreement threshold at length `2^30`. -/
structure Row where
  A : ℕ
  k : ℕ
  m : ℕ
  W : ℕ
  v : ℕ
  H : ℕ
  L : ℕ
  r : ℕ
  N : ℕ
  C : ℕ
  B : ℕ
  deriving DecidableEq

/-- Rows at rates one quarter, one eighth and one sixteenth. -/
def row : Fin 3 → Row
  | 0 => ⟨501587658, 268435456, 29, 17, 54, 5596, 277046794, 23936, 25949049063120,
    148626214942945035141550463659718, 59340319267023816701295⟩
  | 1 => ⟨338202729, 134217728, 29, 21, 73, 5995, 142780249, 32604, 35434496664908,
    47683098028180976486824095374798, 28462675154329480724368⟩
  | 2 => ⟨229045387, 67108864, 29, 25, 98, 6548, 74612243, 42561, 46383378852265,
    16155816299362536477547180725680, 14249708524817223710879⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
-- Evaluate the two finite interpolation counts for all three production rows.
private theorem counts (i : Fin 3) : let c := row i
    blockBudget c.m c.W c.v = c.r ∧ sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N := by
  dsimp only
  rw [← SecondOrderPrimeFieldCuts.blockSum_eq
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    SecondOrderPrimeFieldCuts.sourceBudget_eq (by fin_cases i <;> decide)]
  fin_cases i <;> decide

private theorem units (i : Fin 3) : let c := row i
    stageUnit 2 length30 c.k c.L c.A c.H ≤ c.C ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  constructor
  · fin_cases i <;> norm_num [row,stageUnit,dimensionSensitiveIncidenceProduct,length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [row,stageUnit,dimensionSensitiveIncidenceProduct,length30]

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = SecondOrderPrimeFieldCuts.balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]

set_option maxRecDepth 10000 in
private theorem payment (i : Fin 3) : let c := row i
    c.H + cost c.C c.B c.v (c.W/2) ≤ BlsScalarSubgroup.P/2^128 := by
  dsimp only [cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide

set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 3) (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((row i).k - 1) (row i).v < ringChar F) :
    let c := row i
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P/2^128 ∧ ∀ z ∉ E, ∀ P : F[X], P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x+z*w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := row i
  have hd : 0 < c.k-1 := by fin_cases i <;> decide
  have hc : c.m*c.A ≤ (c.k-1)*(c.v+1) := by fin_cases i <;> decide
  have hv := jet_cap (W := c.W) hc
  have lo := source_card_lower (L := c.m*c.A) (W := c.W) (v := c.v) hd
  have hr := origin_rank (F := F) (m := c.m) hd hv
  rw [(counts i).1] at hr
  rw [(counts i).2] at lo
  have surplus : length30*c.r < c.N := by fin_cases i <;> decide
  obtain ⟨cert, hsupp⟩ := TieredSeparantLists.supported_certificate_with_height
    (m := c.m) (A := c.A) (ℓ := 1) (d := 2) (W := c.W) (ν := c.v) hd le_rfl
    (show c.k ≤ c.k-1+1 by omega) dom
    (fun x => powerBatchedCoordinate (ℓ := 1) fun j => (![u,w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hv hr (surplus.trans_le lo)
  have he := TieredSeparantLists.jetDegree_last_le (by decide) hsupp
  have hh : length30*c.r*(1*c.v) /
      ((partitionSupportExponents (c.k-1) 2 c.W (c.m*c.A : ℕ) hd).card - length30*c.r) ≤ c.H := by
    apply (Nat.div_le_div_left (Nat.sub_le_sub_right lo _) (Nat.sub_pos_of_lt surplus)).trans
    fin_cases i <;> decide
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2^128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := chain_bound chain (by fin_cases i <;> decide : 0 < c.k) hh (units i).1 (units i).2
    c.v (c.W/2) cert.jetTotalDegree_le he
  apply (add_le_add (Nat.cast_le.mpr hh) hsum).trans
  exact_mod_cast payment i

#print axioms chain_bound
#print axioms recover

end ProximityGap.TieredMca
