/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ClassCapColumnSlots
import ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
/-! # Production MCA from class-dependent caps and exact location slots
Unconditional lower - rate safety on every injective prime - field grid of length
`2 ^ 30`. The operational smooth - domain answer is bracketed in the BLS - to - 256
regime. No claimed equality with the unknown optimal MCA threshold.
-/
set_option autoImplicit false
namespace ProximityGap.ClassCapColumnMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open private balanced_cost rows_eq from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open StratifiedSecondOrderProduction SharpMixedChain
private abbrev length30 := 1073741824
/-- Reuse the numerical profile interface of the full-support construction. -/
abbrev Profile := ColumnBudgetMca.Profile
/-- The three lower rates share one lower cut on the prime field size. -/
def profile : Fin 3 → Profile
  | 0 => ⟨497946128, 268435456, 41, 25, 75, 1388, 281656683, 93381, 100952573481381,
    62581, 103732423448924, 15448063673343192157935⟩
  | 1 => ⟨335367559, 134217728, 39, 29, 96, 1869, 146427284, 104094, 112774139893807,
    200119, 166647998623205, 9281075995008040757831⟩
  | 2 => ⟨227022110, 67108864, 38, 33, 127, 2257, 77471782, 120127, 130537037390704,
    595792, 249298135072223, 5128028412143053784809⟩
/-- Nonincreasing total-degree cap for each exponent of the top jet. -/
def cap : Fin 3 → ℕ → ℕ
  | 0, b => if b < 9 then 75 else 74
  | 1, b => if b < 9 then 96 else if b < 12 then 95 else 94
  | 2, b => if b < 3 then 127 else if b < 10 then 126 else
      if b < 13 then 125 else if b < 14 then 124 else 123
private theorem cap_antitone (i : Fin 3) : Antitone (cap i) := by
  intro a b hab
  fin_cases i <;> dsimp [cap] <;> split_ifs <;> omega
private theorem cap_le (i : Fin 3) (b : ℕ) : cap i b ≤ (profile i).v :=
  (cap_antitone i (Nat.zero_le b)).trans (by fin_cases i <;> decide)
private theorem slots_eq {D L W H : ℕ} {C : ℕ → ℕ}
    (hb : W / 2 + 1 ≤ 2 ^ 8) (ht : ∀ b < W / 2 + 1, C b + 1 ≤ 2 ^ 8) :
    ClassCapColumnSlots.budget D L W H C = SecondOrderPrimeFieldCuts.balanced
      (fun b => SecondOrderPrimeFieldCuts.balanced (fun t =>
        let q := ClassCapColumnSlots.width W t b
        (q * (L - D * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (C b + 1) 8) 0 (W / 2 + 1) 8 := by
  rw [ClassCapColumnSlots.budget, ← balanced_cost _ _ hb]
  refine sum_congr rfl fun b h => balanced_cost _ _ (ht b (mem_range.mp h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the exact-location class-cap source count.
theorem counts (i : Fin 3) : let c := profile i
    length30 * GradedColumnCertificate.rowSlots c.m c.W c.v c.H <
      ClassCapColumnSlots.budget (c.k - 1) (c.m * c.A) c.W c.H (cap i) := by
  dsimp only
  rw [rows_eq (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have := cap_le i b
      have : (profile i).v + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel
private theorem units (i : Fin 3) : let c := profile i
    coeffThree length30 c.k c.L c.A c.H ≤ c.C₃ ∧
    coeffTwo length30 c.k c.L c.A c.H ≤ c.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val length30 c.k c.L c.A c.H ≤ c.B := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [profile, coeffThree, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · fin_cases i <;> norm_num [profile, coeffTwo, SharpMixedChain.factor,
      dimensionSensitiveIncidenceProduct, length30]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals fin_cases i <;> norm_num [profile, stageUnit,
      dimensionSensitiveIncidenceProduct, length30]
set_option maxRecDepth 10000 in
private theorem payment (i : Fin 3) : let c := profile i
    c.H + ClassCapMixedChain.cost c.k c.C₃ c.C₂ c.B c.v (c.W / 2) 0 (cap i) ≤
      BlsScalarSubgroup.P / 2 ^ 128 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by fin_cases i <;> decide),
    balanced_cost _ _ (by fin_cases i <;> decide)]
  fin_cases i <;> decide
set_option maxHeartbeats 2000000 in
-- Specialization of the chain estimate unfolds all three sets of production constants.
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 3) (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    let c := profile i
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < c.k →
      c.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) c.k z P := by
  let c := profile i
  have hd : 0 < c.k - 1 := by fin_cases i <;> decide
  have hcap (b : ℕ) (_ : b ≤ c.W / 2) : (c.k - 1) * cap i b ≤ c.m * c.A :=
    (Nat.mul_le_mul_left _ (cap_le i b)).trans (by fin_cases i <;> decide)
  obtain ⟨cert, he, hsupp⟩ := ClassCapColumnSlots.certificate (H := c.H)
    (m := c.m) (A := c.A) (W := c.W) (ν := c.v) (cap i)
    (by fin_cases i <;> decide) (show c.k ≤ c.k - 1 + 1 by omega)
    (cap_antitone i) (by fin_cases i <;> decide) hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by fin_cases i <;> decide) (counts i)
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := c.L)
    (k := c.k) (A := c.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) hchar
  intro stages term chain
  have hsum := ClassCapMixedChain.chain_bound chain (by fin_cases i <;> decide : 0 < c.k)
    (le_refl c.H)
    (units i).1 (units i).2.1 (units i).2.2
    (cap i) c.v (c.W / 2) 0 cert.jetTotalDegree_le he hsupp
  apply (add_le_add le_rfl hsum).trans
  exact_mod_cast payment i
#print axioms counts
#print axioms recover
open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal
/-- Closed safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![332964309, 575795696, 738374265, 846719714]
theorem gain (j : Fin 4) :
    safe j = TruncatedColumnMca.safe j + ![0, 1235721, 726677, 384742] j := by
  fin_cases j <;> decide
variable {p : ℕ} [Fact p.Prime]
/-- Safety on all injective prime-field grids, without the smoothness assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  by_cases hj : j = 0
  · subst j
    exact ExactHalfSlots.safety hlo D
  · let c := profile (stratIndex j)
    have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have ha : c.A + safe j = 2 ^ 30 := by
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have hchar : ringChar (ZMod p) = 0 ∨ max (c.k - 1) c.v < ringChar (ZMod p) := by
      right
      rw [ZMod.ringChar_zmod_n]
      exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
    have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
      (fun u w => recover (stratIndex j) D u w hchar)
    rw [epsMCA_eq_mcaError] at heps
    rw [hk]
    refine heps.trans ?_
    rw [ZMod.card, threshold_eq]
    exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
      (Nat.div_le_div_right hlo)
/-- The improved closed safe counts hold at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (safe j)) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D j
/-- Bounds on the operational scalar answer for every supplied smooth domain. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ SponsorPaddedDeepMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have fail := SponsorPaddedDeepMca.production D (by rwa [ZMod.card]) j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  obtain ⟨e, he, hle⟩ :=
    mca_le_of_fail D (by rw [Fintype.card_fin]; fin_cases j <;> decide) fail
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hle⟩
#print axioms safety
#print axioms all_width
#print axioms production
end ProximityGap.ClassCapColumnMca
