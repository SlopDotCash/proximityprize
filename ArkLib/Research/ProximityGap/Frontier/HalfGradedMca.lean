/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ClassCapColumnMca
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-!
# Half-rate operational MCA with graded scalar rows

At length 2^30 this proves safety through 334067928 errors over every
injective prime-field grid with p at least the BLS scalar prime. The
smooth-domain operational answer is bracketed in the BLS-to-256 regime.
The interpolation and geometric estimates are existing proved APIs;
the numerical profile and their half-rate assembly are new.
-/
set_option autoImplicit false
namespace ProximityGap.HalfGradedMca
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderOriginBlocks SecondOrderBlockCounts
open StratifiedSecondOrderProduction SharpMixedChain
open private balanced_cost rows_eq from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.ClassCapColumnMca

abbrev n : ℕ := 1073741824
abbrev k : ℕ := 536870912

def profile : ColumnBudgetMca.Profile :=
  ⟨739673896, k, 42, 17, 57, 1357, 546290274, 56110, 60430620324435,
    25938, 85265108669836, 33921318956233571261591⟩

def cap (_ : ℕ) : ℕ := 57

def safe : ℕ := 334067928

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel sums every displacement block for all 58 grades.
/-- Exact source slots exceed the graded scalar row bound by 170047785. -/
theorem counts :
    n * GradedColumnCertificate.rowSlots profile.m profile.W profile.v profile.H + 170047785 =
      ClassCapColumnSlots.budget (profile.k - 1) (profile.m * profile.A)
        profile.W profile.H cap := by
  rw [rows_eq (by decide) (by decide), slots_eq (by decide) (by intro b _; dsimp [cap]; decide)]
  decide +kernel

private theorem units :
    coeffThree n k profile.L profile.A profile.H ≤ profile.C₃ ∧
    coeffTwo n k profile.L profile.A profile.H ≤ profile.C₂ ∧
    ∀ j : Fin 3, j.val < 2 → stageUnit j.val n k profile.L profile.A profile.H ≤ profile.B := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [profile, coeffThree, SharpMixedChain.factor, dimensionSensitiveIncidenceProduct]
  · norm_num [profile, coeffTwo, SharpMixedChain.factor, dimensionSensitiveIncidenceProduct]
  · intro j hj
    fin_cases j <;> norm_num at hj
    all_goals norm_num [profile, stageUnit, dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 10000 in
/-- The complete exceptional-scalar charge includes the primitive height exception. -/
theorem payment :
    profile.H + ClassCapMixedChain.cost k profile.C₃ profile.C₂ profile.B
      profile.v (profile.W / 2) 0 cap = 154004538116636977346293002320919134560 := by
  dsimp only [ClassCapMixedChain.cost]
  rw [balanced_cost _ _ (by decide), balanced_cost _ _ (by decide)]
  decide

set_option maxHeartbeats 2000000 in
-- The exact chain bound unfolds the concrete cap and height profile.
open Classical in
/-- Exact correlated agreement away from the proved BLS scalar budget. -/
theorem recover {F : Type} [Field F] (dom : Fin n ↪ F) (u w : Fin n → F)
    (hchar : ringChar F = 0 ∨ k - 1 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < k →
      profile.A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) k z P := by
  obtain ⟨cert, he, hsupp⟩ := ClassCapColumnSlots.certificate (H := profile.H)
    (m := profile.m) (A := profile.A) (W := profile.W) (ν := profile.v) cap
    (by decide) (show k ≤ k - 1 + 1 by decide)
    (show Antitone cap from fun _ _ _ => le_refl _) (by decide)
    (by intro b _; dsimp [cap]; decide) dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin n → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide)
    (by
      have h := counts
      change n * _ + 170047785 = ClassCapColumnSlots.budget (k - 1) _ _ _ _ at h
      omega)
  apply SecondOrderSharpProduction.sharp_line_of_stage_budget (L := profile.L)
    (k := k) (A := profile.A) (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert
    (by decide) (by decide) (by decide) (by simpa [profile, k] using hchar)
  intro stages term chain
  have hsum := ClassCapMixedChain.chain_bound chain (by decide : 0 < k)
    (le_refl profile.H) units.1 units.2.1 units.2.2
    cap profile.v (profile.W / 2) 0 cert.jetTotalDegree_le he hsupp
  apply (add_le_add le_rfl hsum).trans
  have paid : profile.H + ClassCapMixedChain.cost k profile.C₃ profile.C₂ profile.B
      profile.v (profile.W / 2) 0 cap ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
    rw [payment]
    decide
  exact_mod_cast paid

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal
variable {p : ℕ} [Fact p.Prime]

/-- Safety on arbitrary distinct evaluation points, with no upper field-size assumption. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hchar : ringChar (ZMod p) = 0 ∨ k - 1 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _
    (grid_threshold (show profile.A + safe = 2 ^ 30 by decide))
    (fun u w => recover D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- The same closed safe radius at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p) ((ReedSolomon.code D k : Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- The operational answer exists and lies in the stated interval. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e ∧
      334067929 ≤ e.val ∧ e.val ≤ 520093680 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have fail := McaPoleFailure.production_all D (by simp) (by rwa [ZMod.card]) 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = k := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  rw [hk] at fail
  obtain ⟨e, he, hle⟩ := mca_le_of_fail D (by rw [Fintype.card_fin]; decide) fail
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; decide) (safety hlo D) he, hle⟩

/-- Gain over the earlier exact-degree-slot half-rate result. -/
theorem gain : safe = 332964310 + 1103618 := by decide

#print axioms counts
#print axioms payment
#print axioms recover
#print axioms safety
#print axioms all_width
#print axioms production
#print axioms gain
end ProximityGap.HalfGradedMca
