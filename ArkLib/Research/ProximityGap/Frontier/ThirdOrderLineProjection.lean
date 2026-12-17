/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdGradedProduction
import ArkLib.Research.ProximityGap.Frontier.FieldSizeProjection

/-! # An unconditional third-order line estimate and full list comparison

The order-three degree charge is too large for 128 bits at BLS. It still
proves a 77-bit bound and gives the strict inequality needed for projection.
The projection compares full list sizes independently of their magnitude.
-/

set_option autoImplicit false

namespace ProximityGap.ThirdOrderLineProjection
open Code CoreDefinitions ProximityPrize ReedSolomon ReedSolomon.HiddenDerivative
open PolynomialDifferential Polynomial Finset ThirdGradedProduction SponsorRegimeBracket
open scoped NNReal ENNReal

private abbrev L : ℕ := 550136790
private abbrev stage : ℕ := 1205824699645272682448878564178740209957830426713116

/-- Common upper bound on the number of exceptional fold scalars. -/
def exceptional : ℕ := H + v * stage

set_option maxRecDepth 10000 in
private theorem stage_bound (s : Fin 4) :
    regularPowerBatchedAgreementSharpBound s.val n 1 k k L A v H ≤ stage := by
  fin_cases s <;> norm_num [regularPowerBatchedAgreementSharpBound,
    regularPowerBatchedInitialMixedDegree, regularPowerBatchedCutJetDegree,
    regularPowerBatchedCutChallengeDegree, dimensionSensitiveIncidenceProduct,
    n, k, L, A, v, H, stage]

/-- The BLS prime pays 77 bits with this uniform charge. Its failure to pay
78 bits is a limitation of the charge, with no implication of unsafety. -/
theorem accounting :
    exceptional = 176050406148209811637536270370096070653843242300121251 ∧
    exceptional * 2 ^ 77 ≤ BlsScalarSubgroup.P ∧
    BlsScalarSubgroup.P < exceptional * 2 ^ 78 := by decide

variable {F : Type} [Field F]

open Classical in
/-- For every received line there is one set that covers all failures of
exact correlated recovery, including every possible decoded polynomial. -/
theorem recover (D : Fin n ↪ F) (u w : Fin n → F)
    (hp : ringChar F = 0 ∨ k ≤ ringChar F) :
    ∃ E : Finset F, E.card ≤ exceptional ∧
      ∀ z ∉ E, ∀ P : F[X], P.degree < k →
      A ≤ (polynomialAgreementSet D (fun i => u i + z * w i) P).card →
      HasExactCorrelatedPair D u w (RingHom.id F) k z P := by
  obtain ⟨cert, _, _⟩ := ThirdGradedProduction.certificate D
    (fun i => powerBatchedCoordinate (ℓ := 1) fun j => (![u, w] : Fin 2 → Fin n → F) j i)
    (fun _ => powerBatchedCoordinate_natDegree_le _)
  exact SecondOrderSharpProduction.sharp_line_of_certificate D u w cert (by decide)
    (by decide) (by decide) le_rfl
    (hp.imp_right fun h => lt_of_lt_of_le (by decide) h) stage_bound

variable [Fintype F]

/-- Normalized scalar MCA at 344,548,885 errors, for any injective grid. -/
theorem line_error (D : Fin n ↪ F) (hp : k ≤ ringChar F) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (Fin n → F))
      (gridPt (ι := Fin n) 344548885) ≤ (exceptional : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  exact SecondOrderPrimeFieldCuts.eps_of_exact D _
    (grid_threshold (by decide : A + 344548885 = 2 ^ 30)) (fun u w => recover D u w (Or.inr hp))

/-- In particular every prime field of order at least the BLS prime satisfies
the stated 77-bit bound. This does not certify the 128-bit cutoff. -/
theorem bits77 (D : Fin n ↪ F) (hp : k ≤ ringChar F)
    (hq : BlsScalarSubgroup.P ≤ Fintype.card F) :
    epsMCA (F := F) (ReedSolomon.code D k : Set (Fin n → F))
      (gridPt (ι := Fin n) 344548885) ≤ 1 / ((2 ^ 77 : ℕ) : ℝ≥0∞) := by
  exact (line_error D hp).trans
    ((BoundarySecurityBudget.count_ratio_le_iff Fintype.card_pos (by decide)).mpr
      ((Nat.le_div_iff_mul_le (by decide)).mpr (accounting.2.1.trans hq)))

/-- A single common line budget suffices for separation at 440,709,899 errors.
No upper bound on either list size is required. -/
theorem lambda_eq {κ : Type} [Finite κ] [Nonempty κ] (D : Fin n ↪ F)
    (hp : k ≤ ringChar F) (hq : exceptional < Fintype.card F)
    {δ : ℝ} (hδ : δ * (2 ^ 30 : ℝ) < 440709900) :
    let C := (ReedSolomon.code D k : Set (Fin n → F))
    Lambda (interleavedCodeSet (κ := κ) C) δ = Lambda C δ := by
  classical
  let _ := Fintype.ofFinite κ
  let _ : NeZero k := ⟨by decide⟩
  apply McaListProjection.rs_lambda_eq D (k := k) (E := 440709899) (L := 344548885)
    (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; decide)
    (by rw [Fintype.card_fin]; decide)
    ((line_error D hp).trans_lt (FieldSizeProjection.ratio_lt_one hq))
  norm_num [Fintype.card_fin, n] at hδ ⊢
  exact hδ

/-- The generator comparison uses the full third-order line radius. -/
theorem generator_eq {S ℓ κ : Type} [SampleableType S] [Fintype ℓ] [Nonempty κ]
    (D : Fin n ↪ F) (hp : k ≤ ringChar F) (hq : exceptional < Fintype.card F)
    (G : Generator S ℓ F) {δ : ℝ} (hδ : δ ≤ (gridPt (ι := Fin n) 344548885 : ℝ)) :
    let C := ReedSolomon.code D k
    mcaError G (C^⋈κ) δ = mcaError G C δ := by
  classical
  let : SampleableType F := SampleableType.ofFintype _
  apply OperationalGeneratorLossless.mcaError_interleaved_eq_of_line_lt_one
  have hline := (line_error D hp).trans_lt (FieldSizeProjection.ratio_lt_one hq)
  rw [epsMCA_eq_mcaError] at hline
  exact (mcaError_mono _ _ hδ).trans_lt hline

#print axioms accounting
#print axioms recover
#print axioms line_error
#print axioms bits77
#print axioms lambda_eq
#print axioms generator_eq

end ProximityGap.ThirdOrderLineProjection
