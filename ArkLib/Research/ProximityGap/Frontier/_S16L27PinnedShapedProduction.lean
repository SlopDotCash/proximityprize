/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedShapedConstants
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaProduction

/-! # Pinned MCA safety on the shaped cubic profiles

The `ShapedCubicMca` support profiles are interpolated at the thresholds and heights of
`_S16L27PinnedShapedConstants`, and every regular stage is charged with the pinned price of
`_S16L27PinnedMcaStage`. `production` combines these safe counts with those of
`S16L27PinnedMcaProduction`, taking the larger one at each rate. This formalises the shortened-cut step of the written MCA chain on top
of the Lean interpolation profiles; it does not formalise any written floor.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedShapedProduction

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ShapedCubicMca (profile top shape cap cut parent topCut)
open private cap_antitone from ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price pcost)

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars, with pinned stage prices.
The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (profile i).k →
      A i ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (profile i).k z P := by
  obtain ⟨hk, hkA, hAn, hD, hν, hbud, hcap, hshape⟩ := facts i
  obtain ⟨cert, he, hsupp⟩ := CubicParentSlots.certificate (H := H i)
    (m := (profile i).m) (A := A i) (W := (profile i).W) (ν := (profile i).v) (e := top i)
    (shape i) (cap i) (cut i) (parent i) hD (show (profile i).k ≤ (profile i).k - 1 + 1 by omega)
    hshape (cap_antitone i) hν hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hbud (counts i)
  apply S16L27PinnedMca.line_of_stage_budget (k := (profile i).k) (A := A i)
    (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert hk hkA hAn hchar (escape i)
  intro stages term chain
  have hsum := S16L27PinnedMca.chain_bound (h := H i) chain (price_le i)
    (cap i) (profile i).v (top i) 0 cert.jetTotalDegree_le he hsupp
  have hp : ((H i + pcost (Rc i) (H i) (profile i).v (top i) 0 (cap i) : ℕ) : ℚ) ≤
      ((BlsScalarSubgroup.P / 2 ^ 128 : ℕ) : ℚ) := Nat.cast_le.mpr (payment i)
  rw [Nat.cast_add] at hp
  refine (add_le_add le_rfl ?_).trans hp
  convert hsum

#print axioms counts
#print axioms payment
#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts on the shaped profiles, in sponsor rate order. -/
def shapedSafe : Fin 4 → ℕ := ![335774477, 577775952, 740334099, 848899131]

/-- The larger of the two pinned safe counts at each rate. -/
def safe : Fin 4 → ℕ := ![335774477, 577781692, 740334099, 848899131]

/-- Gains over `S16L27PinnedMcaProduction.safe`. -/
theorem gain (j : Fin 4) :
    safe j = S16L27PinnedMcaProduction.safe j + ![0, 0, 12378, 16088] j := by
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Safety on the shaped profiles on all injective prime-field grids. -/
theorem shapedSafety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (shapedSafe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let c := profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : A j + shapedSafe j = 2 ^ 30 := by fin_cases j <;> decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (c.k - 1) c.v < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by fin_cases j <;> decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover j D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- Safety at the larger pinned safe count, on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  fin_cases j
  · exact S16L27PinnedMcaProduction.safety hlo D 0
  · exact S16L27PinnedMcaProduction.safety hlo D 1
  · exact shapedSafety hlo D 2
  · exact shapedSafety hlo D 3

/-- The pinned safe counts hold at every positive interleaving width. -/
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

/-- Pinned lower endpoints with the previously proved failure bounds. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      safe j + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling j := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D j
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
    (safety hlo D j) he, hu⟩

#print axioms gain
#print axioms shapedSafety
#print axioms safety
#print axioms all_width
#print axioms production

end ProximityGap.S16L27PinnedShapedProduction
