/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionShapedIndex
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget
import ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # Region-priced pinned MCA safety on the `ShapedCubicMca` profiles, shaped stage indices

Lane 27's shifted pinned chain (`S16L27PinnedShiftedShaped`) with every second-order stage
charged by `S16L30Region.stageCharge`: the least of the bidegree price and the index-capped
region price, where a top-jet stage at counter `z` has jet degree at most `cap z - z`, height at
most `H - z` and index at most `max_{z ≤ b ≤ top} (shape b + 2b) - 2z` (`ShapeStays`). Every numeric hypothesis is decided by the kernel. This
formalises steps 1b and 1c of the written MCA chain for second-order stages on top of the Lean
interpolation profiles; it does not formalise any written floor.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30RegionShapedExact

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ShapedCubicMca (profile top shape cap cut parent topCut)
open private cap_antitone cap_le from ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price)
open S16L30Region (pcostShaped)

/-- Agreement thresholds, in sponsor rate order. -/
def A : Fin 4 → ℕ := ![737781971, 495694133, 333056756, 224420996]

/-- Certificate heights. -/
def H : Fin 4 → ℕ := ![107813, 95809, 97742, 102577]

/-- Integer prices `⌈k n / A⌉`. -/
def Rc : Fin 4 → ℕ := ![781342965, 581468202, 432704594, 321082231]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the class-cap source count at the new thresholds.
theorem counts (i : Fin 4) : let c := profile i
    length30 * CubicParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v (H i) (cut i) (parent i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * A i) (top i) (H i) (shape i) (cap i) := by
  dsimp only
  unfold cut
  rw [CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut i) (parent i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have := cap_le i b
      have : (profile i).v + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel

theorem price_le (i : Fin 4) : price length30 (A i) (profile i).k ≤ Rc i := by
  have hA : (0 : ℚ) < A i := by fin_cases i <;> norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : (profile i).k * length30 ≤ Rc i * A i := by fin_cases i <;> decide
  exact_mod_cast h

theorem escape (i : Fin 4) :
    (((length30 - (profile i).k) / max 1 (2 * (H i - top i)) + 2 : ℕ) : ℚ) ≤
      price length30 (A i) (profile i).k := by
  have hA : (0 : ℚ) < A i := by fin_cases i <;> norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - (profile i).k) / max 1 (2 * (H i - top i)) + 2) * A i ≤
      (profile i).k * length30 := by
    fin_cases i <;> decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- The kernel evaluates the region-aware charge at the chosen constants.
theorem payment (i : Fin 4) :
    H i + pcostShaped (Rc i) (H i) (shape i) (top i) (profile i).v (top i) 0 (cap i) ≤
      BlsScalarSubgroup.P / 2 ^ 128 := by
  fin_cases i <;> decide +kernel

#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment

theorem facts (i : Fin 4) : let c := profile i
    0 < c.k ∧ c.k ≤ A i ∧ A i ≤ length30 ∧ 2 ≤ c.k - 1 ∧ cap i 0 ≤ c.v ∧ 0 < c.m * A i ∧
      (∀ b ≤ top i, (c.k - 1) * cap i b ≤ c.m * A i) ∧ (∀ b ≤ top i, shape i b + 2 * b ≤ c.W) ∧
      top i ≤ H i := by
  dsimp only
  refine ⟨by fin_cases i <;> decide, by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide, by fin_cases i <;> decide, ?_, ?_,
    by fin_cases i <;> decide⟩
  · intro b _
    exact (Nat.mul_le_mul_left _ (cap_le i b)).trans (by fin_cases i <;> decide)
  · have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ (profile i).W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars, with region-aware pinned stage
prices. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (i : Fin 4) (dom : Fin length30 ↪ F)
    (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max ((profile i).k - 1) (profile i).v < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (profile i).k →
      A i ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (profile i).k z P := by
  obtain ⟨hk, hkA, hAn, hD, hν, hbud, hcap, hshape, htop⟩ := facts i
  obtain ⟨cert, he, hsupp, hheight, hidx⟩ := S16L30Region.certificate_with_shape (H := H i)
    (m := (profile i).m) (A := A i) (W := (profile i).W) (ν := (profile i).v) (e := top i)
    (shape i) (cap i) (cut i) (parent i) hD (show (profile i).k ≤ (profile i).k - 1 + 1 by omega)
    hshape (cap_antitone i) hν hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) hbud (counts i)
  apply S16L30Region.line_of_stage_budget_region (k := (profile i).k) (A := A i)
    (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert hk hkA hAn hchar (H i - top i) (escape i)
  intro stages term chain
  have hsum := S16L30Region.chain_bound_shaped (H := H i) (f := shape i) (T := top i)
    (h₀ := H i - top i) (E := top i) chain (price_le i) (by omega)
    (cap i) (profile i).v (top i) 0 cert.jetTotalDegree_le he hsupp
    (show ShiftedJetHeight.Stays cert.Q (H i) 0 from hheight) hidx le_rfl
  have hp : ((H i + pcostShaped (Rc i) (H i) (shape i) (top i) (profile i).v (top i) 0
      (cap i) : ℕ) : ℚ) ≤ ((BlsScalarSubgroup.P / 2 ^ 128 : ℕ) : ℚ) := Nat.cast_le.mpr (payment i)
  rw [Nat.cast_add] at hp
  refine (add_le_add le_rfl ?_).trans hp
  convert hsum

#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error counts, in sponsor rate order. -/
def safe : Fin 4 → ℕ := ![335959853, 578047691, 740685068, 849320828]

variable {p : ℕ} [Fact p.Prime]

/-- Safety on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (safe j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let c := profile j
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = c.k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have ha : A j + safe j = 2 ^ 30 := by fin_cases j <;> decide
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

#print axioms safety

end ProximityGap.S16L30RegionShapedExact
