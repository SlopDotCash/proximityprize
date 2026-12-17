/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionChain
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # A large triangular profile at sixteenth rate, with region-priced pinned stages

One interpolation profile with multiplicity `m = 74`, index cap `W = 67`, first-jet layers
`b ≤ 26` of the full index triangle (`shape b = 67 - 2b`) and constant jet cap `245`. Every
block of the graded row count is charged the smaller of its row and column counts
(`CubicSupportBudget.defaultCut`, no parents), as in section 1 of the sponsor's interpolation
note. The kernel evaluates the row count in 15 chunks of grades, each a separate
declaration so that no single kernel check holds the whole evaluation.

The safety chain is lane 30's region-priced shifted pinned chain
(`S16L30Region.chain_bound_region`), which charges every top stage at the cubic power of the
price. This formalises steps 1b and 1c on a larger profile; it does not formalise the written
single-equation floor of section 5, which charges one stage at the cubic power (step 1d).
-/

set_option autoImplicit false

namespace ProximityGap.S16L30LargeSixteenth

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price)
open S16L30Region (pcostRegion)
open SecondOrderPrimeFieldCuts (balanced)

/-- Agreement threshold. -/
def A : ℕ := 223051060

/-- Certificate height. -/
def H : ℕ := 8922

/-- Integer price `⌈k n / A⌉`. -/
def Rc : ℕ := 323054256

/-- First-jet layers of the full index triangle. -/
def shape (b : ℕ) : ℕ := 67 - 2 * b

/-- Constant jet cap. -/
def cap (_ : ℕ) : ℕ := 245

/-- The smaller trivial cover in every block. -/
def cut (t z : ℕ) : ℕ × ℕ := (0, CubicSupportBudget.defaultCut 74 67 26 shape t z)

/-- No Taylor parents. -/
def parent (_ _ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := none

/-- Scalar equations of one grade at height `H`. -/
def grade (t : ℕ) : ℕ :=
  balanced (fun z => CubicSupportBudget.block 74 67 26 shape t z
    (CubicSupportBudget.defaultCut 74 67 26 shape t z) none) 0 141 8 * (H + 1 - t)

theorem rows_eq_sum :
    CubicParentCertificate.rowSlots 74 67 26 shape 245 H cut parent =
      ∑ t ∈ range 246, grade t := by
  unfold CubicParentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => CubicSupportBudget.block_eq 74 67 26 shape t z _ none

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 17 8 = 535366686 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 17 17 8 = 2568857882 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 34 17 8 = 4046867992 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 51 17 8 = 3576957082 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 68 17 8 = 2131862047 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 85 17 8 = 994911501 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 102 17 8 = 332983094 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 119 17 8 = 51627242 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 136 17 8 = 404162 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 153 17 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 170 17 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 187 17 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 204 17 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 221 17 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 238 8 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 246, grade t = 14239837688 := by
  have h0 := chunk_step (a := 0) (c := 17) (x := 0) rfl (by norm_num) (by simp) chunk0
  have h1 := chunk_step (c := 34) rfl (by norm_num) h0 chunk1
  have h2 := chunk_step (c := 51) rfl (by norm_num) h1 chunk2
  have h3 := chunk_step (c := 68) rfl (by norm_num) h2 chunk3
  have h4 := chunk_step (c := 85) rfl (by norm_num) h3 chunk4
  have h5 := chunk_step (c := 102) rfl (by norm_num) h4 chunk5
  have h6 := chunk_step (c := 119) rfl (by norm_num) h5 chunk6
  have h7 := chunk_step (c := 136) rfl (by norm_num) h6 chunk7
  have h8 := chunk_step (c := 153) rfl (by norm_num) h7 chunk8
  have h9 := chunk_step (c := 170) rfl (by norm_num) h8 chunk9
  have h10 := chunk_step (c := 187) rfl (by norm_num) h9 chunk10
  have h11 := chunk_step (c := 204) rfl (by norm_num) h10 chunk11
  have h12 := chunk_step (c := 221) rfl (by norm_num) h11 chunk12
  have h13 := chunk_step (c := 238) rfl (by norm_num) h12 chunk13
  have h14 := chunk_step (c := 246) rfl (by norm_num) h13 chunk14
  rw [h14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Compare the graded row count with the class-cap source count.
theorem counts :
    length30 * CubicParentCertificate.rowSlots 74 67 26 shape 245 H cut parent <
      PositiveJetSlots.budget (2 ^ 26 - 1) (74 * A) 26 H shape cap := by
  rw [rows_eq_sum, rows_total, slots_eq (by norm_num) (fun _ _ => by norm_num [cap])]
  decide +kernel

theorem price_le : price length30 A (2 ^ 26) ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 2 ^ 26 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 2 ^ 26) / max 1 (2 * (H - 26)) + 2 : ℕ) : ℚ) ≤
      price length30 A (2 ^ 26) := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 2 ^ 26) / max 1 (2 * (H - 26)) + 2) * A ≤ 2 ^ 26 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The kernel evaluates the region-aware charge at the chosen constants.
theorem payment : H + pcostRegion Rc H 67 245 26 0 cap ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  decide +kernel

#print axioms rows_eq_sum
#print axioms rows_total
#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at sixteenth rate, with
region-aware pinned stage prices. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 26 - 1) 245 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 26 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 26) z P := by
  have hshape : ∀ b ≤ 26, shape b + 2 * b ≤ 67 := fun b hb => by unfold shape; omega
  have hcap : ∀ b ≤ 26, (2 ^ 26 - 1) * cap b ≤ 74 * A := fun _ _ =>
    show (2 ^ 26 - 1) * 245 ≤ 74 * A by decide
  obtain ⟨cert, he, hsupp, hheight, hidx⟩ := S16L30Region.certificate_with_index (H := H)
    (m := 74) (A := A) (W := 67) (ν := 245) (e := 26)
    shape cap cut parent (by norm_num) (show 2 ^ 26 ≤ 2 ^ 26 - 1 + 1 by norm_num)
    hshape (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  apply S16L30Region.line_of_stage_budget_region (k := 2 ^ 26) (A := A)
    (cap := BlsScalarSubgroup.P / 2 ^ 128) dom u w cert (by norm_num) (by decide) (by decide)
    hchar (H - 26) escape
  intro stages term chain
  have hsum := S16L30Region.chain_bound_region (H := H) (W := 67)
    (h₀ := H - 26) (E := 26) chain price_le (by decide)
    cap 245 26 0 cert.jetTotalDegree_le he hsupp
    (show ShiftedJetHeight.Stays cert.Q H 0 from hheight) hidx le_rfl
  have hp : ((H + pcostRegion Rc H 67 245 26 0 cap : ℕ) : ℚ) ≤
      ((BlsScalarSubgroup.P / 2 ^ 128 : ℕ) : ℚ) := Nat.cast_le.mpr payment
  rw [Nat.cast_add] at hp
  refine (add_le_add le_rfl ?_).trans hp
  convert hsum

#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at sixteenth rate. -/
def safe : ℕ := 850690764

variable {p : ℕ} [Fact p.Prime]

/-- Safety at sixteenth rate on all injective prime-field grids. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 3))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = 2 ^ 26 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have ha : A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 26 - 1) 245 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ (grid_threshold ha)
    (fun u w => recover D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  rw [hk]
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

#print axioms safety

end ProximityGap.S16L30LargeSixteenth
