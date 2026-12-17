/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # Half-rate MCA safety with a tapered second-jet profile

This instance uses the indexed one-cubic chain with multiplicity 147, index 64, total jet
degree 200 and second-jet exponent at most 30. Three integer steps reduce the first-jet
exponents in the last eleven layers. In 299 high-grade blocks the cover combines low
second-jet columns with high first-jet rows. Each piece of the finite sum is checked in
the kernel, and the safety theorem only requires injectivity of the grid.
-/

set_option autoImplicit false

namespace ProximityGap.McaTaperHalf

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

/-- Agreement threshold. -/
def A : ℕ := 734149103

/-- Certificate height. -/
def H : ℕ := 9888

/-- Integer price `⌈k n / A⌉`. -/
def Rc : ℕ := 785209367

/-- Each layer keeps all first-jet exponents from zero up to this endpoint. -/
def shape (b : ℕ) : ℕ :=
  64 - 2 * b - (if b < 20 then 0 else if b < 25 then 1 else if b < 29 then 2 else 3)

/-- Constant jet cap. -/
def cap (_ : ℕ) : ℕ := 200

/-- Lower edge for selecting a mixed cover. -/
def gate (z : ℕ) : ℕ :=
  if z = 0 then 192 else if z = 1 then 188 else if z = 2 then 185 else
    if z = 3 then 184 else if z < 12 then 183 else if z < 19 then 184 else 185

/-- The alternative cover uses the first rows of the column triangle up to this cut. -/
def layerCut (t z : ℕ) : ℕ :=
  let s := t + 3 * z
  if s < 209 ∧ gate z ≤ t + 2 * z then
    (if s ≤ 187 then 213 else if s ≤ 190 then 211 else 209) - s
  else CubicSupportBudget.defaultCut 147 64 30 shape t z

/-- Combine the low second-jet columns with the complementary high first-jet rows. -/
def cut (t z : ℕ) : ℕ × ℕ := (0, layerCut t z)

/-- No Taylor parents. -/
def parent (_ _ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := none

/-- Scalar equations of one grade at height `H`. -/
def grade (t : ℕ) : ℕ :=
  balanced (fun z => CubicSupportBudget.block 147 64 30 shape t z
    (layerCut t z) none) 0 211 8 * (H + 1 - t)

theorem rows_eq_sum :
    CubicParentCertificate.rowSlots 147 64 30 shape 200 H cut parent =
      ∑ t ∈ range 201, grade t := by
  unfold CubicParentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => CubicSupportBudget.block_eq 147 64 30 shape t z _ none

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 304917789 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 1713851964 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 4111338639 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 6913927611 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 8692638272 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 9199149006 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 8624567908 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 7586500155 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 6534375141 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 5499765363 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 4514560111 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 3603706237 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 2784548615 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 2068907167 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 1462968765 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 967617333 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 581601818 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 303004698 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 126829347 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 36262185 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 1 8 = 1162680 := by decide +kernel

theorem rows_total : ∑ t ∈ range 201, grade t = 75632200804 := by
  have h0 := chunk_step (a := 0) (c := 10) (x := 0) rfl (by norm_num) (by simp) chunk0
  have h1 := chunk_step (c := 20) rfl (by norm_num) h0 chunk1
  have h2 := chunk_step (c := 30) rfl (by norm_num) h1 chunk2
  have h3 := chunk_step (c := 40) rfl (by norm_num) h2 chunk3
  have h4 := chunk_step (c := 50) rfl (by norm_num) h3 chunk4
  have h5 := chunk_step (c := 60) rfl (by norm_num) h4 chunk5
  have h6 := chunk_step (c := 70) rfl (by norm_num) h5 chunk6
  have h7 := chunk_step (c := 80) rfl (by norm_num) h6 chunk7
  have h8 := chunk_step (c := 90) rfl (by norm_num) h7 chunk8
  have h9 := chunk_step (c := 100) rfl (by norm_num) h8 chunk9
  have h10 := chunk_step (c := 110) rfl (by norm_num) h9 chunk10
  have h11 := chunk_step (c := 120) rfl (by norm_num) h10 chunk11
  have h12 := chunk_step (c := 130) rfl (by norm_num) h11 chunk12
  have h13 := chunk_step (c := 140) rfl (by norm_num) h12 chunk13
  have h14 := chunk_step (c := 150) rfl (by norm_num) h13 chunk14
  have h15 := chunk_step (c := 160) rfl (by norm_num) h14 chunk15
  have h16 := chunk_step (c := 170) rfl (by norm_num) h15 chunk16
  have h17 := chunk_step (c := 180) rfl (by norm_num) h16 chunk17
  have h18 := chunk_step (c := 190) rfl (by norm_num) h17 chunk18
  have h19 := chunk_step (c := 200) rfl (by norm_num) h18 chunk19
  have h20 := chunk_step (c := 201) rfl (by norm_num) h19 chunk20
  rw [h20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Compare the graded row count with the class-cap source count.
theorem counts :
    length30 * CubicParentCertificate.rowSlots 147 64 30 shape 200 H cut parent <
      PositiveJetSlots.budget (2 ^ 29 - 1) (147 * A) 30 H shape cap := by
  rw [rows_eq_sum, rows_total, slots_eq (by norm_num) (fun _ _ => by norm_num [cap])]
  decide +kernel

theorem price_le : price length30 A (2 ^ 29) ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 2 ^ 29 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 2 ^ 29) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤
      price length30 A (2 ^ 29) := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 2 ^ 29) / max 1 (2 * H) + 2) * A ≤ 2 ^ 29 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The kernel evaluates the one-cubic charge at the chosen constants.
theorem payment : pcostOne Rc H 64 200 30 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  decide +kernel

theorem region_ok : S16L30Region.RegionOK 200 64 := by decide

#print axioms rows_eq_sum
#print axioms rows_total
#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment
#print axioms region_ok

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at half rate, with one cubic
top charge. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 29 - 1) 200 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 29 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 29) z P := by
  have hshape : ∀ b ≤ 30, shape b + 2 * b ≤ 64 := fun b hb => by
    unfold shape
    exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by omega)
  have hcap : ∀ b ≤ 30, (2 ^ 29 - 1) * cap b ≤ 147 * A := fun _ _ =>
    show (2 ^ 29 - 1) * 200 ≤ 147 * A by decide
  obtain ⟨cert, he, -, -, hidx⟩ := S16L30Region.certificate_with_index (H := H)
    (m := 147) (A := A) (W := 64) (ν := 200) (e := 30)
    shape cap cut parent (by norm_num) (show 2 ^ 29 ≤ 2 ^ 29 - 1 + 1 by norm_num)
    hshape (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 2 ^ 29) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at half rate. -/
def safe : ℕ := 339592721

variable {p : ℕ} [Fact p.Prime]

/-- Safety at half rate on all injective prime-field grids, with one cubic top charge. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = 2 ^ 29 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have ha : A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 29 - 1) 200 < ringChar (ZMod p) := by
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

/-- Safety through 294,990 additional errors, at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- First failure lies strictly above the new half-rate safety threshold. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 0) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ CubicParentMca.ceiling 0 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D 0
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

#print axioms all_width
#print axioms production

end ProximityGap.McaTaperHalf
