/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # A note-scale triangular profile at sixteenth rate, with one cubic top charge (step 1d)

One interpolation profile with multiplicity `m = 121`, index cap `W = 112`, first-jet layers
`b ≤ 43` of the full index triangle (`shape b = 112 - 2b`) and constant jet cap `399`. Every
block of the graded row count is charged the smaller of its row and column counts
(`CubicSupportBudget.defaultCut`, no parents), as in section 1 of the sponsor's interpolation
note. The kernel evaluates the row count in 40 chunks of grades, each a separate
declaration so that no single kernel check holds the whole evaluation.

The safety chain is `S16L30Region.line_onecubic`: all top stages of the separant chain together
pay the region degree once at the cubic power of the price and once per later top stage at the
square (`S16L30Region.top_card_le`), lower stages pay lane 27's charge, and the kernel decides the
integer charge `S16L30Region.pcostOne` at the chosen constants.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30OneCubicSixteenth

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

/-- Agreement threshold. -/
def A : ℕ := 221667569

/-- Certificate height. -/
def H : ℕ := 22039

/-- Integer price `⌈k n / A⌉`. -/
def Rc : ℕ := 325070530

/-- First-jet layers of the full index triangle. -/
def shape (b : ℕ) : ℕ := 112 - 2 * b

/-- Constant jet cap. -/
def cap (_ : ℕ) : ℕ := 399

/-- The smaller trivial cover in every block. -/
def cut (t z : ℕ) : ℕ × ℕ := (0, CubicSupportBudget.defaultCut 121 112 43 shape t z)

/-- No Taylor parents. -/
def parent (_ _ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := none

/-- Scalar equations of one grade at height `H`. -/
def grade (t : ℕ) : ℕ :=
  balanced (fun z => CubicSupportBudget.block 121 112 43 shape t z
    (CubicSupportBudget.defaultCut 121 112 43 shape t z) none) 0 233 8 * (H + 1 - t)

theorem rows_eq_sum :
    CubicParentCertificate.rowSlots 121 112 43 shape 399 H cut parent =
      ∑ t ∈ range 400, grade t := by
  unfold CubicParentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => CubicSupportBudget.block_eq 121 112 43 shape t z _ none

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 553806704 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 3067141704 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 7218373704 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 12345102704 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 17718634886 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 22048288369 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 24951863489 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 26381407277 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 25796229692 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 23736042870 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 20747817818 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 17198959500 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 13755428825 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 10739955708 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 8151411880 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 5976522901 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 4193615285 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 2777490054 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 1699999158 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 927824044 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 10 8 = 423230185 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : balanced grade 210 10 8 = 139843125 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : balanced grade 220 10 8 = 22253939 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : balanced grade 230 10 8 = 239905 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : balanced grade 240 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk25 : balanced grade 250 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk26 : balanced grade 260 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk27 : balanced grade 270 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk28 : balanced grade 280 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk29 : balanced grade 290 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk30 : balanced grade 300 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk31 : balanced grade 310 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : balanced grade 320 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : balanced grade 330 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : balanced grade 340 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : balanced grade 350 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : balanced grade 360 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : balanced grade 370 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : balanced grade 380 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : balanced grade 390 10 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 400, grade t = 250571483726 := by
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
  have h20 := chunk_step (c := 210) rfl (by norm_num) h19 chunk20
  have h21 := chunk_step (c := 220) rfl (by norm_num) h20 chunk21
  have h22 := chunk_step (c := 230) rfl (by norm_num) h21 chunk22
  have h23 := chunk_step (c := 240) rfl (by norm_num) h22 chunk23
  have h24 := chunk_step (c := 250) rfl (by norm_num) h23 chunk24
  have h25 := chunk_step (c := 260) rfl (by norm_num) h24 chunk25
  have h26 := chunk_step (c := 270) rfl (by norm_num) h25 chunk26
  have h27 := chunk_step (c := 280) rfl (by norm_num) h26 chunk27
  have h28 := chunk_step (c := 290) rfl (by norm_num) h27 chunk28
  have h29 := chunk_step (c := 300) rfl (by norm_num) h28 chunk29
  have h30 := chunk_step (c := 310) rfl (by norm_num) h29 chunk30
  have h31 := chunk_step (c := 320) rfl (by norm_num) h30 chunk31
  have h32 := chunk_step (c := 330) rfl (by norm_num) h31 chunk32
  have h33 := chunk_step (c := 340) rfl (by norm_num) h32 chunk33
  have h34 := chunk_step (c := 350) rfl (by norm_num) h33 chunk34
  have h35 := chunk_step (c := 360) rfl (by norm_num) h34 chunk35
  have h36 := chunk_step (c := 370) rfl (by norm_num) h35 chunk36
  have h37 := chunk_step (c := 380) rfl (by norm_num) h36 chunk37
  have h38 := chunk_step (c := 390) rfl (by norm_num) h37 chunk38
  have h39 := chunk_step (c := 400) rfl (by norm_num) h38 chunk39
  rw [h39]

/-- The class-cap source count with a depth-nine evaluator in the jet degree (`399 + 1 > 2⁸`). -/
theorem slots9 :
    PositiveJetSlots.budget (2 ^ 26 - 1) (121 * A) 43 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width shape t b
        (q * (121 * A - (2 ^ 26 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (43 + 1) 8 := by
  rw [PositiveJetSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Compare the graded row count with the class-cap source count.
theorem counts :
    length30 * CubicParentCertificate.rowSlots 121 112 43 shape 399 H cut parent <
      PositiveJetSlots.budget (2 ^ 26 - 1) (121 * A) 43 H shape cap := by
  rw [rows_eq_sum, rows_total, slots9]
  decide +kernel

theorem price_le : price length30 A (2 ^ 26) ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 2 ^ 26 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 2 ^ 26) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤
      price length30 A (2 ^ 26) := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 2 ^ 26) / max 1 (2 * H) + 2) * A ≤ 2 ^ 26 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The kernel evaluates the one-cubic charge at the chosen constants.
theorem payment : pcostOne Rc H 112 399 43 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  decide +kernel

theorem region_ok : S16L30Region.RegionOK 399 112 := by decide

#print axioms rows_eq_sum
#print axioms rows_total
#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment
#print axioms region_ok

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at sixteenth rate, with one cubic
top charge. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 26 - 1) 399 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 26 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 26) z P := by
  have hshape : ∀ b ≤ 43, shape b + 2 * b ≤ 112 := fun b hb => by unfold shape; omega
  have hcap : ∀ b ≤ 43, (2 ^ 26 - 1) * cap b ≤ 121 * A := fun _ _ =>
    show (2 ^ 26 - 1) * 399 ≤ 121 * A by decide
  obtain ⟨cert, he, -, -, hidx⟩ := S16L30Region.certificate_with_index (H := H)
    (m := 121) (A := A) (W := 112) (ν := 399) (e := 43)
    shape cap cut parent (by norm_num) (show 2 ^ 26 ≤ 2 ^ 26 - 1 + 1 by norm_num)
    hshape (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 2 ^ 26) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at sixteenth rate. -/
def safe : ℕ := 852074255

variable {p : ℕ} [Fact p.Prime]

/-- Safety at sixteenth rate on all injective prime-field grids, with one cubic top charge. -/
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
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 26 - 1) 399 < ringChar (ZMod p) := by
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

end ProximityGap.S16L30OneCubicSixteenth
