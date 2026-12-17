/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.CubicSupportBudget
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # A note-scale triangular profile at eighth rate, with one cubic top charge (step 1d)

One interpolation profile with multiplicity `m = 131`, index cap `W = 100`, first-jet layers
`b ≤ 41` of the full index triangle (`shape b = 100 - 2b`) and constant jet cap `320`. Every
block of the graded row count is charged the smaller of its row and column counts
(`CubicSupportBudget.defaultCut`, no parents), as in section 1 of the sponsor's interpolation
note. The kernel evaluates the row count in 33 chunks of grades, each a separate
declaration so that no single kernel check holds the whole evaluation.

The safety chain is `S16L30Region.line_onecubic`: all top stages of the separant chain together
pay the region degree once at the cubic power of the price and once per later top stage at the
square (`S16L30Region.top_card_le`), lower stages pay lane 27's charge, and the kernel decides the
integer charge `S16L30Region.pcostOne` at the chosen constants.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30OneCubicEighth

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open private balanced_cost from ArkLib.Research.ProximityGap.Frontier.GradedColumnMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

/-- Agreement threshold. -/
def A : ℕ := 329308498

/-- Certificate height. -/
def H : ℕ := 14421

/-- Integer price `⌈k n / A⌉`. -/
def Rc : ℕ := 437629727

/-- First-jet layers of the full index triangle. -/
def shape (b : ℕ) : ℕ := 100 - 2 * b

/-- Constant jet cap. -/
def cap (_ : ℕ) : ℕ := 320

/-- The smaller trivial cover in every block. -/
def cut (t z : ℕ) : ℕ × ℕ := (0, CubicSupportBudget.defaultCut 131 100 41 shape t z)

/-- No Taylor parents. -/
def parent (_ _ : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) := none

/-- Scalar equations of one grade at height `H`. -/
def grade (t : ℕ) : ℕ :=
  balanced (fun z => CubicSupportBudget.block 131 100 41 shape t z
    (CubicSupportBudget.defaultCut 131 100 41 shape t z) none) 0 231 8 * (H + 1 - t)

theorem rows_eq_sum :
    CubicParentCertificate.rowSlots 131 100 41 shape 320 H cut parent =
      ∑ t ∈ range 321, grade t := by
  unfold CubicParentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => CubicSupportBudget.block_eq 131 100 41 shape t z _ none

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 394041824 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 2196424824 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 5212918824 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 9009363824 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 13009396910 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 16157597295 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 18060094582 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 18291154832 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 17197320516 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 15241867953 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 12807174439 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 10456420931 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 8357188041 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 6513155714 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 4924208407 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 3586962341 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 2493564779 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 1630655657 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 979942054 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 520193144 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 10 8 = 226270040 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : balanced grade 210 10 8 = 68088201 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : balanced grade 220 10 8 = 8235959 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : balanced grade 230 10 8 = 14192 := by decide +kernel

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
theorem chunk32 : balanced grade 320 1 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 321, grade t = 167342255283 := by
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
  have h32 := chunk_step (c := 321) rfl (by norm_num) h31 chunk32
  rw [h32]

/-- The class-cap source count with a depth-nine evaluator in the jet degree (`320 + 1 > 2⁸`). -/
theorem slots9 :
    PositiveJetSlots.budget (2 ^ 27 - 1) (131 * A) 41 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width shape t b
        (q * (131 * A - (2 ^ 27 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (41 + 1) 8 := by
  rw [PositiveJetSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Compare the graded row count with the class-cap source count.
theorem counts :
    length30 * CubicParentCertificate.rowSlots 131 100 41 shape 320 H cut parent <
      PositiveJetSlots.budget (2 ^ 27 - 1) (131 * A) 41 H shape cap := by
  rw [rows_eq_sum, rows_total, slots9]
  decide +kernel

theorem price_le : price length30 A (2 ^ 27) ≤ Rc := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : 2 ^ 27 * length30 ≤ Rc * A := by decide
  exact_mod_cast h

theorem escape :
    (((length30 - 2 ^ 27) / max 1 (2 * H) + 2 : ℕ) : ℚ) ≤
      price length30 A (2 ^ 27) := by
  have hA : (0 : ℚ) < A := by norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - 2 ^ 27) / max 1 (2 * H) + 2) * A ≤ 2 ^ 27 * length30 := by
    decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The kernel evaluates the one-cubic charge at the chosen constants.
theorem payment : pcostOne Rc H 100 320 41 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  decide +kernel

theorem region_ok : S16L30Region.RegionOK 320 100 := by decide

#print axioms rows_eq_sum
#print axioms rows_total
#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment
#print axioms region_ok

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at eighth rate, with one cubic
top charge. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 27 - 1) 320 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 27 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 27) z P := by
  have hshape : ∀ b ≤ 41, shape b + 2 * b ≤ 100 := fun b hb => by unfold shape; omega
  have hcap : ∀ b ≤ 41, (2 ^ 27 - 1) * cap b ≤ 131 * A := fun _ _ =>
    show (2 ^ 27 - 1) * 320 ≤ 131 * A by decide
  obtain ⟨cert, he, -, -, hidx⟩ := S16L30Region.certificate_with_index (H := H)
    (m := 131) (A := A) (W := 100) (ν := 320) (e := 41)
    shape cap cut parent (by norm_num) (show 2 ^ 27 ≤ 2 ^ 27 - 1 + 1 by norm_num)
    hshape (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 2 ^ 27) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

#print axioms recover

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at eighth rate. -/
def safe : ℕ := 744433326

variable {p : ℕ} [Fact p.Prime]

/-- Safety at eighth rate on all injective prime-field grids, with one cubic top charge. -/
theorem safety [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 2))
      ((gridPt (ι := Fin (2 ^ 30)) safe : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = 2 ^ 27 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have ha : A + safe = 2 ^ 30 := by decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 27 - 1) 320 < ringChar (ZMod p) := by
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

end ProximityGap.S16L30OneCubicEighth
