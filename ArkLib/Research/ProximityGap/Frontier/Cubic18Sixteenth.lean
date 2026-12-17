/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Cost
import ArkLib.Research.ProximityGap.Frontier.Cubic18Index
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-! # Nested jet support and one cubic charge at rate 1/16 -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityGap.Cubic18.Sixteenth
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

abbrev length30 : ℕ := 1073741824
def A : ℕ := 221287896
def H : ℕ := 19795
def Rc : ℕ := 325628267
def cap (_ : ℕ) : ℕ := 412
def shape (_t b : ℕ) : ℕ := 116 - 2*b

theorem nested (b : ℕ) : Antitone (fun t => shape t b) := by
  exact fun _ _ _ => le_rfl

theorem shape_bound (t b : ℕ) (hb : b ≤ 48) : shape t b + 2 * b ≤ 116 := by
  unfold shape
  omega

theorem triangle_shape : ∀ t < 413, ∀ b, shape t b = 116 - 2*b := by
  exact fun _ _ _ => rfl

def cut (t z : ℕ) := (0, top 125 116 48 413 t z)
def parents := Cubic18.parent 125 116 48 413
def grade (t : ℕ) :=
  balanced (fast 125 116 48 413 shape t) 0 241 8 * (H + 1 - t)

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]

theorem rows_eq_sum :
    GradeDependentCertificate.rowSlots 125 116 48 shape 412 H cut parents =
      ∑ t ∈ range 413, grade t := by
  unfold GradeDependentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => block_cost 125 116 48 413 shape triangle_shape t z

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 514818304 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 2859083304 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 6753065304 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 11601564304 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 16823732772 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 21630449011 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 25099750979 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 26950028715 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 26720443440 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 24940423695 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 22206784193 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 18878387672 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 15377568226 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 12219962592 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 9452047007 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 7073172546 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 5079157089 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 3455877681 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 2186434217 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 1253803129 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 10 8 = 630259398 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk21 : balanced grade 210 10 8 = 258584929 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk22 : balanced grade 220 10 8 = 73221741 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk23 : balanced grade 230 10 8 = 8686353 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk24 : balanced grade 240 10 8 = 19556 := by decide +kernel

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk40 : balanced grade 400 10 8 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk41 : balanced grade 410 3 8 = 0 := by decide +kernel

theorem rows_total : ∑ t ∈ range 413, grade t = 262047326157 := by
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
  have h40 := chunk_step (c := 410) rfl (by norm_num) h39 chunk40
  have h41 := chunk_step (c := 413) rfl (by norm_num) h40 chunk41
  rw [h41]

theorem slots9 :
    GradeDependentSlots.budget (2 ^ 26 - 1) (125 * A) 48 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width (shape t) t b
        (q * (125 * A - (2 ^ 26 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (48 + 1) 8 := by
  rw [GradeDependentSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_total :
    GradeDependentSlots.budget (2 ^ 26 - 1) (125 * A) 48 H shape cap =
      281371174612961305705 := by
  rw [slots9]
  decide +kernel

theorem counts :
    length30 * GradeDependentCertificate.rowSlots 125 116 48 shape 412 H cut parents <
      GradeDependentSlots.budget (2 ^ 26 - 1) (125 * A) 48 H shape cap := by
  rw [rows_eq_sum, rows_total, source_total]
  decide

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
theorem charge_eq : pcostOne Rc H 116 412 48 = 154093820175330473433305448220881454875 := by
  decide +kernel

theorem payment : pcostOne Rc H 116 412 48 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  rw [charge_eq]
  decide

theorem region_ok : S16L30Region.RegionOK 412 116 := by decide

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at rate 1/16, with one cubic
top charge. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 26 - 1) 412 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 26 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 26) z P := by
  have hcap : ∀ b ≤ 48, (2 ^ 26 - 1) * cap b ≤ 125 * A := fun _ _ =>
    show (2 ^ 26 - 1) * 412 ≤ 125 * A by decide
  obtain ⟨cert, he, hidx⟩ := certificate_with_index (D := 2 ^ 26 - 1) (k := 2 ^ 26) (H := H)
    (m := 125) (A := A) (W := 116) (ν := 412) (e := 48)
    shape cap cut parents (by decide) (by decide) shape_bound nested
    (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 2 ^ 26) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at rate 1/16. -/
def safe : ℕ := 852453928

variable {p : ℕ} [Fact p.Prime]

/-- Safety at rate 1/16 on all injective prime-field grids, with one cubic top charge. -/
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
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 26 - 1) 412 < ringChar (ZMod p) := by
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

/-- The improved safe count holds at every positive interleaving width. -/
theorem all_width (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 3) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) safe) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- Bounds on the first failure on each smooth grid in the sponsor band. -/
theorem production (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) 3) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ 1000341505 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  obtain ⟨e, he, _, hu⟩ := CubicParentMca.production hlo hhi D 3
  exact ⟨e, he, mca_floor_of_safe D (a := safe) (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

end ProximityGap.Cubic18.Sixteenth
