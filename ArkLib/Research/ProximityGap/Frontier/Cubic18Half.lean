/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.Cubic18Cost
import ArkLib.Research.ProximityGap.Frontier.Cubic18Index
import ArkLib.Research.ProximityGap.Frontier._S16L30OneCubicChain
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-! # Nested jet support and one cubic charge at rate 1/2 -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityGap.Cubic18.Half
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open S16L27PinnedMca (price)
open S16L30Region (pcostOne)
open SecondOrderPrimeFieldCuts (balanced)

abbrev length30 : ℕ := 1073741824
def A : ℕ := 733878764
def H : ℕ := 9172
def Rc : ℕ := 785498615
def cap (_ : ℕ) : ℕ := 203
def shape (t b : ℕ) : ℕ := 66 - 2*b - ((t - 178) / 2 - b)

theorem nested (b : ℕ) : Antitone (fun t => shape t b) := by
  intro s t hst
  change shape t b ≤ shape s b
  unfold shape
  omega

theorem shape_bound (t b : ℕ) (hb : b ≤ 31) : shape t b + 2 * b ≤ 66 := by
  unfold shape
  omega

theorem triangle_shape : ∀ t < 180, ∀ b, shape t b = 66 - 2*b := by
  intro t ht b
  unfold shape
  omega

def cut (t z : ℕ) := (0, top 149 66 31 180 t z)
def parents := Cubic18.parent 149 66 31 180
def grade (t : ℕ) :=
  balanced (fast 149 66 31 180 shape t) 0 215 8 * (H + 1 - t)

private theorem balanced_cost (f : ℕ → ℕ) (n : ℕ) (h : n ≤ 2 ^ 8) :
    ∑ i ∈ range n, f i = balanced f 0 n 8 := by
  simp [SecondOrderPrimeFieldCuts.balanced_eq f 8 0 n h]

theorem rows_eq_sum :
    GradeDependentCertificate.rowSlots 149 66 31 shape 203 H cut parents =
      ∑ t ∈ range 204, grade t := by
  unfold GradeDependentCertificate.rowSlots grade
  refine sum_congr rfl fun t _ => congrArg (· * (H + 1 - t)) ?_
  rw [CubicParentGrade.gradeBudget, ← balanced_cost _ _ (by norm_num)]
  exact sum_congr rfl fun z _ => block_cost 149 66 31 180 shape triangle_shape t z

theorem chunk_step {g : ℕ → ℕ} {a b c x y : ℕ} (hab : a + b = c) (hb : b ≤ 2 ^ 8)
    (hx : ∑ i ∈ range a, g i = x) (hy : balanced g a b 8 = y) :
    ∑ i ∈ range c, g i = x + y := by
  subst hab
  rw [sum_range_add, ← SecondOrderPrimeFieldCuts.balanced_eq g 8 a b hb, hx, hy]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : balanced grade 0 10 8 = 286858759 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : balanced grade 10 10 8 = 1613744484 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : balanced grade 20 10 8 = 3875477709 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : balanced grade 30 10 8 = 6652084193 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : balanced grade 40 10 8 = 8625906531 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : balanced grade 50 10 8 = 9262840806 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : balanced grade 60 10 8 = 8821898046 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : balanced grade 70 10 8 = 7808791680 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8 : balanced grade 80 10 8 = 6753813699 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9 : balanced grade 90 10 8 = 5713828026 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10 : balanced grade 100 10 8 = 4716922572 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11 : balanced grade 110 10 8 = 3793009443 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12 : balanced grade 120 10 8 = 2965616767 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk13 : balanced grade 130 10 8 = 2241961576 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk14 : balanced grade 140 10 8 = 1622220377 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk15 : balanced grade 150 10 8 = 1106062197 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk16 : balanced grade 160 10 8 = 693138006 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk17 : balanced grade 170 10 8 = 383107817 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk18 : balanced grade 180 10 8 = 169107340 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk19 : balanced grade 190 10 8 = 41937155 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk20 : balanced grade 200 4 8 = 1058749 := by decide +kernel

theorem rows_total : ∑ t ∈ range 204, grade t = 77149385932 := by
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
  have h20 := chunk_step (c := 204) rfl (by norm_num) h19 chunk20
  rw [h20]

theorem slots9 :
    GradeDependentSlots.budget (2 ^ 29 - 1) (149 * A) 31 H shape cap =
      balanced (fun b => balanced (fun t =>
        let q := PositiveJetSlots.width (shape t) t b
        (q * (149 * A - (2 ^ 29 - 1) * t + 2 * b) + q * (q - 1) / 2) * (H + 1 - t))
          0 (cap b + 1) 9) 0 (31 + 1) 8 := by
  rw [GradeDependentSlots.budget, SecondOrderPrimeFieldCuts.balanced_eq _ 8 0 _ (by norm_num)]
  refine sum_congr rfl fun b _ => ?_
  rw [SecondOrderPrimeFieldCuts.balanced_eq _ 9 0 _ (by norm_num [cap])]
  simp only [Nat.zero_add]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_total :
    GradeDependentSlots.budget (2 ^ 29 - 1) (149 * A) 31 H shape cap =
      82838522458227360325 := by
  rw [slots9]
  decide +kernel

theorem counts :
    length30 * GradeDependentCertificate.rowSlots 149 66 31 shape 203 H cut parents <
      GradeDependentSlots.budget (2 ^ 29 - 1) (149 * A) 31 H shape cap := by
  rw [rows_eq_sum, rows_total, source_total]
  decide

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
theorem charge_eq : pcostOne Rc H 66 203 31 = 154093260873246987369629420707731754772 := by
  decide +kernel

theorem payment : pcostOne Rc H 66 203 31 ≤ BlsScalarSubgroup.P / 2 ^ 128 := by
  rw [charge_eq]
  decide

theorem region_ok : S16L30Region.RegionOK 203 66 := by decide

set_option maxHeartbeats 2000000 in
open Classical in
/-- Exact correlated agreement outside the BLS budget of scalars at rate 1/2, with one cubic
top charge. The evaluation points need only be distinct. -/
theorem recover {F : Type} [Field F] (dom : Fin length30 ↪ F) (u w : Fin length30 → F)
    (hchar : ringChar F = 0 ∨ max (2 ^ 29 - 1) 203 < ringChar F) :
    ∃ E : Finset F, E.card ≤ BlsScalarSubgroup.P / 2 ^ 128 ∧
      ∀ z ∉ E, ∀ P : Polynomial F, P.degree < (2 ^ 29 : ℕ) →
      A ≤ (polynomialAgreementSet dom (fun x => u x + z * w x) P).card →
      HasExactCorrelatedPair dom u w (RingHom.id F) (2 ^ 29) z P := by
  have hcap : ∀ b ≤ 31, (2 ^ 29 - 1) * cap b ≤ 149 * A := fun _ _ =>
    show (2 ^ 29 - 1) * 203 ≤ 149 * A by decide
  obtain ⟨cert, he, hidx⟩ := certificate_with_index (D := 2 ^ 29 - 1) (k := 2 ^ 29) (H := H)
    (m := 149) (A := A) (W := 66) (ν := 203) (e := 31)
    shape cap cut parents (by decide) (by decide) shape_bound nested
    (fun _ _ _ => le_rfl) le_rfl hcap dom
    (fun x => powerBatchedCoordinate (ℓ := 1)
      fun j => (![u, w] : Fin 2 → Fin length30 → F) j x)
    (fun _ => powerBatchedCoordinate_natDegree_le _) (by decide) counts
  obtain ⟨E, hE, hgood⟩ := S16L30Region.line_onecubic (k := 2 ^ 29) (A := A) (Rc := Rc)
    dom u w cert (by norm_num) (by decide) (by decide) hchar he hidx region_ok escape price_le
  exact ⟨E, hE.trans payment, hgood⟩

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open scoped NNReal ENNReal

/-- Safe error count at rate 1/2. -/
def safe : ℕ := 339863060

variable {p : ℕ} [Fact p.Prime]

/-- Safety at rate 1/2 on all injective prime-field grids, with one cubic top charge. -/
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
  have hchar : ringChar (ZMod p) = 0 ∨ max (2 ^ 29 - 1) 203 < ringChar (ZMod p) := by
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
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 0) :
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
        (prizeDimension (ι := Fin (2 ^ 30)) 0) = some e ∧
      safe + 1 ≤ e.val ∧ e.val ≤ 520093677 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have hf := McaPoleFailure.production_all_adjacency D (Fintype.card_fin _)
    (by rw [ZMod.card]; exact hhi) 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at hf
  obtain ⟨e, he, hu⟩ := mca_le_of_fail D (c := 520093677) (by rw [Fintype.card_fin]; decide) hf
  exact ⟨e, he, mca_floor_of_safe D (a := safe) (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hu⟩

end ProximityGap.Cubic18.Half
