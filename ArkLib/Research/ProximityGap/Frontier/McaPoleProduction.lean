/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaPoleFailure
import ArkLib.Research.ProximityGap.Frontier.McaPolePatterns
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftProductionFour
import ArkLib.Research.ProximityGap.Frontier.McaPoleAdjacencyPatterns
import Batteries.Tactic.OpenPrivate

/-! # Half-rate MCA failures using a cancelled pole and weighted patterns -/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace ProximityGap.McaPoleFailure
open Code Finset ProximityPrize QuotientMaskSelections McaAnchorLift
open CarbonListConstBaseObstructions
open scoped NNReal ENNReal
open private normalize from ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftNorm
open private keep_small from ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftProductionFour
open private genSubset_omits from
  ArkLib.Research.ProximityGap.Frontier.CarbonListConstBaseObstructions

variable {I F : Type} [Fintype I] [Nonempty I] [Field F] [Fintype F]

/-- Each mask has 131 positions and constant first signature. The second
signature is allowed to range over a palette of size at most `slots`. -/
def MaskSupply (B slots : ℕ) : Prop :=
  ∃ A : Finset (Mask 6), ∃ P : Finset (Leaves ℕ 6),
    256 * (B + 256) ≤ A.card ∧ P.card ≤ slots ∧
    (∀ x ∈ A, (signatures 6 x).1 = QuotientMaskBudget.flat 6 7 ∧ count 6 x = 131) ∧
    (∀ x ∈ A, (signatures 6 x).2 ∈ P)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2400000 in
-- Instantiate the nested mask construction and simplify its dependent grid indices.
private theorem cyclic_gain {m L slots B gain : ℕ} [NeZero m] (hm : 0 < m) (hm' : m = 2 ^ 22)
    (g : Fˣ) (hu : orderOf g = m * (4 * 2 ^ 6))
    (hL : L < B + 256)
    (supply : MaskSupply B slots)
    (cap : slots * 2 * gain ≤ 2 ^ 22)
    (room : 128 * (L + 1).choose 2 < (Fintype.card F - 256) * (L + 1 - Fintype.card F / 2 ^ 128))
    (δ : ℝ≥0)
    (hrad : (1-δ) * Fintype.card (Fin (4 * 2 ^ 6) × Fin m) ≤
      (((128 + 3) * m + (m - 1) + gain : ℕ) : ℝ≥0)) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      (ReedSolomon.code (ReservedFiberList.cyclicDomain g hu) (128 * m) :
        Set (Fin (4 * 2 ^ 6) × Fin m → F)) δ := by
  classical
  obtain ⟨A,P,mass,hcard,hs,hP⟩ := supply
  obtain ⟨family,K,c,v,hfam,hK,hS,hconst,hpos,hneg⟩ :=
    anchor_family (d := 6) (v := 7) (b := 130) (B := L) (by decide) hm g hu
      A P 0 hs hP (fun x _ => (genSubset_omits 6 x).1)
      ((Nat.mul_lt_mul_of_pos_left hL (by decide : 0 < 256)).trans_le mass)
  let a := ReservedFiberList.cyclicLabels hm g hu
  have hcap : K.card * gain ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,hm']
    exact (Nat.mul_le_mul_right gain (hK.trans (Nat.mul_le_mul_right 2 hcard))).trans cap
  have hp : a 0 = 1 := by simp [a, ReservedFiberList.cyclicLabels]
  have hlow := realize (b := 128) (g := gain) (I := Fin (4 * 2 ^ 6)) (J := Fin m)
    (B := Fintype.card F / 2 ^ 128)
      (ReservedFiberList.cyclicDomain g hu) a
      (fun i => Units.ne_zero (g ^ (m * i.val))) (ReservedFiberList.cyclicDomain_pow hm g hu)
      0 128 hp (by decide) c v family K (by decide)
      (by
        intro S h
        obtain ⟨sz,s0,s1,_⟩ := hS S h
        refine ⟨sz,s0,s1,hconst S h,?_,hneg S h⟩
        rw [← hp]
        exact hpos S h)
      hcap (by rw [hfam,Fintype.card_fin]; exact room)
      δ (by rw [Fintype.card_fin]; exact hrad)
  rw [Fintype.card_fin] at hlow
  exact (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le hlow


variable [DecidableEq F]

set_option maxHeartbeats 2400000 in
-- Instantiate the nested mask construction and simplify its dependent grid indices.
/-- A field-specific budget allows more repetitions per anchor value. -/
theorem production_of_supply {slots B gain : ℕ} (hb : 256 ≤ B)
    (supply : MaskSupply B slots)
    (cap : slots * 2 * gain ≤ 2 ^ 22)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (budget : Fintype.card F / 2 ^ 128 ≤ B)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (520093697 - gain)) := by
  classical
  let m := 2 ^ 22
  have hm : 0 < m := by decide
  have hq : 256 < Fintype.card F := lt_of_lt_of_le (by rw [hn]; decide)
    (Fintype.card_le_of_embedding D)
  obtain ⟨L,hL,room⟩ := keep_small hb budget hq field
  have hd : prizeDimension (ι := I) 0 = 128 * m := by rw [prizeDimension,hn]; decide
  let δ := gridPt (ι := I) (520093697 - gain)
  obtain ⟨g,hu,he⟩ := normalize D (m := 2 ^ 22) (d := 6) hn (128 * m) δ
  rw [hd,epsMCA_interleaved_eq,he]
  refine cyclic_gain hm rfl g hu hL supply cap room δ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      show (4 * 2 ^ 6) * 2 ^ 22 = Fintype.card I by rw [hn]; decide]
    dsimp only [δ]
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub,hn]
    exact_mod_cast (show 2 ^ 30 - (520093697 - gain) ≤
      (128 + 3) * 2 ^ 22 + (2 ^ 22 - 1) + gain by omega)

/-- A field-specific budget allows more repetitions per anchor value. -/
theorem production_gain {k B gain : ℕ} (hk : k ≤ 116480) (hb : 256 ≤ B)
    (hc : 116480 * (256 * (B + 256)) ≤
      116480 * 38354145794695107825885773332065708414176 +
      k * 69721873651525764515415753901416370786304)
    (cap : (41803 + k) * 2 * gain ≤ 2 ^ 22)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (budget : Fintype.card F / 2 ^ 128 ≤ B)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (520093697 - gain)) :=
  production_of_supply (slots := 41803 + k) (gain := gain) hb
    (McaPoleMass.select hk hc) cap D hn budget field width

/-- Seventeen additional agreements across the full sponsor field range. -/
theorem production_all (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093680) :=
  production_gain (k := 81458) (B := 2 ^ 128) (gain := 17) (by decide) (by decide)
    (by decide) (by decide) D hn (by omega) field width

/-- Twenty additional agreements using the smaller child across the full sponsor field range. -/
theorem production_all_adjacency (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093677) :=
  production_of_supply (B := 2 ^ 128) (slots := 104782) (gain := 20) (by decide)
    McaPoleAdjacency.gain_twenty (by decide) D hn (by omega) field width

/-- On the lower half of the sponsor field range, 41 additional agreements. -/
theorem production_255 (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F ≤ 2 ^ 255) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093656) :=
  production_gain (k := 8691) (B := 2 ^ 127) (gain := 41) (by decide) (by decide)
    (by decide) (by decide) D hn (by omega) (by omega) width

/-- Discounting adjacent differences gives 54 agreements in the lower half. -/
theorem production_255_adjacency (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F ≤ 2 ^ 255) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093643) :=
  production_of_supply (B := 2 ^ 127) (slots := 28859 + 9680) (gain := 54) (by decide)
    (McaPoleAdjacency.select_lower (k := 9680) (B := 2 ^ 127) (by decide) (by decide +kernel))
    (by decide) D hn (by omega) (by omega) width

/-- Up to and including the BLS12-381 scalar field, 48 additional agreements. -/
theorem production_bls (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F ≤ BlsScalarSubgroup.P) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093649) :=
  production_gain (k := 1829) (B := BlsScalarSubgroup.P / 2 ^ 128) (gain := 48)
    (by decide) (by decide)
    (by decide) (by decide) D hn (Nat.div_le_div_right field) (field.trans_lt (by decide)) width

/-- The same two bands give 63 agreements up to the BLS12-381 scalar prime. -/
theorem production_bls_adjacency (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 2 ^ 30)
    (field : Fintype.card F ≤ BlsScalarSubgroup.P) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) 0) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) 520093634) :=
  production_of_supply (B := BlsScalarSubgroup.P / 2 ^ 128) (slots := 28859 + 4266)
    (gain := 63) (by decide)
    (McaPoleAdjacency.select_lower (k := 4266) (B := BlsScalarSubgroup.P / 2 ^ 128)
      (by decide) (by decide +kernel))
    (by decide) D hn (Nat.div_le_div_right field) (field.trans_lt (by decide)) width

#print axioms production_of_supply
#print axioms production_gain
#print axioms production_all
#print axioms production_all_adjacency
#print axioms production_255
#print axioms production_255_adjacency
#print axioms production_bls
#print axioms production_bls_adjacency
end ProximityGap.McaPoleFailure
