/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticPopulation
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # Integer quadratic head unions raise unrestricted P2 quarter safety

Every received stack on every injective length-2^30 grid is safe through
530,118,620 errors, at every positive width. The gain of 32,744 over
QuadraticHasseQuarterSafety comes from integer core-union geometry.
The separate Newton/discriminant modules are not assumed by this theorem.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.IntegerQuadraticQuarterSafety
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline FixedHassePopulation
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 6`). -/
def quarterPrim : ℕ → Shape
  | 0 => ⟨20, 39, 46453, 0⟩
  | 1 => ⟨20, 38, 43092, 1⟩
  | 2 => ⟨20, 37, 39898, 1⟩
  | 3 => ⟨20, 36, 36869, 1⟩
  | 4 => ⟨20, 35, 33995, 1⟩
  | 5 => ⟨20, 34, 31279, 1⟩
  | _ => ⟨20, 33, 28710, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def quarterComp : ℕ → Shape
  | 0 => ⟨38, 76, 1106, 0⟩
  | 1 => ⟨38, 74, 1052, 2⟩
  | 2 => ⟨38, 72, 1000, 2⟩
  | 3 => ⟨38, 70, 948, 2⟩
  | 4 => ⟨39, 71, 898, 2⟩
  | 5 => ⟨40, 71, 850, 2⟩
  | _ => ⟨40, 68, 803, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `11,044,138`). -/
def quarterL : ℕ → ℕ
  | 0 => 11044138
  | 1 => 11044138
  | 2 => 11044138
  | 3 => 11044138
  | 4 => 11044138
  | 5 => 11044138
  | _ => 11044138

/-- Polar levels at rate `1/4`, outermost first. These are the unanchored fallback ladders. -/
def quarterLevels : ℕ → List (ℕ × ℕ)
  | 0 => [(33, 24), (32, 23), (16, 11), (8, 6), (4, 3), (2, 2), (1, 1)]
  | 1 => [(32, 23), (31, 22), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 2 => [(31, 22), (30, 21), (15, 11), (7, 5), (3, 2), (1, 1)]
  | 3 => [(30, 21), (18, 13), (10, 7), (6, 4), (3, 2), (1, 1)]
  | 4 => [(30, 21), (29, 21), (14, 10), (7, 5), (3, 2), (1, 1)]
  | 5 => [(29, 21), (17, 12), (10, 7), (6, 4), (3, 2), (1, 1)]
  | _ => [(29, 21), (28, 20), (14, 10), (7, 5), (3, 2), (1, 1)]

/-- Head caps at rate `1/4`. -/
def quarterCap : ℕ → ℕ
  | 0 => 0
  | 1 => 530118621
  | 2 => 1060237242
  | 3 => 1570099260
  | 4 => 1556594770
  | 5 => 1699539760
  | _ => 1738270592

/-- Fixed-Hasse levels; `r` includes every jet of total order at most `r`. -/
def quarterJets : ℕ → Level
  | 0 => ⟨1, 1, 0, 20256878⟩
  | 1 => ⟨32, 23, 8, 1266083383447⟩
  | 2 => ⟨31, 22, 8, 1080215810908⟩
  | 3 => ⟨28, 20, 8, 698128298900⟩
  | 4 => ⟨27, 19, 6, 680422274084⟩
  | 5 => ⟨24, 17, 4, 512160408319⟩
  | _ => ⟨23, 16, 3, 465392388456⟩

/-- The quadratic row certificates for the primary surfaces. -/
def quarterEprim : ℕ → Envelope
  | 0 => ⟨6, 58524060, 0, 0⟩
  | 1 => ⟨6, 54289200, 5299241, 129221⟩
  | 2 => ⟨6, 50264760, 4906380, 119640⟩
  | 3 => ⟨6, 46448226, 4533822, 110556⟩
  | 4 => ⟨6, 42826988, 4180323, 101935⟩
  | 5 => ⟨6, 39404850, 3846272, 93790⟩
  | _ => ⟨6, 36167916, 3530290, 86084⟩

/-- The quadratic row certificates for the companion surfaces. -/
def quarterEcomp : ℕ → Envelope
  | 0 => ⟨6, 4866888, 0, 0⟩
  | 1 => ⟨6, 4626804, 477832, 12196⟩
  | 2 => ⟨6, 4395612, 453816, 11580⟩
  | 3 => ⟨6, 4164468, 429864, 10980⟩
  | 4 => ⟨6, 4148104, 417114, 10376⟩
  | 5 => ⟨6, 4123200, 404236, 9812⟩
  | _ => ⟨6, 3892008, 381434, 9256⟩

theorem quarter_heads : ∀ j < 41,
    IntegerQuadraticHeads.headMass 1073741824 530118620 268435455 543623157 j
        ≤ quarterCap (min j 6) := by
  decide +kernel

theorem quarter_shapes : ∀ p < 6 + 1,
    Room (quarterPrim p) (quarterEprim p) 1073741824 268435455 543623204 543623157 p ∧
      Room (quarterComp p) (quarterEcomp p) 1073741824 268435455 543623204 543623157 p := by
  decide +kernel

theorem quarter_cuts : ∀ p < 6 + 1, 11044138 ≤ quarterL p ∧
    (quarterPrim p).b * (quarterComp p).s + (quarterComp p).b * (quarterPrim p).s ≤ quarterL p ∧
    1 ≤ (quarterComp p).s ∧ (quarterComp p).s < quarterL p + 1 ∧
    ((quarterComp p).s * (quarterL p + 1 - (quarterComp p).s) +
        3 * (quarterL p + 1) * ((quarterComp p).s - 1)) * 1073741824 <
      (quarterL p + 1) * (quarterL p + 1 - (quarterComp p).s) * (543623204 - 268435455) := by
  decide +kernel

theorem quarter_char : ∀ p < 6 + 1,
    max ((2 * (quarterPrim p).b - 2) * ((quarterPrim p).weight 543623204 268435455 p - 1))
      (quarterPrim p).b ≤ 826307270004 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem quarter_table : ∀ p < 6 + 1, ∀ l < (quarterPrim p).b + 1, ∀ b < l + 1,
    quarterCap p + (quarterPrim p).s ≤ 2147094040 ∧
    (0 < b → l * jetCost 1073741824 268435455 543623204 543623157 (quarterL p) (quarterPrim p)
        (quarterComp p) p (quarterLevels p) (quarterJets p) l b ≤
      b * (2147094040 - (quarterCap p + (quarterPrim p).s))) := by
  decide +kernel

/-- The next error forces the binding companion to increase its plane
 degree. Repairing this table exceeds budget; this is not an MCA failure. -/
theorem next_error_parameters :
    ¬ Room (quarterComp 3) (quarterEcomp 3) 1073741824 268435455 543623203 543623156 3 ∧
    Room (⟨38,70,949,2⟩ : Shape) ⟨6,4168914,430326,10992⟩
      1073741824 268435455 543623203 543623156 3 ∧
    1570099266 + 36870 + jetCost 1073741824 268435455 543623203 543623156 11044138
      ⟨20,36,36870,1⟩ ⟨38,70,949,2⟩ 3 (quarterLevels 3)
      ⟨29,21,8,795513788576⟩ 36 36 = 2147684063 ∧
    (2147483648 : ℕ) < 2147684063 := by decide +kernel

/-- At the same new parameters the previous head cap fails. -/
theorem old_head_charge_fails :
    SecondPrimeResidualAccounting.headMass 1073741824 530118620 268435455 543623157 4 =
      1665983656 ∧
    IntegerQuadraticHeads.headMass 1073741824 530118620 268435455 543623157 4 =
      1556594770 ∧
    1665983656 + 33995 + jetCost 1073741824 268435455 543623204 543623157 11044138
      (quarterPrim 4) (quarterComp 4) 4 (quarterLevels 4) (quarterJets 4) 35 35 =
      2153133814 ∧
    (2147483648 : ℕ) < 2153133814 := by decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [DecidableEq F]

/-- Rate-`1/4` bad-scalar family cap `≤ 2,147,094,040` at `530,118,620` errors. -/
theorem quarter_badCount_le [Finite F] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 543623204 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 826307270004 < ringChar F) :
    fam.G.card ≤ 2147094040 :=
  IntegerQuadraticPopulation.badCount_le 1073741824 268435455 543623204 530118620 11044138 543623157
    41 6 2147094040 quarterPrim quarterComp quarterEprim quarterEcomp quarterL
    quarterLevels quarterJets quarterCap fam hn ht (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) quarter_heads quarter_shapes
    quarter_cuts (fun p hp => (quarter_char p hp).trans_lt hchar) quarter_table

omit [DecidableEq F] in
/-- Rate-`1/4` safety through `530,118,620` errors and `mcaDeltaStar ≥ 530,118,621 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety [Fintype F]
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 826307270004 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((530118620 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530118621 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  classical
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 530118620) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 543623204 ≤
      ⌈(1 - ((530118620 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact (quarter_badCount_le _ hn ht hchar).trans (by decide)

section Literal
open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

/-- The named P2 smooth subgroup code, at every positive interleaving width. -/
theorem second_prime_quarter (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    epsMCA (F := ZMod P) C4 ((530118620 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤
      1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530118621 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1)]
  exact quarter_safety dom (Fintype.card_fin _) (by rw [ZMod.card]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) width
end Literal

#print axioms next_error_parameters
#print axioms old_head_charge_fails
#print axioms quarter_table
#print axioms quarter_badCount_le
#print axioms quarter_safety
#print axioms second_prime_quarter
end ArkLib.ProximityGap.Frontier.IntegerQuadraticQuarterSafety
