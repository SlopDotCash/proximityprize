/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FixedHassePopulation
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # An unconditional fixed-Hasse quarter-rate MCA improvement

For every injective domain of length 2^30, the full MCA event is safe through
530,004,682 errors at tolerance 2^-128 under the explicit field guards.
The named second-prime subgroup code satisfies those guards. This increases
the preceding kernel-checked floor by 25,527 errors. All geometric inputs are
constructed by `FixedHassePopulation.badCount_le`; the finite tables here are
checked by the kernel. Surface orders and fallback ladders are adapted from
`SecondPrimeWrittenFloors`, with new scalar degrees, cutoffs, and fixed jets.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.FixedHasseQuarterSafety
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline FixedHassePopulation
open scoped NNReal ENNReal

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 6`). -/
def quarterPrim : ℕ → Shape
  | 0 => ⟨20, 39, 12396, 0⟩
  | 1 => ⟨20, 38, 11499, 1⟩
  | 2 => ⟨20, 37, 10688, 1⟩
  | 3 => ⟨20, 36, 9960, 1⟩
  | 4 => ⟨20, 35, 9313, 1⟩
  | 5 => ⟨20, 34, 8745, 1⟩
  | _ => ⟨20, 33, 8254, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def quarterComp : ℕ → Shape
  | 0 => ⟨38, 76, 1070, 0⟩
  | 1 => ⟨38, 74, 1017, 2⟩
  | 2 => ⟨38, 72, 969, 2⟩
  | 3 => ⟨38, 70, 927, 2⟩
  | 4 => ⟨39, 71, 890, 2⟩
  | 5 => ⟨40, 71, 859, 2⟩
  | _ => ⟨40, 68, 834, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `11,041,765`). -/
def quarterL : ℕ → ℕ
  | 0 => 11041765
  | 1 => 11041765
  | 2 => 11041765
  | 3 => 11041765
  | 4 => 11041765
  | 5 => 11041765
  | _ => 11041765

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
  | 1 => 530004683
  | 2 => 1060009366
  | 3 => 1569415632
  | 4 => 1665103657
  | 5 => 1713019688
  | _ => 1756311432

/-- Fixed-Hasse levels; `r` includes every jet of total order at most `r`. -/
def quarterJets : ℕ → Level
  | 0 => ⟨1, 1, 0, 20598692⟩
  | 1 => ⟨30, 21, 8, 1033017149153⟩
  | 2 => ⟨29, 21, 8, 862616804846⟩
  | 3 => ⟨28, 20, 8, 699037524140⟩
  | 4 => ⟨27, 19, 6, 681250147592⟩
  | 5 => ⟨24, 17, 4, 512767128169⟩
  | _ => ⟨23, 16, 3, 465925618296⟩

theorem quarter_heads : ∀ j < 40,
    headMass 1073741824 530004682 268435455 543737095 j ≤ quarterCap (min j 6) := by
  decide +kernel

theorem quarter_shapes : ∀ p < 6 + 1,
    (quarterPrim p).ok 1073741824 268435455 543737142 543737095 p ∧
      (quarterComp p).ok 1073741824 268435455 543737142 543737095 p := by
  decide +kernel

theorem quarter_cuts : ∀ p < 6 + 1, 11041765 ≤ quarterL p ∧
    (quarterPrim p).b * (quarterComp p).s + (quarterComp p).b * (quarterPrim p).s ≤ quarterL p ∧
    1 ≤ (quarterComp p).s ∧ (quarterComp p).s < quarterL p + 1 ∧
    ((quarterComp p).s * (quarterL p + 1 - (quarterComp p).s) +
        3 * (quarterL p + 1) * ((quarterComp p).s - 1)) * 1073741824 <
      (quarterL p + 1) * (quarterL p + 1 - (quarterComp p).s) * (543737142 - 268435455) := by
  decide +kernel

theorem quarter_char : ∀ p < 6 + 1,
    max ((2 * (quarterPrim p).b - 2) * ((quarterPrim p).weight 543737142 268435455 p - 1))
      (quarterPrim p).b ≤ 826480455764 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem quarter_table : ∀ p < 6 + 1, ∀ l < (quarterPrim p).b + 1, ∀ b < l + 1,
    quarterCap p + (quarterPrim p).s ≤ 2147433226 ∧
    (0 < b → l * jetCost 1073741824 268435455 543737142 543737095 (quarterL p) (quarterPrim p)
        (quarterComp p) p (quarterLevels p) (quarterJets p) l b ≤
      b * (2147433226 - (quarterCap p + (quarterPrim p).s))) := by
  decide +kernel

/-- The next error breaks this companion rank count. Raising its plane degree
by one repairs interpolation but this particular fixed-jet allocation exceeds
the budget. This is a boundary of these parameters, not an MCA counterexample. -/
theorem next_error_boundary :
    ¬ (quarterComp 4).ok 1073741824 268435455 543737141 543737094 4 ∧
    (⟨39, 71, 891, 2⟩ : Shape).ok 1073741824 268435455 543737141 543737094 4 ∧
    1665103663 + (quarterPrim 4).s +
      jetCost 1073741824 268435455 543737141 543737094 11041765 (quarterPrim 4)
        ⟨39, 71, 891, 2⟩ 4 (quarterLevels 4) ⟨27, 19, 6, 681250140326⟩ 35 35 =
      2147986033 ∧ 2147483648 < 2147986033 := by
  decide +kernel

/-- At the stronger written quarter-rate example, the proved logarithmic
height budget is strictly larger than the proposed Gauss-graph budget.
This compares available upper bounds; it does not refute the sharper bound. -/
theorem written_target_budget_gap :
    (2 * ((2 * 105 - 2) * 28857118954 - 105 * (105 - 1) * 268435455) *
        ((2 * 105 - 2) * 7750 - 105 * (105 - 1)) + 2 * 28857118954 * 7750 : ℕ) =
      9834170407245664120 ∧
    7750 * 4762450266467 < 9834170407245664120 ∧
    FixedHasseSectionCap.sectionPrice 24 17 3 6 539315755 1069 452387951812
      1073741824 268435455 539316824 28857118954 7750 105 = 125792317940 := by
  decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [DecidableEq F]

/-- Rate-`1/4` bad-scalar family cap `≤ 2,147,433,226` at `530,004,682` errors. -/
theorem quarter_badCount_le [Finite F] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 543737142 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 826480455764 < ringChar F) :
    fam.G.card ≤ 2147433226 :=
  FixedHassePopulation.badCount_le 1073741824 268435455 543737142 530004682 11041765 543737095
    40 6 2147433226 quarterPrim quarterComp quarterL quarterLevels quarterJets quarterCap fam hn ht
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) quarter_heads quarter_shapes
    quarter_cuts (fun p hp => (quarter_char p hp).trans_lt hchar) quarter_table

omit [DecidableEq F] in
/-- Rate-`1/4` safety through `530,004,682` errors and `mcaDeltaStar ≥ 530,004,683 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety [Fintype F]
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 826480455764 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((530004682 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530004683 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  classical
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 530004682) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 543737142 ≤
      ⌈(1 - ((530004682 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact (quarter_badCount_le _ hn ht hchar).trans (by decide)

section Literal
open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

/-- The named P2 smooth subgroup code, at every positive interleaving width. -/
theorem second_prime_quarter (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    epsMCA (F := ZMod P) C4 ((530004682 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤
      1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530004683 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1)]
  exact quarter_safety dom (Fintype.card_fin _) (by rw [ZMod.card]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) width
end Literal

#print axioms next_error_boundary
#print axioms written_target_budget_gap
#print axioms quarter_table
#print axioms quarter_badCount_le
#print axioms quarter_safety
#print axioms second_prime_quarter
end ArkLib.ProximityGap.Frontier.FixedHasseQuarterSafety
