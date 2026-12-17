/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticHassePopulation
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # A further unrestricted P2 quarter-rate MCA floor

Quadratic ownership envelopes shrink the actual interpolation surfaces.
The established logarithmic heights and full fixed-Hasse population argument
then prove safety through 530,085,876 errors, at every positive width.
This improves FixedHasseQuarterSafety by 81,194 errors. It does not supply
the unformalized Gauss-graph height bound or an exact first-failure threshold.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.QuadraticHasseQuarterSafety
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline FixedHassePopulation
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

/-- Conditioned primaries at rate `1/4` (`p = 0, …, 6`). -/
def quarterPrim : ℕ → Shape
  | 0 => ⟨20, 39, 25948, 0⟩
  | 1 => ⟨20, 38, 24071, 1⟩
  | 2 => ⟨20, 37, 22287, 1⟩
  | 3 => ⟨20, 36, 20595, 1⟩
  | 4 => ⟨20, 35, 18989, 1⟩
  | 5 => ⟨20, 34, 17473, 1⟩
  | _ => ⟨20, 33, 16037, 1⟩

/-- Conditioned companions at rate `1/4`. -/
def quarterComp : ℕ → Shape
  | 0 => ⟨38, 76, 1095, 0⟩
  | 1 => ⟨38, 74, 1042, 2⟩
  | 2 => ⟨38, 72, 989, 2⟩
  | 3 => ⟨38, 70, 939, 2⟩
  | 4 => ⟨39, 71, 888, 2⟩
  | 5 => ⟨40, 71, 841, 2⟩
  | _ => ⟨40, 68, 795, 2⟩

/-- Residual cutoffs at rate `1/4` (each at least the head threshold `11,043,456`). -/
def quarterL : ℕ → ℕ
  | 0 => 11043456
  | 1 => 11043456
  | 2 => 11043456
  | 3 => 11043456
  | 4 => 11043456
  | 5 => 11043456
  | _ => 11043456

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
  | 1 => 530085877
  | 2 => 1060171754
  | 3 => 1569902796
  | 4 => 1665730768
  | 5 => 1713927924
  | _ => 1758123200

/-- Fixed-Hasse levels; `r` includes every jet of total order at most `r`. -/
def quarterJets : ℕ → Level
  | 0 => ⟨1, 1, 0, 20355110⟩
  | 1 => ⟨32, 23, 8, 1266498020719⟩
  | 2 => ⟨29, 21, 8, 861862918556⟩
  | 3 => ⟨28, 20, 8, 698389596020⟩
  | 4 => ⟨27, 19, 6, 680660191988⟩
  | 5 => ⟨24, 17, 4, 512334770119⟩
  | _ => ⟨23, 16, 3, 465545630376⟩

/-- The quadratic row certificates for the primary surfaces. -/
def quarterEprim : ℕ → Envelope
  | 0 => ⟨6, 32687760, 0, 0⟩
  | 1 => ⟨6, 30322740, 2959658, 72158⟩
  | 2 => ⟨6, 28074900, 2740227, 66807⟩
  | 3 => ⟨6, 25942986, 2532120, 61734⟩
  | 4 => ⟨6, 23919428, 2334585, 56917⟩
  | 5 => ⟨6, 22009290, 2148134, 52372⟩
  | _ => ⟨6, 20199936, 1971511, 48065⟩

/-- The quadratic row certificates for the companion surfaces. -/
def quarterEcomp : ℕ → Envelope
  | 0 => ⟨6, 4817982, 0, 0⟩
  | 1 => ⟨6, 4582344, 473212, 12076⟩
  | 2 => ⟨6, 4346706, 448734, 11448⟩
  | 3 => ⟨6, 4124454, 425706, 10872⟩
  | 4 => ⟨6, 4101304, 412374, 10256⟩
  | 5 => ⟨6, 4078920, 399862, 9704⟩
  | _ => ⟨6, 3852648, 377546, 9160⟩

theorem quarter_heads : ∀ j < 41,
    headMass 1073741824 530085876 268435455 543655901 j ≤ quarterCap (min j 6) := by
  decide +kernel

theorem quarter_shapes : ∀ p < 6 + 1,
    Room (quarterPrim p) (quarterEprim p) 1073741824 268435455 543655948 543655901 p ∧
      Room (quarterComp p) (quarterEcomp p) 1073741824 268435455 543655948 543655901 p := by
  decide +kernel

theorem quarter_cuts : ∀ p < 6 + 1, 11043456 ≤ quarterL p ∧
    (quarterPrim p).b * (quarterComp p).s + (quarterComp p).b * (quarterPrim p).s ≤ quarterL p ∧
    1 ≤ (quarterComp p).s ∧ (quarterComp p).s < quarterL p + 1 ∧
    ((quarterComp p).s * (quarterL p + 1 - (quarterComp p).s) +
        3 * (quarterL p + 1) * ((quarterComp p).s - 1)) * 1073741824 <
      (quarterL p + 1) * (quarterL p + 1 - (quarterComp p).s) * (543655948 - 268435455) := by
  decide +kernel

theorem quarter_char : ∀ p < 6 + 1,
    max ((2 * (quarterPrim p).b - 2) * ((quarterPrim p).weight 543655948 268435455 p - 1))
      (quarterPrim p).b ≤ 826357040884 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem quarter_table : ∀ p < 6 + 1, ∀ l < (quarterPrim p).b + 1, ∀ b < l + 1,
    quarterCap p + (quarterPrim p).s ≤ 2147227484 ∧
    (0 < b → l * jetCost 1073741824 268435455 543655948 543655901 (quarterL p) (quarterPrim p)
        (quarterComp p) p (quarterLevels p) (quarterJets p) l b ≤
      b * (2147227484 - (quarterCap p + (quarterPrim p).s))) := by
  decide +kernel

/-- On the binding row the new interpolant has plane degree 888. The old
row charge requires 913 at these same agreement and core thresholds.
The smaller plane degree strictly lowers the proved logarithmic height. -/
theorem height_budget_gain :
    ¬ (⟨39, 71, 912, 2⟩ : Shape).ok 1073741824 268435455 543655948 543655901 4 ∧
    (⟨39, 71, 913, 2⟩ : Shape).ok 1073741824 268435455 543655948 543655901 4 ∧
    Room (quarterComp 4) (quarterEcomp 4) 1073741824 268435455 543655948 543655901 4 ∧
    (2 * ((2*35-2)*9799377139-35*34*268435455) * ((2*35-2)*913-35*34) +
      2*9799377139*913 : ℕ) = 42268520126651390 ∧
    (2 * ((2*35-2)*9799377139-35*34*268435455) * ((2*35-2)*888-35*34) +
      2*9799377139*888 : ℕ) = 41088504014187640 ∧
    41088504014187640 + 1180016112463750 = (42268520126651390 : ℕ) := by
  decide +kernel

/-- An exact dual certificate: three times the ownership moments are
realized by these nonnegative multiplicities at occupancies 1, 2, and 4.
This is a moment-model statement, not a realization by Reed-Solomon heads. -/
theorem moment_certificate :
    (938042032 + 1773452490 + 509730950 : ℕ) = 3*1073741824 ∧
    (938042032 + 2*1773452490 + 4*509730950 : ℕ) = 3*(4*543655901) ∧
    (938042032 + 4*1773452490 + 16*509730950 : ℕ) =
      3*(4*543655901+4*3*268435455) ∧
    (938042032*rows 888 37 + 1773452490*rows 888 35 + 509730950*rows 888 31 : ℕ) =
      1781161615831492 := by decide +kernel

/-- Every quadratic row majorant must pay this amount on the binding
ownership moments. Thus sharpening this envelope alone cannot improve the
moment relaxation at this fixed shape. All coefficients may vary. -/
theorem binding_envelope_lower (E : Envelope)
    (h : ∀ m ≤ 4, E.scale * rows 888 (39 - 2 * m) + E.slope * m ≤
      E.offset + E.pair * m ^ 2) :
    E.scale*1781161615831492 + 3*E.slope*(4*543655901) ≤
      3*1073741824*E.offset + 3*E.pair*(4*543655901+4*3*268435455) := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h4 := h 4 (by decide)
  norm_num [show rows 888 37 = 616531 from by decide,
    show rows 888 35 = 552930 from by decide,
    show rows 888 31 = 435984 from by decide] at h1 h2 h4
  have total := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 938042032 h1) (Nat.mul_le_mul_left 1773452490 h2))
    (Nat.mul_le_mul_left 509730950 h4)
  convert total using 1 <;> ring

/-- The selected envelope attains the moment-model lower bound exactly. -/
theorem binding_envelope_attains :
    6*1781161615831492 + 3*(quarterEcomp 4).slope*(4*543655901) =
      3*1073741824*(quarterEcomp 4).offset +
        3*(quarterEcomp 4).pair*(4*543655901+4*3*268435455) := by decide +kernel

/-- The next error breaks this companion; one more plane degree repairs
its rank but the resulting bound exceeds budget. No failure of MCA is asserted. -/
theorem next_error_parameters :
    ¬ Room (quarterComp 4) (quarterEcomp 4) 1073741824 268435455 543655947 543655900 4 ∧
    Room (⟨39, 71, 889, 2⟩ : Shape) ⟨6, 4105984, 412848, 10268⟩
      1073741824 268435455 543655947 543655900 4 ∧
    1665730774 + 18990 + jetCost 1073741824 268435455 543655947 543655900
      11043456 ⟨20, 35, 18990, 1⟩ ⟨39, 71, 889, 2⟩ 4 (quarterLevels 4)
        ⟨27, 19, 6, 680660184722⟩ 35 35 = 2147780594 ∧
    (2147483648 : ℕ) < 2147780594 := by decide +kernel

variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [DecidableEq F]

/-- Rate-`1/4` bad-scalar family cap `≤ 2,147,227,484` at `530,085,876` errors. -/
theorem quarter_badCount_le [Finite F] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 543655948 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 826357040884 < ringChar F) :
    fam.G.card ≤ 2147227484 :=
  QuadraticHassePopulation.badCount_le 1073741824 268435455 543655948 530085876 11043456 543655901
    41 6 2147227484 quarterPrim quarterComp quarterEprim quarterEcomp quarterL
    quarterLevels quarterJets quarterCap fam hn ht (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) quarter_heads quarter_shapes
    quarter_cuts (fun p hp => (quarter_char p hp).trans_lt hchar) quarter_table

omit [DecidableEq F] in
/-- Rate-`1/4` safety through `530,085,876` errors and `mcaDeltaStar ≥ 530,085,877 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety [Fintype F]
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 826357040884 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((530085876 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530085877 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  classical
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 530085876) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 543655948 ≤
      ⌈(1 - ((530085876 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact (quarter_badCount_le _ hn ht hchar).trans (by decide)

section Literal
open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

/-- The named P2 smooth subgroup code, at every positive interleaving width. -/
theorem second_prime_quarter (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    epsMCA (F := ZMod P) C4 ((530085876 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤
      1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((530085877 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1)]
  exact quarter_safety dom (Fintype.card_fin _) (by rw [ZMod.card]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) width
end Literal

#print axioms height_budget_gain
#print axioms moment_certificate
#print axioms binding_envelope_lower
#print axioms binding_envelope_attains
#print axioms next_error_parameters
#print axioms quarter_table
#print axioms quarter_badCount_le
#print axioms quarter_safety
#print axioms second_prime_quarter
end ArkLib.ProximityGap.Frontier.QuadraticHasseQuarterSafety
