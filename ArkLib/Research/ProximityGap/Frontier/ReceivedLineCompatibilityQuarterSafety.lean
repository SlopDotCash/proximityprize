/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineCompatibilityQuarterCertificate
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # P2 quarter safety with the compatibility reserve

The same nine-head profile now uses a compatibility reserve for all cofactors.
The companion degree is allocated once. All actual parent and factor degrees are covered.
This proves safety through 531,865,250 errors under the stated field guards.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityQuarterSafety
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline
open ReceivedLineCompatibilityPopulation
open FixedHassePopulation (Level)
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

open ReceivedLineCompatibilityQuarterCertificate

variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [DecidableEq F]

/-- Rate-`1/4` bad-scalar family cap `≤ 2,146,935,536` at `531,865,250` errors. -/
theorem quarter_badCount_le [Finite F] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 268435456 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 541876574 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 1521589419688 < ringChar F) :
    fam.G.card ≤ 2146935536 :=
  ReceivedLineCompatibilityPopulation.badCount_le 1073741824 268435455 541876574 531865250
    2077599 541876319
    55 9 2146935536 quarterPrim quarterComp quarterEprim quarterEcomp quarterL
    quarterLevels quarterJets quarterCap quarterAlpha quarterBeta fam hn ht
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) quarter_heads quarter_shapes
    quarter_cuts (fun p hp => (quarter_char p hp).trans_lt hchar) quarter_table

omit [DecidableEq F] in
/-- Rate-`1/4` safety through `531,865,250` errors and `mcaDeltaStar ≥ 531,865,251 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety [Fintype F]
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 1521589419688 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((531865250 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((531865251 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  classical
  refine safety_of_badCount_le (k := 2 ^ 28) (e := 531865250) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 541876574 ≤
      ⌈(1 - ((531865250 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact (quarter_badCount_le _ hn ht hchar).trans (by decide)

section Literal
open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

/-- The named P2 smooth subgroup code, at every positive interleaving width. -/
theorem second_prime_quarter (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    epsMCA (F := ZMod P) C4 ((531865250 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤
      1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((531865251 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 28 - 1)]
  exact quarter_safety dom (Fintype.card_fin _) (by rw [ZMod.card]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) width
end Literal

#print axioms quarter_badCount_le
#print axioms quarter_safety
#print axioms second_prime_quarter
end ArkLib.ProximityGap.Frontier.ReceivedLineCompatibilityQuarterSafety
