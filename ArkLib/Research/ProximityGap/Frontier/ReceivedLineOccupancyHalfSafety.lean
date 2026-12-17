/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineOccupancyHalfCertificate
import ArkLib.Research.ProximityGap.Frontier._PrizeShapePrimeP30Second

/-! # P2 half safety through 311,950,000 errors

Rebalanced interpolation surfaces and shared companion-degree allocation improve
the operational half-rate bound. This certificate uses six heads and the ordinary
cofactor contact cap; the occupancy excess is not positive at these head counts.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyHalfSafety
open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open HalfPredecessorBadEventRichPointBridge SecondPrimeEighthAssembly
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline ReceivedLineOccupancyPopulation
open FixedHassePopulation (Level)
open QuadraticOwnershipSurface
open scoped NNReal ENNReal

open ReceivedLineOccupancyHalfCertificate

variable {I F : Type} [Fintype I] [Nonempty I]
variable [Field F] [DecidableEq F]

/-- Rate-`1/2` bad-scalar family cap `≤ 2,128,333,349` at `311,950,000` errors. -/
theorem half_badCount_le [Finite F] {dom : I ↪ F} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom 536870912 δ u)
    (hn : Fintype.card I = 1073741824)
    (ht : 761791824 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (hchar : 4089298511110 < ringChar F) :
    fam.G.card ≤ 2128333349 :=
  ReceivedLineOccupancyPopulation.badCount_le 1073741824 536870911 761791824 311950000
    1218555 761791569
    63 6 2128333349 halfPrim halfComp halfEprim halfEcomp halfL
    halfLevels halfJets halfCap halfAlpha halfBeta halfConfig half_config fam hn ht
      (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) half_heads half_shapes
    half_cuts (fun p hp => (half_char p hp).trans_lt hchar) half_table

omit [DecidableEq F] in
/-- Rate-`1/2` safety through `311,950,000` errors and `mcaDeltaStar ≥ 311,950,001 / 2^30` on
every injective length-`2^30` domain and every positive interleaving width. -/
theorem half_safety [Fintype F]
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : 4089298511110 < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((311950000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((311950001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) := by
  classical
  refine safety_of_badCount_le (k := 2 ^ 29) (e := 311950000) (by decide) (by decide)
    dom hn hF ?_ width
  intro u
  have ht : 761791824 ≤
      ⌈(1 - ((311950000 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ)) * (Fintype.card I : ℝ≥0)⌉₊ := by
    rw [agreement_ceiling_of_card_eq hn (by decide)]; decide
  exact (half_badCount_le _ hn ht hchar).trans (by decide)

section Literal
open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second
local instance : Fact P.Prime := ⟨prime_P⟩

/-- The named P2 smooth subgroup code, at every positive interleaving width. -/
theorem second_prime_half (width : ℕ) [NeZero width] :
    let C4 := (evalCode g (2 ^ 30) (2 ^ 29 - 1)) ^⋈ (Fin width)
    epsMCA (F := ZMod P) C4 ((311950000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤
      1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((311950001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤
        mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (2 ^ 29 - 1)]
  exact half_safety dom (Fintype.card_fin _) (by rw [ZMod.card]; decide)
    (by rw [ZMod.ringChar_zmod_n]; decide) width
end Literal

#print axioms half_badCount_le
#print axioms half_safety
#print axioms second_prime_half
end ArkLib.ProximityGap.Frontier.ReceivedLineOccupancyHalfSafety
