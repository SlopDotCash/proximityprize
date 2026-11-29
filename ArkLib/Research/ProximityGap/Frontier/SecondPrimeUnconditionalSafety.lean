/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LogarithmicComponentCap
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeRatesAssembly
import ArkLib.Research.ProximityGap.Frontier.ThreeHeadSuccessorAssembly

/-! # Unconditional second-prime and three-head successor MCA safety

Combines the unconditional logarithmic-derivation nonlinear component cap
(`LogarithmicComponentCap.logarithmic_component_cap : NonlinearComponentCap logDerivPrice`)
with the Packet L4c assembly theorems (`SecondPrimeEighthAssembly`, `SecondPrimeRatesAssembly`,
`ThreeHeadSuccessorAssembly`), each of which was conditional only on that cap. Every proof below
is that single application; no new mathematics is introduced here. The five Packet L4c MCA
statements thereby lose their `NonlinearComponentCap` hypothesis (zero `sorry`, zero custom
axioms):

1. Rate `1/8`: `epsMCA ≤ 1/2^128` at `671,088,639 / 2^30`, `671,088,640 / 2^30 ≤ mcaDeltaStar`.
2. Rate `1/4`: `epsMCA ≤ 1/2^128` at `525,150,000 / 2^30`, `525,150,001 / 2^30 ≤ mcaDeltaStar`.
3. Rate `1/2`: `epsMCA ≤ 1/2^128` at `306,780,000 / 2^30`, `306,780,001 / 2^30 ≤ mcaDeltaStar`.
4. `ThreeHeadResidualSecant`: `715,827,878 / 2^30 ≤ mcaDeltaStar ≤ 715,827,882 / 2^30` for all
   `2 ≤ K ≤ 76,695,848`.
5. `ThreeHeadSuccessorIncidence` (all 10 rows):
   `(successorTable r).2 / 2^30 ≤ mcaDeltaStar ≤ 715,827,882 / 2^30` for all `r : Fin 10` and
   `2 ≤ K ≤ (successorTable r).1` (up to `K = 77,807,386`).

## Hypotheses that remain

The parameter hypotheses of the assemblies are unchanged. Items 1–3 hold for every injective
length-`2^30` domain over a finite field with `2^31 * 2^128 ≤ |F|` and characteristic above
`72,477,573,270` (rate `1/8`), `253,449,422,646` (rate `1/4`) and `386,548,759,260` (rate `1/2`).
Items 4–5 require `|F| / 2^128 = 2^31` exactly (natural-number division) and characteristic above
`8,589,934,644`. The `second_prime_*` theorems discharge all of these for the literal
`PrizeShapePrimeP30Second` subgroup codes.

## What this does and does not improve

Items 1–3 are lower bounds on `mcaDeltaStar`; no first failing error count is determined. The
rate-`1/8` value `671,088,640` is the lower end of the second-prime bracket whose upper end is the
failure witness of `EighthTransverseAttack`. The rate-`1/4` and rate-`1/2` values are the Packet
L4c floors, which are weaker than the written (not kernel-checked) second-prime floors recorded in
`docs/research/proximity-gap/full-prize-review.md`. Items 4–5 are new only for dimensions
`2^26 < K ≤ 77,807,386`, which lie strictly between the prize rates `1/16` and `1/8`: for
`2 ≤ K ≤ 2^26` the exact value `mcaDeltaStar = 715,827,882 / 2^30` at this budget is already
`DimensionThreeHeadWindow.classification`, under a weaker characteristic bound.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SecondPrimeUnconditionalSafety

open Code
open _root_.ProximityGap _root_.ProximityGap.MCAThresholdLedger
open ArkLib.ProximityGap.Frontier.LogarithmicComponentCap
open ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly
open ArkLib.ProximityGap.Frontier.SecondPrimeRatesAssembly
open ArkLib.ProximityGap.Frontier.ThreeHeadSuccessorReduction
open ArkLib.ProximityGap.Frontier.ThreeHeadSuccessorAssembly
open scoped NNReal ENNReal

section GeneralFields

variable {I F : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F]

/-- Unconditional rate-`1/8` (`671,088,639` safe, `671,088,640 / 2^30 ≤ mcaDeltaStar`) safety
for every injective length-`2^30` domain and every positive interleaving width. -/
theorem eighth_safety_unconditional
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 16 - 2) * (6 * 402653185 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 27) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((671088639 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((671088640 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) :=
  eighth_safety logarithmic_component_cap dom hn hF hchar width

/-- Unconditional rate-`1/4` (`525,150,000` safe, `525,150,001 / 2^30 ≤ mcaDeltaStar`) safety
for every injective length-`2^30` domain and every positive interleaving width. -/
theorem quarter_safety_unconditional
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 22 - 2) * (11 * 548591824 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 28) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((525150000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((525150001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) :=
  quarter_safety logarithmic_component_cap dom hn hF hchar width

/-- Unconditional rate-`1/2` (`306,780,000` safe, `306,780,001 / 2^30 ≤ mcaDeltaStar`) safety
for every injective length-`2^30` domain and every positive interleaving width. -/
theorem half_safety_unconditional
    (dom : I ↪ F) (hn : Fintype.card I = 2 ^ 30)
    (hF : 2 ^ 31 * 2 ^ 128 ≤ Fintype.card F)
    (hchar : (2 * 19 - 2) * (14 * 766961824 - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (2 ^ 29) : Set (I → F)) ^⋈ (Fin width)
    epsMCA (F := F) C ((306780000 : ℝ≥0) / (2 ^ 30 : ℕ)) ≤ 1 / (2 : ℝ≥0∞) ^ 128 ∧
      ((306780001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) :=
  half_safety logarithmic_component_cap dom hn hF hchar width

/-- Unconditional `ThreeHeadResidualSecant` bracket for every `2 ≤ K ≤ 76,695,848`, every
injective length-`2^30` domain, and every positive interleaving width. -/
theorem residual_secant_bracket_unconditional
    {K : ℕ} (hKlo : 2 ≤ K) (hKhi : K ≤ 76695848)
    (dom : I ↪ F) (hn : Fintype.card I = N)
    (hB : Fintype.card F / 2 ^ 128 = 2147483648)
    (hchar : (2 * 7 - 2) * (2 * tMin - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom K : Set (I → F)) ^⋈ (Fin width)
    ((715827878 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) ∧
      mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) ≤ ((715827882 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) :=
  residual_secant_bracket logarithmic_component_cap hKlo hKhi dom hn hB hchar width

/-- Unconditional ten-row `ThreeHeadSuccessorIncidence` bracket for every row `r : Fin 10`,
every `2 ≤ K ≤ (successorTable r).1`, every injective length-`2^30` domain, and every positive
interleaving width. -/
theorem successor_table_bracket_unconditional
    (r : Fin 10) {K : ℕ} (hKlo : 2 ≤ K) (hKhi : K ≤ (successorTable r).1)
    (dom : I ↪ F) (hn : Fintype.card I = N)
    (hB : Fintype.card F / 2 ^ 128 = 2147483648)
    (hchar : (2 * 7 - 2) * (2 * tMin - 1) < ringChar F)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom K : Set (I → F)) ^⋈ (Fin width)
    ((successorTable r).2 : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) ∧
      mcaDeltaStar (F := F) C (1 / (2 : ℝ≥0∞) ^ 128) ≤ ((715827882 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) :=
  successor_table_bracket logarithmic_component_cap r hKlo hKhi dom hn hB hchar width

end GeneralFields

section SecondPrimeLiteral

open ArkLib.ProximityGap.KKH26 ArkLib.ProximityGap.PrizeShapePrimeP30Second

local instance : Fact P.Prime := ⟨prime_P⟩

private theorem second_prime_budget_eq : Fintype.card (ZMod P) / 2 ^ 128 = 2147483648 := by
  rw [ZMod.card]; decide

private theorem second_prime_ringChar_eq : ringChar (ZMod P) = P := ZMod.ringChar_zmod_n P

/-- Unconditional literal `PrizeShapePrimeP30Second` rate `1/8`, `1/4`, and `1/2` MCA lower bounds
at every positive interleaving width. -/
theorem second_prime_three_rates_unconditional (width : ℕ) [NeZero width] :
    let C8 := (evalCode g (2 ^ 30) (2 ^ 27 - 1)) ^⋈ (Fin width)
    let C4 := (evalCode g (2 ^ 30) (2 ^ 28 - 1)) ^⋈ (Fin width)
    let C2 := (evalCode g (2 ^ 30) (2 ^ 29 - 1)) ^⋈ (Fin width)
    ((671088640 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := ZMod P) C8 (1 / (2 : ℝ≥0∞) ^ 128) ∧
    ((525150001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := ZMod P) C4 (1 / (2 : ℝ≥0∞) ^ 128) ∧
    ((306780001 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := ZMod P) C2 (1 / (2 : ℝ≥0∞) ^ 128) :=
  second_prime_three_rates logarithmic_component_cap width

/-- Unconditional literal `PrizeShapePrimeP30Second` `ThreeHeadResidualSecant` bracket for every
`2 ≤ K ≤ 76,695,848` and every positive interleaving width. -/
theorem second_prime_residual_secant_unconditional
    {K : ℕ} (hKlo : 2 ≤ K) (hKhi : K ≤ 76695848) (width : ℕ) [NeZero width] :
    let C := (evalCode g (2 ^ 30) (K - 1)) ^⋈ (Fin width)
    ((715827878 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := ZMod P) C (1 / (2 : ℝ≥0∞) ^ 128) ∧
      mcaDeltaStar (F := ZMod P) C (1 / (2 : ℝ≥0∞) ^ 128) ≤ ((715827882 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (K - 1),
    show K - 1 + 1 = K by omega]
  exact residual_secant_bracket_unconditional hKlo hKhi dom (Fintype.card_fin _)
    second_prime_budget_eq (by rw [second_prime_ringChar_eq]; decide) width

/-- Unconditional literal `PrizeShapePrimeP30Second` ten-row `ThreeHeadSuccessorIncidence` bracket
for every row `r : Fin 10`, every `2 ≤ K ≤ (successorTable r).1`, and every positive width. -/
theorem second_prime_successor_table_unconditional
    (r : Fin 10) {K : ℕ} (hKlo : 2 ≤ K) (hKhi : K ≤ (successorTable r).1)
    (width : ℕ) [NeZero width] :
    let C := (evalCode g (2 ^ 30) (K - 1)) ^⋈ (Fin width)
    ((successorTable r).2 : ℝ≥0) / (2 ^ 30 : ℕ) ≤ mcaDeltaStar (F := ZMod P) C (1 / (2 : ℝ≥0∞) ^ 128) ∧
      mcaDeltaStar (F := ZMod P) C (1 / (2 : ℝ≥0∞) ^ 128) ≤ ((715827882 : ℕ) : ℝ≥0) / (2 ^ 30 : ℕ) := by
  have hg := KKH26RegimeSplit.ne_zero_of_orderOf_eq orderOf_g
  let dom := KKH26RegimeSplit.powDomain g orderOf_g hg
  dsimp only
  rw [KKH26RegimeSplit.evalCode_eq_reedSolomon g orderOf_g hg (K - 1),
    show K - 1 + 1 = K by omega]
  exact successor_table_bracket_unconditional r hKlo hKhi dom (Fintype.card_fin _)
    second_prime_budget_eq (by rw [second_prime_ringChar_eq]; decide) width

end SecondPrimeLiteral

#print axioms eighth_safety_unconditional
#print axioms quarter_safety_unconditional
#print axioms half_safety_unconditional
#print axioms residual_secant_bracket_unconditional
#print axioms successor_table_bracket_unconditional
#print axioms second_prime_three_rates_unconditional
#print axioms second_prime_residual_secant_unconditional
#print axioms second_prime_successor_table_unconditional

end ArkLib.ProximityGap.Frontier.SecondPrimeUnconditionalSafety
