/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L07BilinearSzTDepthFiveConsumer

/-!
# S16L07: the bilinear Szemerédi–Trotter route has an absolute constant ceiling at production

Companion to `_S16L07BilinearSzTDepthFiveConsumer.lean`.  The main branch of that chain gives
`T₅⁴ ≤ C³ n²⁴ T₂³`.  Since every finite `Γ` has `T₂ ≥ |Γ|²` (`T2_ge_card_sq`: each sum
representation count is a natural number, so `Σ r₂² ≥ Σ r₂ = n²`), the chain can never certify
production depth five once the incidence constant is large:

* `bilinear_chain_constant_ceiling`: for **every** `Γ` with `|Γ| = 2^30` and every `C ≥ 2^15`,
  the main-branch output exceeds the depth-five Wick share.  (Exact ceiling `C < 2^{14.43}`
  even with `T₂` replaced by its absolute minimum `n²`; with the true value `T₂ ≈ 3n²` for
  `μ_{2^30}` at prize primes, `C < 2^{12.8}`; probe Part G.)
* `lewko_constant_energy_threshold`: with Lewko's main-term constant (`K = 3`, `C = K³ = 27`,
  the best conceivable log-free transfer), any pair-energy input `T₂ ≥ 2^70` fails.  The needed
  `T₂ < 2^{69.68} = n^{2.32}` is far beyond every proved subgroup energy exponent
  (HBK `5/2`; Schoen–Shkredov/Shkredov `22/9`, `32/13`, all with polylog factors).

What Lewko's theorem (arXiv 2609.27023; main inequality checked, see the lane report) actually
yields for Γ-invariant weights is a dyadically **logged** bilinear bound, with effective
`K ≈ 12·(a·b)^{1/3}` for `a, b` the numbers of weight levels; at production `a ≈ 84`,
`b ≈ 114` give `C ≈ 2^{24}` — above the ceiling by `2^9.5`, independently of any energy input.
So the route needs a genuinely new, log-free weighted incidence theorem with constant
`≤ 2^{12.8}` **and** a pair-energy bound near the truth.  Neither is available.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxRecDepth 200000

namespace ArkLib.ProximityGap.Frontier.S16L07BilinearConstantCeiling

open Finset
open ArkLib.ProximityGap.Frontier.S16L07BilinearSzTDepthFiveConsumer

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every finite set has pair energy at least `|Γ|²`. -/
theorem T2_ge_card_sq (Γ : Finset F) : Γ.card ^ 2 ≤ T2 Γ := by
  rw [← l1_r2]
  unfold T2 l2sq l1
  exact Finset.sum_le_sum fun x _ => Nat.le_self_pow (by norm_num) _

theorem kernel_ceiling :
    wick5 ^ 4 < (2 ^ 15) ^ 3 * (2 ^ 30) ^ 24 * ((2 ^ 30) ^ 2) ^ 3 * cap5 ^ 4 := by
  rw [cap5, ArkLib.ProximityGap.Frontier.G103CenteredTripleDepthFiveConsumer.choose_110_5]
  decide

/-- **Absolute ceiling.**  No incidence constant `C ≥ 2^15` lets the bilinear chain certify
production depth five, for any `Γ` of size `2^30`, whatever the pair energy. -/
theorem bilinear_chain_constant_ceiling (Γ : Finset F) (hcard : Γ.card = 2 ^ 30)
    {C : ℕ} (hC : 2 ^ 15 ≤ C) :
    wick5 ^ 4 < C ^ 3 * (2 ^ 30) ^ 24 * T2 Γ ^ 3 * cap5 ^ 4 := by
  have hT := T2_ge_card_sq Γ
  rw [hcard] at hT
  calc wick5 ^ 4 < (2 ^ 15) ^ 3 * (2 ^ 30) ^ 24 * ((2 ^ 30) ^ 2) ^ 3 * cap5 ^ 4 :=
        kernel_ceiling
    _ ≤ C ^ 3 * (2 ^ 30) ^ 24 * T2 Γ ^ 3 * cap5 ^ 4 := by gcongr

theorem kernel_lewko : wick5 ^ 4 < 27 ^ 3 * (2 ^ 30) ^ 24 * (2 ^ 70) ^ 3 * cap5 ^ 4 := by
  rw [cap5, ArkLib.ProximityGap.Frontier.G103CenteredTripleDepthFiveConsumer.choose_110_5]
  decide

/-- **Lewko-constant threshold.**  With main-term constant `C ≥ 27` (`K = 3`), every pair-energy
input `T ≥ 2^70 ≈ n^{2.33}` leaves the chain above the depth-five budget. -/
theorem lewko_constant_energy_threshold {C T : ℕ} (hC : 27 ≤ C) (hT : 2 ^ 70 ≤ T) :
    wick5 ^ 4 < C ^ 3 * (2 ^ 30) ^ 24 * T ^ 3 * cap5 ^ 4 := by
  calc wick5 ^ 4 < 27 ^ 3 * (2 ^ 30) ^ 24 * (2 ^ 70) ^ 3 * cap5 ^ 4 := kernel_lewko
    _ ≤ C ^ 3 * (2 ^ 30) ^ 24 * T ^ 3 * cap5 ^ 4 := by gcongr

end ArkLib.ProximityGap.Frontier.S16L07BilinearConstantCeiling

/-! ## Axiom audit -/
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearConstantCeiling.T2_ge_card_sq
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearConstantCeiling.bilinear_chain_constant_ceiling
#print axioms ArkLib.ProximityGap.Frontier.S16L07BilinearConstantCeiling.lewko_constant_energy_threshold
