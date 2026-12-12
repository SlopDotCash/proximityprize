/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracketV3
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeCeilings

/-!
# Sponsor-regime bracket, fourth version

This file combines the version-3 list floors (`SponsorRegimeBracketV3`, capped and truncated
order-three hidden-derivative interpolation) with the rate-`1/2` two-anchor ceiling of
`SponsorRegimeCeilings` (`524,287,992` errors for lists and line MCA, every prime `p < 2^255`).

* `bls255_bracket_v4`: for every prime `P_BLS ≤ p < 2^255`, every smooth domain
  `D : Fin (2^30) ↪ ZMod p`, every rate and every positive width, the list answer lies in
  `[blsListFloor j, ceiling255 j]` and the MCA answer in `[blsMcaFloor j, ceiling255 j]`. In rate
  order the list brackets are `[344324637, 524287992]`, `[590526858, 796917761]`,
  `[753349118, 931135489]` and `[859955370, 1002438657]`.
* `domain30_bracket_v4`: the same bracket on the explicit order-`2^30` subgroup of the
  BLS12-381 scalar field, with no hypotheses left.

For `2^255 ≤ p < 2^256` the version-3 theorems `bls_bracket_v3` and `prime255_bracket_v3` stand.
-/

namespace ProximityGap.SponsorRegimeBracketV4

open Code CoreDefinitions ProximityPrize Finset
open scoped NNReal ENNReal BigOperators

/-- Ceilings for `P_BLS ≤ p < 2^255`, in rate order: the rate-`1/2` entry is the two-anchor
ceiling of `SponsorRegimeCeilings`, the others are the version-2 ceilings. -/
def ceiling255 : Fin 4 → ℕ := ![524287992, 796917761, 931135489, 1002438657]

/-- The new ceilings never exceed the version-2 ceilings. -/
theorem ceiling255_le (j : Fin 4) : ceiling255 j ≤ SponsorRegimeBracketV2.listCeiling j := by
  fin_cases j <;> decide

/-- Away from rate `1/2` the ceilings are the version-2 ones. -/
theorem ceiling255_of_ne (j : Fin 4) (hj : j ≠ 0) :
    ceiling255 j = SponsorRegimeBracketV2.listCeiling j := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

/-- The rate-`1/2` gain over the version-2 ceiling. -/
theorem gain_half : SponsorRegimeBracketV2.listCeiling 0 = ceiling255 0 + 9 := by decide

section Prize

variable {p : ℕ} [Fact p.Prime]

/-- **Sponsor-regime bracket, `P_BLS ≤ p < 2^255`, fourth version.** -/
theorem bls255_bracket_v4 (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 255)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      SponsorRegimeBracketV3.blsListFloor j ≤ e.val ∧ e.val ≤ ceiling255 j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ ceiling255 j) := by
  have hhi' : p < 2 ^ 256 := hhi.trans (by norm_num)
  obtain ⟨⟨e, he, hfl, hce⟩, ⟨e', he', hfl', hce'⟩⟩ :=
    SponsorRegimeBracketV3.bls_bracket_v3 hlo hhi' D j width
  by_cases hj : j = 0
  · subst hj
    obtain ⟨⟨f, hf, -, hle⟩, ⟨f', hf', -, hle'⟩⟩ :=
      SponsorRegimeCeilings.bls255_half_bracket hlo hhi D width
    have h1 : e = f := Option.some_injective _ (he.symm.trans hf)
    have h2 : e' = f' := Option.some_injective _ (he'.symm.trans hf')
    subst h1 h2
    exact ⟨⟨e, he, hfl, hle⟩, ⟨e', he', hfl', hle'⟩⟩
  · rw [ceiling255_of_ne j hj]
    refine ⟨⟨e, he, hfl, hce⟩, ⟨e', he', hfl', ?_⟩⟩
    simpa [SponsorRegimeBracketV2.mcaCeiling_eq_listCeiling] using hce'

/-- **Non-vacuity.** The fourth-version bracket on the explicit order-`2^30` subgroup of the
BLS12-381 scalar field. -/
theorem domain30_bracket_v4 (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      SponsorRegimeBracketV3.blsListFloor j ≤ e.val ∧ e.val ≤ ceiling255 j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ ceiling255 j) :=
  bls255_bracket_v4 le_rfl SponsorRegimeCeilings.bls_lt SponsorRegimeBracket.domain30 j width

end Prize

end ProximityGap.SponsorRegimeBracketV4

#print axioms ProximityGap.SponsorRegimeBracketV4.bls255_bracket_v4
#print axioms ProximityGap.SponsorRegimeBracketV4.domain30_bracket_v4
#print axioms ProximityGap.SponsorRegimeBracketV4.gain_half
