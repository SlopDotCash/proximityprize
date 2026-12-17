/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.ConstantIndexGaussSumBound
import ArkLib.Research.ProximityGap.Frontier._R16UnconditionalIncidenceBound
import ArkLib.Research.ProximityGap.Frontier._S16L21ExtensionFieldBaseDomain

/-!
# Swarm 2026-12-16, lane 21: the wall holds for every subgroup of index at most four

For any finite field `F` (in particular the **base field** `𝔽_p`, `p = 3·2^30 + 1`, where the
length-`2^30` smooth domain `μ_{2^30}` is the index-3 subgroup of cubes) and any multiplicative
character `χ` of order `m ∈ {2, 3, 4}`, the kernel subgroup `G_χ` satisfies the repository's wall

  `WallHolds G_χ := ∀ r, DCEnergyBound G_χ r`   (with `q = |F|`).

Composition of three facts:
* in-tree `ConstantIndexGaussSum.eta_constIndex_norm_le`: `‖η_b(G_χ)‖ ≤ ((m−1)√q+1)/m` (Gauss sums);
* in-tree `_R16UnconditionalIncidenceBound.orderOf_mul_card_Gchi`: `m·|G_χ| = q − 1`;
* lane 21 `constIndex_bound_sq_le_three` (`((m−1)√q+1)/m)² ≤ 3(q−1)/m` for `m ≤ 4`, `q ≥ 16`) and
  `dcEnergyBound_of_normSq_le_three` (`‖η_b‖² ≤ 3|G|` for all `b ≠ 0` ⟹ every rung).

This is a statement about the field in which `G_χ` is a subgroup. It says nothing about the
repository's production prime fields (index `2^128`), and over an extension `𝔽_{p^e}` the same
subgroup violates the wall (`not_dcEnergyBound_of_subfield`). The moment tower itself is already
in-tree (`_BGKConstIndexMomentTower.etaMomentTower_constIndex`); the new point is closing it into
`DCEnergyBound` at every rung, which needs `M_m ≤ 3|G_χ|`, true exactly for `m ≤ 4`.
-/

set_option autoImplicit false

open ArkLib.ProximityGap.SubgroupGaussSumSecondMoment
open ArkLib.ProximityGap.ConstantIndexGaussSum
open ArkLib.ProximityGap.DCEnergyCorrection

namespace ArkLib.ProximityGap.Frontier.S16L21

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The wall for index `≤ 4`.** If `χ` has order `2 ≤ m ≤ 4` and `|F| ≥ 16`, then
`DCEnergyBound (Gchi χ) r` holds for every `r`. -/
theorem dcEnergyBound_constIndex_le_four {χ : MulChar F ℂ} {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) (hm2 : 2 ≤ orderOf χ) (hm4 : orderOf χ ≤ 4)
    (hq : 16 ≤ Fintype.card F) (r : ℕ) : DCEnergyBound (Gchi χ) r := by
  refine dcEnergyBound_of_normSq_le_three hψ (Gchi χ) (fun b hb => ?_) r
  have hη := eta_constIndex_norm_le (χ := χ) hψ hb hm2
  have hsq := constIndex_bound_sq_le_three (orderOf χ) hm2 hm4 (Fintype.card F : ℝ)
    (by exact_mod_cast hq)
  have hcard := ArkLib.ProximityGap.Frontier.R16UnconditionalIncidenceBound.orderOf_mul_card_Gchi
    (χ := χ) hm2
  have hmpos : (0 : ℝ) < orderOf χ := by exact_mod_cast (by omega : 0 < orderOf χ)
  have hq1 : (1 : ℕ) ≤ Fintype.card F := by omega
  have hG : ((Fintype.card F : ℝ) - 1) / orderOf χ = (Gchi χ).card := by
    rw [div_eq_iff hmpos.ne']
    have : ((orderOf χ * (Gchi χ).card : ℕ) : ℝ) = ((Fintype.card F - 1 : ℕ) : ℝ) := by
      rw [hcard]
    push_cast [Nat.cast_sub hq1] at this
    linarith
  calc ‖eta ψ (Gchi χ) b‖ ^ 2
      ≤ ((((orderOf χ : ℝ) - 1) * Real.sqrt (Fintype.card F : ℝ) + 1) / orderOf χ) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hη 2
    _ ≤ 3 * ((Fintype.card F : ℝ) - 1) / orderOf χ := hsq
    _ = 3 * (Gchi χ).card := by rw [mul_div_assoc, hG]

end ArkLib.ProximityGap.Frontier.S16L21

#print axioms ArkLib.ProximityGap.Frontier.S16L21.dcEnergyBound_constIndex_le_four
