/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorLossless
import ArkLib.Research.ProximityGap.Frontier.McaProjectionProduction

/-!
# Arbitrary-generator exactness on the certified production RS grids

The existing scalar MCA certificates at length `2^30` now imply exact interleaving
invariance for every generator, including seed spaces larger than the field.
This applies at rates 1/2, 1/4, 1/8, 1/16 through 332964310, 575795696,
738374265, 846719714 errors, respectively. These scalar bounds are inherited;
this file proves no new numerical scalar cutoff.
-/

namespace ProximityGap.OperationalGeneratorProduction

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

variable {p : ℕ} [Fact p.Prime]

/-- Every generator has exactly the same operational error at every nonempty row
width throughout the existing certified four-rate MCA interval. The grid can be
any injection; smoothness and a bound on seed cardinality are not required. -/
theorem mcaError_interleaved_eq
    {S ℓ κ : Type} [SampleableType S] [Fintype ℓ] [Nonempty κ]
    (hlo : BlsScalarSubgroup.P ≤ p) (grid : Fin (2^30) ↪ ZMod p) (j : Fin 4)
    (G : Generator S ℓ (ZMod p)) {δ : ℝ}
    (hδ : δ ≤ (gridPt (ι := Fin (2^30)) (McaProjectionProduction.mcaRadius j) : ℝ)) :
    let C := ReedSolomon.code grid (prizeDimension (ι := Fin (2^30)) j)
    mcaError G (C^⋈κ) δ = mcaError G C δ := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  apply OperationalGeneratorLossless.mcaError_interleaved_eq_of_line_lt_one
  have hline := McaProjectionProduction.mca_lt_one hlo grid j
  rw [epsMCA_eq_mcaError] at hline
  exact (mcaError_mono _ _ hδ).trans_lt hline

#print axioms mcaError_interleaved_eq

end ProximityGap.OperationalGeneratorProduction
