/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger

Adapted from Verified-zkEVM/ArkLib
  #1832 at 5a8126f0384380c9ca4cafd86b8ef34e729c055d
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Probability

/-! # Monotonicity at a fixed agreement threshold -/

@[expose] public section

namespace ReedSolomon

open Polynomial CoreDefinitions LinearCode Finset
open scoped ProbabilityTheory

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι]

section Sampling

variable [Fintype F] [SampleableType F]

omit [DecidableEq F] [Fintype F] in
/-- On a nonempty domain of size `n`, agreement on `A` coordinates corresponds to radius
`1 - A / n`. If radius `δ` requires at most `A` agreements, its affine-line MCA error bounds
the error at that threshold. -/
theorem mcaError_affineLine_le_of_agreement (domain : ι ↪ F) (k : ℕ) {A : ℕ} {δ : ℝ}
    (hn : 0 < Fintype.card ι) (hA : (1 - δ) * Fintype.card ι ≤ A) :
    mcaError (AffineLineGenerator F) (code domain k) (1 - (A : ℝ) / Fintype.card ι) ≤
      mcaError (AffineLineGenerator F) (code domain k) δ := by
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  exact mcaError_mono _ _ (sub_le_comm.mp ((le_div_iff₀ hn').mpr hA))

end Sampling

end ReedSolomon
