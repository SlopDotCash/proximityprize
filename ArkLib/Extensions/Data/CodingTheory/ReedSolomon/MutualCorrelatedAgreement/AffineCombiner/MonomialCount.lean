/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger

Adapted from Verified-zkEVM/ArkLib at 22e8fff9e4704312aacc3d6a2c2d4a4f0f78e4e7.
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.InterpolationParams

/-! # Monomial support with inclusive bounds -/

@[expose] public section

namespace ReedSolomon

open Polynomial.SymbolicInterpolation

/-- For `M ≤ D`, the monomials `Z^j X^i Y^t` with `j ≤ M`, `i < N - d j` and `t ≤ D - j` number
`∑_{j ≤ M} (N - d j)(D - j + 1)`, with subtraction in `ℕ`. -/
theorem card_monomialSupport_succ {d M D : ℕ} (N : ℕ) (hMD : M ≤ D) :
    (monomialSupport d N (M + 1) (D + 1)).card =
      ∑ j ∈ Finset.range (M + 1), (N - d * j) * (D - j + 1) := by
  rw [card_monomialSupport]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show D + 1 - j = D - j + 1 by omega]

end ReedSolomon
