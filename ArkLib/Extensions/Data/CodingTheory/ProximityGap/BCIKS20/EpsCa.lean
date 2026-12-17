/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nishimwe Prince

Adapted from Verified-zkEVM/ArkLib
  #1832 at 5a8126f0384380c9ca4cafd86b8ef34e729c055d
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
public import
  ArkLib.Extensions.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Probability

/-! # Unique-decoding bound at an agreement threshold -/

@[expose] public section

namespace ProximityGap

open NNReal Code CoreDefinitions
open scoped BigOperators ProbabilityTheory

section UniqueDecodingRegime

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] in
/-- For Reed–Solomon polynomials of degree at most `d` on `n ≥ d + 2` points, an agreement
threshold `A` with `n + d < 2 A` puts the radius `1 - A / n` in the unique-decoding range.
The affine-line MCA error is then at most `n / |F|`. -/
theorem rs_mcaError_le_of_unique_agreement (domain : ι ↪ F) {d A : ℕ}
    (hA : Fintype.card ι + d < 2 * A) (hdn : d + 2 ≤ Fintype.card ι) :
    mcaError (AffineLineGenerator F) (ReedSolomon.code domain (d + 1))
        (1 - (A : ℝ) / Fintype.card ι) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) / Fintype.card F) := by
  classical
  let n := Fintype.card ι
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let δ := ((1 : ℝ≥0) - (d + 1 : ℕ) / n) / 2
  have hrel : relativeUniqueDecodingRadius (ι := ι) (F := F)
      (C := ReedSolomon.code domain (d + 1)) = δ :=
    ReedSolomon.relativeUniqueDecodingRadius_RS_eq (by omega)
  have hfrac : ((d + 1 : ℕ) : ℝ≥0) / n < 1 :=
    (div_lt_one (by exact_mod_cast hn : (0 : ℝ≥0) < n)).mpr
      (by exact_mod_cast (by omega : d + 1 < n))
  have hpos : 0 < δ := div_pos (tsub_pos_of_lt hfrac) two_pos
  have hbound : (1 - (δ : ℝ)) * n ≤ A := by
    have hδ : (δ : ℝ) = (1 - ((d : ℝ) + 1) / n) / 2 := by
      unfold δ
      rw [NNReal.coe_div, NNReal.coe_sub hfrac.le]
      simp
    have h : (n : ℝ) + d + 1 ≤ 2 * A := by exact_mod_cast (by omega : n + d + 1 ≤ 2 * A)
    rw [hδ]
    field_simp
    linarith
  refine (ReedSolomon.mcaError_affineLine_le_of_agreement domain (d + 1) hn hbound).trans
    ((rs_mcaError_le_of_le_relUDR hpos hrel.ge).trans_eq ?_)
  rw [ENNReal.ofReal, Real.toNNReal_div (Nat.cast_nonneg _), Real.toNNReal_natCast,
    Real.toNNReal_natCast]

end UniqueDecodingRegime

end ProximityGap
