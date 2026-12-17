/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1832 at 5a8126f0384380c9ca4cafd86b8ef34e729c055d
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Probability
public import
  ArkLib.Extensions.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Probability

/-! # Johnson bounds at agreement thresholds -/

@[expose] public section

namespace ReedSolomon

open Polynomial HiddenDerivative CoreDefinitions LinearCode

section AgreementThreshold

variable {F ι : Type} [Field F] [Fintype F] [SampleableType F] [Fintype ι]

/-- On any evaluation domain of size `n`, a threshold `A ≥ (√(D / n) + η) n` gives the
Johnson affine-line MCA bound at radius `1 - A / n`. The exception count uses the rounded
threshold `⌈(√(D / n) + η) n⌉₊`. -/
theorem mcaError_affineLine_johnson_le_of_agreement (domain : ι ↪ F) {D A : ℕ} {η : ℝ}
    (hη : 0 < η) (hD : 1 ≤ D) (hDn : D ≤ Fintype.card ι - 2)
    (hA : johnsonAgreement (Fintype.card ι) D η * Fintype.card ι ≤ A) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) (1 - (A : ℝ) / Fintype.card ι) ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount (Fintype.card ι) D
        ⌈johnsonAgreement (Fintype.card ι) D η * Fintype.card ι⌉₊ η / Fintype.card F)) := by
  let e := (Fintype.equivFin ι).symm
  let domain' := e.toEmbedding.trans domain
  refine (mcaError_affineLine_le_of_agreement domain (D + 1) (A := A)
    (δ := 1 - johnsonAgreement (Fintype.card ι) D η) (by omega)
    (by rwa [sub_sub_cancel])).trans ?_
  rw [← mcaError_comp_equiv (AffineLineGenerator F) (code domain (D + 1))
    (code domain' (D + 1)) e (mem_code_comp_equiv e domain (D + 1))]
  exact mcaError_affineLine_johnson_le domain' hD hDn hη

/-- If `D n < A²`, then `η = A / n - √(D / n)` is positive. At this largest admissible
slack the Johnson threshold is exactly `A`, and the affine-line MCA error at radius
`1 - A / n` is at most `min 1 (johnsonExceptionCount n D A η / |F|)`. -/
theorem mcaError_affineLine_johnson_le_of_sq (domain : ι ↪ F) {D A : ℕ}
    (hD : 1 ≤ D) (hDn : D + 2 ≤ Fintype.card ι) (hsq : D * Fintype.card ι < A ^ 2) :
    mcaError (AffineLineGenerator F) (code domain (D + 1)) (1 - (A : ℝ) / Fintype.card ι) ≤
      min 1 (ENNReal.ofReal (johnsonExceptionCount (Fintype.card ι) D A
        ((A : ℝ) / Fintype.card ι - √(johnsonRhoMinus (Fintype.card ι) D)) / Fintype.card F)) := by
  let n := Fintype.card ι
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by simp [h] at hsq
  have hAn : (0 : ℝ) < (A : ℝ) / n := div_pos (by exact_mod_cast hA) hn
  have hη : 0 < (A : ℝ) / n - √(johnsonRhoMinus n D) := by
    rw [sub_pos, Real.sqrt_lt' hAn, johnsonRhoMinus, div_pow,
      div_lt_div_iff₀ hn (by positivity)]
    have h : (D : ℝ) * n < (A : ℝ) ^ 2 := by exact_mod_cast hsq
    nlinarith
  have heq : johnsonAgreement n D ((A : ℝ) / n - √(johnsonRhoMinus n D)) * n = A := by
    rw [johnsonAgreement, add_sub_cancel, div_mul_cancel₀ _ hn.ne']
  have h := mcaError_affineLine_johnson_le_of_agreement domain hη hD (by omega) heq.le
  dsimp only [n] at heq
  rwa [heq, Nat.ceil_natCast] at h

end AgreementThreshold

end ReedSolomon
