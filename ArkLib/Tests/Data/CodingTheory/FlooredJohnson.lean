/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Thomas Coratger

Adapted from Verified-zkEVM/ArkLib at 370f108738ec0cbf06ec4c561ce8e840f16d52dc.
-/

import ArkLib.Extensions.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.FlooredJohnson
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Acceptance cases for the floored Johnson count and the affine MCA estimate -/

namespace FlooredJohnsonTest

open Finset

/-- Two `3`-subsets of `Fin 5` that meet in one point. -/
private def triples : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {2, 3, 4}]

-- With `n = 5`, `A = 3`, `D = 1` and one member per label, the floored count is
-- `⌊5 · 2 / (9 - 5)⌋ · 1 = 2`. The two members meet this bound with equality.
example : (univ : Finset (Fin 2)).card ≤
    Fintype.card (Fin 5) * (3 - 1) / (3 * 3 - Fintype.card (Fin 5) * 1) * 1 :=
  card_le_div_mul_of_fiber_card_le_of_inter_card_le univ id triples (by decide) (by decide)
    (by decide) (by decide)

example : Fintype.card (Fin 5) * (3 - 1) / (3 * 3 - Fintype.card (Fin 5) * 1) * 1 = 2 := by
  decide

-- The real Johnson factor at the same parameters is `5/2`, so the floor is strictly smaller.
example : (2 : ℝ) < Fintype.card (Fin 5) * ((3 : ℝ) - (1 : ℕ)) /
    ((3 : ℝ) * 3 - Fintype.card (Fin 5) * (1 : ℕ)) * (1 : ℕ) := by
  norm_num

open ReedSolomon

private noncomputable instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

private theorem card_galoisField_2_2 : Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
  norm_num

/-- An embedding of `𝔽₄` into `𝔽₁₆`, which exists since `2 ∣ 4`. -/
private noncomputable def embed₄ : GaloisField 2 2 →+* GaloisField 2 4 :=
  (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
    (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]
        norm_num))).toRingHom

/-- The subfield `𝔽₄` as a 4-point domain in `𝔽₁₆`. -/
private noncomputable def domain₄ : GaloisField 2 2 ↪ GaloisField 2 4 :=
  ⟨embed₄, embed₄.injective⟩

/-- The challenge embedding `𝔽₄ ↪ 𝔽₁₆`, kept apart from the evaluation domain `domain₄`. -/
private noncomputable def challenge₄ : GaloisField 2 2 ↪ GaloisField 2 4 :=
  ⟨embed₄, embed₄.injective⟩

-- At `d = 0`, `B = 3`, `n = 4`, the persistent challenges from `𝔽₄` number at most
-- `⌊4 · 2 / 5⌋ · max 4 6 = 6`, below `|𝔽₄|² = 16`.
-- The real Johnson factor `8/5` would give only `48/5`.
open Classical in
example (f g : GaloisField 2 2 → GaloisField 2 4) :
    #{c : GaloisField 2 2 × GaloisField 2 2 | ∃ P,
      IsAffineExceptional domain₄ f g 0 3 1 (challenge₄ c.1) (challenge₄ c.2) P ∧
        IsAffinePersistent domain₄ f g 0 3 (challenge₄ c.1) (challenge₄ c.2) P} ≤ 6 := by
  have h := card_isAffineExceptional_persistent_map_le_floor domain₄ f g challenge₄ (d := 0)
    (A := 3) (B := 3) (by rw [card_galoisField_2_2]; decide)
  rw [card_galoisField_2_2] at h
  exact h.trans (by decide)

private theorem sqrt_degreeFraction : √((16 : ℝ) / 100) = 2 / 5 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

private noncomputable instance : Fintype (GaloisField 2 64) := Fintype.ofFinite _

private noncomputable instance : SampleableType (GaloisField 2 64) :=
  SampleableType.ofFintype _

private theorem field_card : Fintype.card (GaloisField 2 64) = 2 ^ 64 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 64 (by norm_num)]

/-- A 100-point domain in the field with `2^64` elements. -/
private noncomputable def largeDomain : Fin 100 ↪ GaloisField 2 64 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, field_card]; norm_num))

/-! ### The floored Johnson factor

At `d = 16`, `n = 100` and `η = 1/2`, the thresholds are `A = 90` and `B = 64`, and the budgets are
`m = 4`, `D = 42` and `M = 19`. The real Johnson factor is `4700/2396 ≈ 1.96`, and its floor is `1`.
-/

private theorem threshold_eq : affineThreshold 16 100 (1 / 2) = 90 := by
  simp only [affineThreshold, Nat.cast_ofNat]
  rw [sqrt_degreeFraction]
  norm_num

private theorem persistenceThreshold_eq : affinePersistenceThreshold 16 100 1 (1 / 2) = 64 := by
  simp only [affinePersistenceThreshold, Nat.cast_ofNat]
  rw [sqrt_degreeFraction]
  norm_num

private theorem multiplicity_eq : affineMultiplicity (1 / 2) = 4 := by
  simp only [affineMultiplicity]
  norm_num

private theorem yzBudget_eq : affineYZBudget 16 100 (1 / 2) = 42 := by
  have h : ⌈((4 : ℕ) + 1 / 2 : ℝ) ^ 2 / (3 * ((16 : ℕ) / (100 : ℕ) : ℝ))⌉₊ = 43 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  simp only [affineYZBudget, multiplicity_eq, h]

private theorem rootBudget_eq : affineRootBudget 16 100 1 (1 / 2) = 19 := by
  simp only [affineRootBudget, yzBudget_eq, multiplicity_eq, threshold_eq]
  decide

-- With the floor, the bound of Theorem 4.10 at `q = 2⁶⁴` is `(2⁶⁴ + N) / 2¹²⁸`, with
-- `N = D² + 4d²M²D³(n/(A - B))² < 2⁶³`, so it is below `3/2⁶⁵`.
open Classical in
private theorem largeDomain_error_lt_floor :
    affineMcaError largeDomain 16 90 1 < (3 : ENNReal) / 2 ^ 65 := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  have hP : AffineParams 16 (Fintype.card (Fin 100)) 1 (1 / 2) :=
    ⟨by norm_num, by simp, le_rfl, by norm_num, by rw [hsqrt]; norm_num, by simp; norm_num⟩
  have h := affineMcaError_le_of_interpolation_floor largeDomain (d := 16) (η := 1 / 2)
    (m := affineMultiplicity (1 / 2)) (D := affineYZBudget 16 (Fintype.card (Fin 100)) (1 / 2))
    (M := affineRootBudget 16 (Fintype.card (Fin 100)) 1 (1 / 2)) hP.one_le
    hP.degree_lt_length hP.pos hP.lt_one_sub (by simpa only [one_mul] using hP.surplus)
    hP.card_mul_add_lt_sq
  rw [Fintype.card_fin, threshold_eq, persistenceThreshold_eq, yzBudget_eq, rootBudget_eq,
    field_card] at h
  have hfloor : 100 * (64 - (16 + 1)) / (64 ^ 2 - 100 * (16 + 1)) *
      max (2 ^ 64) (Nat.choose 100 2) = 2 ^ 64 := by
    rw [Nat.choose_two_right, max_eq_left (by norm_num)]
    norm_num
  rw [hfloor] at h
  refine h.trans_lt ?_
  calc _ < ENNReal.ofReal ((3 : ℝ) / 2 ^ 65) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        norm_num
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

-- Without the floor, the persistent term alone is `(4700/2396) · 2⁶⁴/2¹²⁸`, above `3/2⁶⁵`.
-- So the bound above does not follow from the real Johnson factor.
example : (3 : ℝ) / 2 ^ 65 <
    (100 : ℝ) * ((64 : ℝ) - 16 - 1) / ((64 : ℝ) ^ 2 - 100 * (16 + 1)) *
      max ((2 : ℝ) ^ 64) ((Nat.choose 100 2 : ℕ) : ℝ) / ((2 : ℝ) ^ 64) ^ 2 := by
  rw [Nat.choose_two_right, max_eq_left (by norm_num)]
  norm_num

open scoped ProbabilityTheory in
-- The floored bound for each word pair under native uniform sampling.
open Classical in
example (f g : Fin 100 → GaloisField 2 64) :
    Pr{let c ← $ᵗ (GaloisField 2 64 × GaloisField 2 64)}[∃ P,
      IsAffineExceptional largeDomain f g 16 90 1 c.1 c.2 P] < (3 : ENNReal) / 2 ^ 65 :=
  (prob_isAffineExceptional_le largeDomain f g 16 90 1).trans_lt largeDomain_error_lt_floor

end FlooredJohnsonTest

run_cmd do
  for decl in [``Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le,
      ``ReedSolomon.card_isAffineExceptional_persistent_map_le_floor,
      ``ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation_floor,
      ``ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation_floor,
      ``ReedSolomon.affineMcaError_le_of_interpolation_floor] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
