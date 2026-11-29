/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.MCAConjectureRefutation
import ArkLib.Research.ProximityGap.Collapse
import ArkLib.Research.ProximityGap.JointDyadicCeilings
import ArkLib.Research.ProximityGap.Frontier.BoundaryFullMass
import ArkLib.Research.ProximityGap.Frontier.BoundaryPairSeparation
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerMcaDescent
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Probability
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Refutation of the draft §4.5 MCA conjecture `GrandChallenges.mcaConjecture`, and the radius-one
predicate `continuousMcaPrize`

The "conjecture resolution" of the module name refers only to the Lean proposition
`ProximityGap.GrandChallenges.mcaConjecture`, which encodes a draft statement from an `\ignore{…}`
block of the ABF26 source. It is refuted here. Every counterexample uses the single radius
`δ = 1 - (k + 1) / n` (slack `η = 1 / n`) and lets the field grow with the constants. Nothing in
this module improves a known bound on the MCA threshold of either grand challenge or moves a
benchmark integer.

## Main results

1. **`cs25BreakdownBelowConjectureBound_holds` & `not_mcaConjecture`**:
   proves the named proposition `ProximityGap.GrandChallenges.CS25BreakdownBelowConjectureBound`,
   hence `¬ mcaConjecture` through `not_mcaConjecture_of_cs25BreakdownBelowBound`
   (`MCAConjectureRefutation.lean`). For given constants the witness is a rate-`1 / 2` code over
   `GaloisField 2 b` at length `n = 2 ^ r` (`k = 2 ^ (r - 1)`, with `r` and `b = M * r` growing
   with the constants) at `δ = 1 - (k + 1) / n`: one line is entirely bad (`1 ≤ epsCA`, from
   `BoundaryFullMass.exists_all_bad`) while `mcaConjectureBound < 1`. Despite the proposition's
   name, the CS25 entropy-band breakdown theorem is not formalized here.
2. **`not_smoothPrimeMcaConjectureAtRate` & `not_smoothPrimeMcaConjectureLargeDomain`**:
   the module-local proposition `SmoothPrimeMcaConjectureAtRateFrom j N₀` (the same inequality
   restricted to prime fields `ZMod p`, smooth domains `[ReedSolomon.Smooth D]` of length
   `n ≥ max N₀ 16` and the single dimension `prizeDimension j`) is false for every `j` and `N₀`.
   The witness again uses `δ = 1 - (k + 1) / n`, with `p` a prime factor of
   `K ! ^ (2 ^ (r - 1)) + 1` larger than a binomial in the constants;
   `BoundaryPairSeparation.partial_mass` gives `epsMCA ≥ m / p > mcaConjectureBound`.
3. **`johnson_regime_mca_poly_bound` & `johnson_regime_mca_conjecture_analogue`**:
   for every finite field and injective domain, `2 ≤ k`, `k + 1 ≤ n` and
   `δ ≤ 1 - √((k - 1) / n) - η` with `η > 0`,
   `epsMCA ≤ 342 · n / (|F| · ρ · η ^ 3) ≤ (1 / |F|) · n ^ 10 / (ρ · η ^ 3)`. This is a
   closed-form corollary of `ReedSolomon.mcaError_affineLine_johnson_le` and
   `johnsonExceptionCount_lt_closed`, both already on `main`; it is not a new radius.
4. **`continuousMcaPrize_iff_choose_le`, `not_continuousMcaPrize_of_card_ge_132`,
   `continuousMcaPrize_smooth_le_128`, `bls_continuousMcaPrize_128`,
   `not_prime246_continuousMcaPrize_128`**:
   `continuousMcaPrize` is equivalent to four radius-one bounds (`Collapse.lean`,
   `mcaPrize_iff_forall_epsMCA_one`) and does not express a threshold. For `|F| < 2 ^ 256` and
   `n ≥ 16` it holds iff `n.choose (⌊ρ_j n⌋ + 1) ≤ |F| / 2 ^ 128` for all four rates. It fails on
   every domain with `n ≥ 132`, a smooth domain satisfying it has `n ≤ 128`, BLS12-381 has a
   smooth 128-point domain satisfying it, and `FourRateListPrime246.domain` does not. Lengths
   `129` to `131` on non-smooth domains are not decided, so `132` is a proved failure bound, not a
   proved sharp cutoff.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.CarbonMCAGenConjectureResolution

open Finset Polynomial Code
open _root_.ProximityGap _root_.ProximityGap.GrandChallenges
open ProximityPrize
open ReedSolomon.HiddenDerivative CoreDefinitions
open scoped NNReal ENNReal

/-! ## §1 Elementary helpers: exponential growth, polynomial line covering, and `rpow` bounds -/

private theorem exp_growth_partA (m : ℕ) : 2 * m * (4 * m + 4) + 1 ≤ 2 ^ (4 * m + 3) := by
  induction m with
  | zero => decide
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hpow : 2 ^ (4 * (k + 2) + 3) = 16 * 2 ^ (4 * (k + 1) + 3) := by
        rw [show 4 * (k + 2) + 3 = 4 + (4 * (k + 1) + 3) by omega, pow_add]
        norm_num
      nlinarith [Nat.zero_le (k * k)]

private theorem exp_growth_partB (s : ℕ) :
    48 * s * s + 52 * s + 1 ≤ 2 ^ (24 * s + 20) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hpow : 2 ^ (24 * (s + 1) + 20) = 16777216 * 2 ^ (24 * s + 20) := by
      rw [show 24 * (s + 1) + 20 = 24 + (24 * s + 20) by omega, pow_add]
      norm_num
    nlinarith [Nat.zero_le (s * s)]

private theorem mcaEvent_imp_relClose {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} [NeZero n] (D : Fin n ↪ F) {k : ℕ} {δ : ℝ≥0} {u₀ u₁ : Fin n → F} {γ : F}
    (hev : mcaEvent (F := F) (SpikeFloor.rsCode D k : Set (Fin n → F)) δ u₀ u₁ γ) :
    δᵣ(u₀ + γ • u₁, (ReedSolomon.code D k : Set (Fin n → F))) ≤ δ := by
  rw [BoundarySecurityBudget.rsCode_eq_code] at hev
  obtain ⟨S, hS_card, ⟨w, hw_mem, h_agree⟩, -⟩ := hev
  rw [relCloseToCode_iff_relCloseToCodeword_of_minDist]
  refine ⟨w, hw_mem, ?_⟩
  rw [relCloseToWord_iff_exists_agreementCols]
  refine ⟨S, (relDist_floor_bound_iff_complement_bound _ _ _).mpr hS_card, ?_⟩
  intro j
  refine ⟨fun hj => ?_, fun hne hj => hne ?_⟩
  · simpa [Pi.add_apply, Pi.smul_apply] using (h_agree j hj).symm
  · simpa [Pi.add_apply, Pi.smul_apply] using (h_agree j hj).symm

private theorem not_jointProximity_monomial {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} [NeZero n] (D : Fin n ↪ F) {k : ℕ} {δ : ℝ≥0} (u₀ : Fin n → F)
    (hcard : ((k + 1 : ℕ) : ℝ≥0) ≤ (1 - δ) * (Fintype.card (Fin n) : ℝ≥0)) :
    ¬ Code.jointProximity (C := (ReedSolomon.code D k : Set (Fin n → F)))
        (u := Code.finMapTwoWords u₀ (fun i => (D i) ^ k)) δ := by
  intro hjp
  rw [← jointAgreement_iff_jointProximity] at hjp
  obtain ⟨S, hS_card, v, hv⟩ := hjp
  have hkS : k + 1 ≤ S.card := by exact_mod_cast hcard.trans hS_card
  obtain ⟨P, hP_deg, hP_eval⟩ := ReedSolomon.mem_code_iff_eval.mp (hv 1).1
  let q : F[X] := X ^ k - P
  have hP_coeff : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt hP_deg
  have hq_coeff : q.coeff k = 1 := by simp [q, Polynomial.coeff_X_pow, hP_coeff]
  have hq_ne : q ≠ 0 := fun h0 => one_ne_zero (hq_coeff.symm.trans (by simp [h0]))
  have hq_deg : q.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow k).le
        (Polynomial.natDegree_le_of_degree_le hP_deg.le))
  have hsub : S.image D ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
    have hj_eq : v 1 j = (D j) ^ k := (Finset.mem_filter.mp ((hv 1).2 hjS)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    simp [q, hP_eval j, hj_eq]
  have hcard_img : S.card = (S.image D).card :=
    (Finset.card_image_of_injective S D.injective).symm
  have hle : S.card ≤ k :=
    calc S.card = (S.image D).card := hcard_img
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ k := hq_deg
  omega

private theorem mcaConjectureBound_le_pow_div {n q k A H S : ℕ} {δ : ℝ≥0} {c₁ c₂ c₃ : ℝ}
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hc₁ : c₁ ≤ (S : ℝ)) (hc₂ : c₂ ≤ (S : ℝ)) (hc₃ : c₃ ≤ (S : ℝ))
    (hρ_lo : 1 / (A : ℝ) ≤ (k : ℝ) / n) (hρ_hi : (k : ℝ) / n ≤ 1)
    (hη_lo : 1 / (H : ℝ) ≤ 1 - (k : ℝ) / n - (δ : ℝ))
    (hη_hi : 1 - (k : ℝ) / n - (δ : ℝ) ≤ 1) :
    mcaConjectureBound n q k δ c₁ c₂ c₃ ≤ ((n ^ S * A ^ S * H ^ S : ℕ) : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hρ_pos : 0 < (k : ℝ) / n := lt_of_lt_of_le (one_div_pos.mpr hAR) hρ_lo
  have hη_pos : 0 < 1 - (k : ℝ) / n - (δ : ℝ) := lt_of_lt_of_le (one_div_pos.mpr hHR) hη_lo
  have hnum : (n : ℝ) ^ c₁ ≤ ((n ^ S : ℕ) : ℝ) := by
    calc (n : ℝ) ^ c₁ ≤ (n : ℝ) ^ (S : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hc₁
      _ = (n : ℝ) ^ S := Real.rpow_natCast (n : ℝ) S
      _ = ((n ^ S : ℕ) : ℝ) := by push_cast; rfl
  have hden₁ : 1 / ((A ^ S : ℕ) : ℝ) ≤ ((k : ℝ) / n) ^ c₂ := by
    calc 1 / ((A ^ S : ℕ) : ℝ) = (1 / (A : ℝ)) ^ S := by push_cast; rw [one_div_pow]
      _ ≤ ((k : ℝ) / n) ^ S := pow_le_pow_left₀ (by positivity) hρ_lo S
      _ = ((k : ℝ) / n) ^ (S : ℝ) := (Real.rpow_natCast _ S).symm
      _ ≤ ((k : ℝ) / n) ^ c₂ := Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_hi hc₂
  have hden₂ : 1 / ((H ^ S : ℕ) : ℝ) ≤ (1 - (k : ℝ) / n - (δ : ℝ)) ^ c₃ := by
    calc 1 / ((H ^ S : ℕ) : ℝ) = (1 / (H : ℝ)) ^ S := by push_cast; rw [one_div_pow]
      _ ≤ (1 - (k : ℝ) / n - (δ : ℝ)) ^ S := pow_le_pow_left₀ (by positivity) hη_lo S
      _ = (1 - (k : ℝ) / n - (δ : ℝ)) ^ (S : ℝ) := (Real.rpow_natCast _ S).symm
      _ ≤ (1 - (k : ℝ) / n - (δ : ℝ)) ^ c₃ :=
        Real.rpow_le_rpow_of_exponent_ge hη_pos hη_hi hc₃
  have hden : 1 / ((A ^ S * H ^ S : ℕ) : ℝ) ≤
      ((k : ℝ) / n) ^ c₂ * (1 - (k : ℝ) / n - (δ : ℝ)) ^ c₃ := by
    have hmul := mul_le_mul hden₁ hden₂ (by positivity) (by positivity)
    calc 1 / ((A ^ S * H ^ S : ℕ) : ℝ) =
          (1 / ((A ^ S : ℕ) : ℝ)) * (1 / ((H ^ S : ℕ) : ℝ)) := by
          push_cast; rw [one_div_mul_one_div]
      _ ≤ ((k : ℝ) / n) ^ c₂ * (1 - (k : ℝ) / n - (δ : ℝ)) ^ c₃ := hmul
  have hAH_pos : (0 : ℝ) < ((A ^ S * H ^ S : ℕ) : ℝ) := by positivity
  unfold mcaConjectureBound
  calc (1 / (q : ℝ)) * (n : ℝ) ^ c₁ /
        (((k : ℝ) / n) ^ c₂ * (1 - (k : ℝ) / n - (δ : ℝ)) ^ c₃)
      ≤ ((1 / (q : ℝ)) * ((n ^ S : ℕ) : ℝ)) / (1 / ((A ^ S * H ^ S : ℕ) : ℝ)) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum (by positivity))
          (one_div_pos.mpr hAH_pos) hden
    _ = ((n ^ S * A ^ S * H ^ S : ℕ) : ℝ) / (q : ℝ) := by
        push_cast
        field_simp [hqR.ne', hAH_pos.ne']

/-! ## §2 Unconditional refutation of `CS25BreakdownBelowConjectureBound` and `mcaConjecture` -/

/-- **Unconditional proof of `CS25BreakdownBelowConjectureBound`.**
For every triple of constants `(c₁, c₂, c₃)` in the ABF26 §4.5 MCA conjecture, there exists an
explicit Reed–Solomon code over `GaloisField 2 b` and a radius `δ < 1 - ρ` at which correlated
agreement breaks down completely (`1 ≤ epsCA`) while `mcaConjectureBound < 1`. -/
theorem cs25BreakdownBelowConjectureBound_holds : CS25BreakdownBelowConjectureBound := by
  intro c₁ c₂ c₃
  classical
  generalize hS_def : ⌈|c₁| + |c₂| + |c₃|⌉₊ = S
  generalize hM_def : 2 * S + 2 = M
  generalize hr_def : 4 * M + 4 = r
  generalize hb_def : M * r = b
  generalize hk_def : 2 ^ (r - 1) = k
  generalize hn_def : 2 ^ r = n
  have hM : 2 ≤ M := by omega
  have hr : 12 ≤ r := by omega
  have hb_pos : 0 < b := by
    rw [← hb_def]
    exact Nat.mul_pos (by omega) (by omega)
  have hnk : n = 2 * k := by
    rw [← hn_def, ← hk_def]
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hk_ge : 2048 ≤ k := by
    rw [← hk_def]
    calc 2048 = 2 ^ 11 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ r - 1)
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let FC := GaloisField 2 b
  let : Fintype FC := Fintype.ofFinite FC
  let : DecidableEq FC := Classical.decEq FC
  have hcardFC : Fintype.card FC = 2 ^ b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b hb_pos.ne'
  have hrb : r < b := by
    rw [← hb_def]
    nlinarith
  have hn_le_q : n ≤ Fintype.card FC := by
    rw [hcardFC, ← hn_def]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hrb.le
  let domain : Fin n ↪ FC :=
    (Fin.castLEEmb hn_le_q).trans (Fintype.equivFin FC).symm.toEmbedding
  let δ : ℝ≥0 := 1 - ((k + 1 : ℕ) : ℝ≥0) / n
  have hn_nnr : (0 : ℝ≥0) < n := by exact_mod_cast hn_pos
  have hrat_le : ((k + 1 : ℕ) : ℝ≥0) / n ≤ 1 :=
    (div_le_one hn_nnr).mpr (by exact_mod_cast (show k + 1 ≤ n by omega))
  have h1mδ : (1 - δ) * (Fintype.card (Fin n) : ℝ≥0) = ((k + 1 : ℕ) : ℝ≥0) := by
    rw [Fintype.card_fin, tsub_tsub_cancel_of_le hrat_le, div_mul_cancel₀ _ hn_nnr.ne']
  have hlo : (k : ℝ≥0) < (1 - δ) * (Fintype.card (Fin n) : ℝ≥0) := by
    rw [h1mδ]
    exact_mod_cast Nat.lt_succ_self k
  have hbits : 2 * b ≤ min (k + 1) (n - (k + 1)) := by
    have hmin : min (k + 1) (n - (k + 1)) = k - 1 := by omega
    rw [hmin]
    have hexp := exp_growth_partA M
    have hk_eq : k = 2 ^ (4 * M + 3) := by
      rw [← hk_def, ← hr_def]
      exact congrArg (2 ^ ·) (by omega)
    have hb_eq : 2 * b = 2 * M * (4 * M + 4) := by
      rw [← hb_def, ← hr_def]
      ring
    rw [hk_eq, hb_eq]
    omega
  have hdense : (Fintype.card FC - 1) ^ 2 < n.choose (k + 1) :=
    BoundaryFullMass.dense_of_bits (F := FC) (n := n) (k := k) (b := b)
      (by omega) (by rw [hcardFC]) hbits
  obtain ⟨Q, hQ⟩ := BoundaryFullMass.exists_all_bad domain (by omega : 1 ≤ k) hlo h1mδ.le hdense
  let u₀ : Fin n → FC := fun i => Q.eval (domain i)
  let u₁ : Fin n → FC := fun i => (domain i) ^ k
  let u : WordStack FC (Fin 2) (Fin n) := Code.finMapTwoWords u₀ u₁
  have hcover : ∀ γ : FC, δᵣ(u 0 + γ • u 1, (ReedSolomon.code domain k : Set (Fin n → FC))) ≤ δ :=
    fun γ => mcaEvent_imp_relClose domain (hQ γ)
  have hnot_jp : ¬ Code.jointProximity
      (C := (ReedSolomon.code domain k : Set (Fin n → FC))) (u := u) δ :=
    not_jointProximity_monomial domain u₀ h1mδ.symm.le
  have hca : 1 ≤ epsCA (F := FC) (A := FC) (ReedSolomon.code domain k : Set (Fin n → FC)) δ δ :=
    one_le_epsCA_of_line_covered _ δ δ u hnot_jp hcover
  have hδR : (δ : ℝ) = 1 - ((k + 1 : ℕ) : ℝ) / n := by
    dsimp [δ]
    rw [NNReal.coe_sub hrat_le]
    push_cast
    rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hδ_lt : (δ : ℝ) < 1 - (k : ℝ) / Fintype.card (Fin n) := by
    rw [Fintype.card_fin, hδR]
    have : (k : ℝ) / n < ((k + 1 : ℕ) : ℝ) / n := by
      apply div_lt_div_of_pos_right _ hnR
      exact_mod_cast Nat.lt_succ_self k
    linarith
  have hS_bound : |c₁| + |c₂| + |c₃| ≤ (S : ℝ) := by
    rw [← hS_def]
    exact Nat.le_ceil _
  have hc₁ : c₁ ≤ (S : ℝ) := (le_abs_self c₁).trans (by linarith [abs_nonneg c₂, abs_nonneg c₃])
  have hc₂ : c₂ ≤ (S : ℝ) := (le_abs_self c₂).trans (by linarith [abs_nonneg c₁, abs_nonneg c₃])
  have hc₃ : c₃ ≤ (S : ℝ) := (le_abs_self c₃).trans (by linarith [abs_nonneg c₁, abs_nonneg c₂])
  have hρ_eq : (k : ℝ) / n = 1 / 2 := by
    have : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hnk
    rw [this]
    field_simp [show (k : ℝ) ≠ 0 by positivity]
  have hη_eq : 1 - (k : ℝ) / n - (δ : ℝ) = 1 / (n : ℝ) := by
    rw [hδR]
    push_cast
    field_simp [hnR.ne']
    ring
  have hbnd_le := mcaConjectureBound_le_pow_div
    (n := n) (q := Fintype.card FC) (k := k) (A := 2) (H := n) (S := S) (δ := δ)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    Fintype.card_pos (by omega) (by decide) (by omega) hc₁ hc₂ hc₃
    (by rw [hρ_eq]; norm_num) (by rw [hρ_eq]; norm_num)
    (by rw [hη_eq]) (by rw [hη_eq]; exact div_le_one_of_le₀ (by exact_mod_cast hn_pos) hnR.le)
  have hbnd_lt :
      mcaConjectureBound (Fintype.card (Fin n)) (Fintype.card FC) k δ c₁ c₂ c₃ < 1 := by
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt hbnd_le ?_
    rw [hcardFC, div_lt_one (by positivity)]
    have hexp_eq : n ^ S * 2 ^ S * n ^ S = 2 ^ (2 * r * S + S) := by
      rw [← hn_def, ← pow_mul, ← pow_add, ← pow_add]
      exact congrArg (2 ^ ·) (by ring)
    have hexp_lt : 2 * r * S + S < b := by
      rw [← hb_def, ← hr_def, ← hM_def]
      nlinarith
    rw [hexp_eq]
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
  exact ⟨Fin n, inferInstance, inferInstance, inferInstance,
    FC, inferInstance, inferInstance, inferInstance,
    domain, k, δ, by omega, hδ_lt, hca, hbnd_lt⟩

/-- **Unconditional disproof of `ProximityGap.GrandChallenges.mcaConjecture` (ABF26 §4.5).**
No triple of real constants `(c₁, c₂, c₃)` satisfies the uniform polynomial MCA bound across all
Reed–Solomon codes up to `1 - ρ`. -/
theorem not_mcaConjecture : ¬ mcaConjecture :=
  not_mcaConjecture_of_cs25BreakdownBelowBound cs25BreakdownBelowConjectureBound_holds

/-! ## §3 Smooth prime-field refutation at every sponsor rate and arbitrarily large length -/

/-- Prime-field cyclotomic helper: for any `r ≥ 1` and threshold `K₀`, there exists a prime
`p > K₀` with `2 ^ r ∣ p - 1` (constructed as the minimal prime factor of
`(max 2 K₀)! ^ (2 ^ (r - 1)) + 1`). -/
theorem exists_prime_gt_and_pow_two_dvd_pred (r K₀ : ℕ) (hr : 1 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ K₀ < p ∧ 2 ^ r ∣ p - 1 := by
  let K : ℕ := max 2 K₀
  let M : ℕ := K.factorial
  let N : ℕ := M ^ (2 ^ (r - 1)) + 1
  have hK2 : 2 ≤ K := le_max_left 2 K₀
  have hM2 : 2 ≤ M := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ K.factorial := Nat.factorial_le hK2
  have hpow_pos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
  have hN_gt : 2 < N := by
    have : 2 ≤ M ^ (2 ^ (r - 1)) :=
      calc 2 = 2 ^ 1 := by decide
        _ ≤ M ^ 1 := Nat.pow_le_pow_left hM2 1
        _ ≤ M ^ (2 ^ (r - 1)) := Nat.pow_le_pow_right (by omega) hpow_pos
    dsimp [N]
    omega
  let p : ℕ := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_gt_K : K < p := by
    by_contra hle
    push Not at hle
    have hdvd_M : p ∣ M := Nat.dvd_factorial hp.pos hle
    have hdvd_pow : p ∣ M ^ (2 ^ (r - 1)) := dvd_pow hdvd_M (by omega)
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_pow).mp hp_dvd
    exact hp.not_dvd_one hdvd_one
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (M : ZMod p) ^ (2 ^ (r - 1)) = -1 := by
    have hz : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hp_dvd
    dsimp [N] at hz
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hsq : (M : ZMod p) ^ (2 ^ r) = 1 := by
    rw [show 2 ^ r = 2 ^ (r - 1) * 2 by
      rw [← pow_succ]
      congr 1
      omega, pow_mul, hmod, neg_one_sq]
  have hM_ne : (M : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hsq
    exact zero_ne_one hsq
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -heq
      simpa [one_add_one_eq_two] using this
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    omega
  let u : (ZMod p)ˣ := Units.mk0 (M : ZMod p) hM_ne
  have hu_half : u ^ (2 ^ (r - 1)) ≠ 1 := by
    intro hu1
    have hval := congrArg Units.val hu1
    rw [Units.val_pow_eq_pow_val] at hval
    exact hneg_ne_one (hmod.symm.trans hval)
  have hu_full : u ^ (2 ^ r) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val]
    exact hsq
  have hord : orderOf u = 2 ^ r := by
    have hord' := orderOf_eq_prime_pow (x := u) (p := 2) (n := r - 1) hu_half
      (by rwa [show r - 1 + 1 = r by omega])
    simpa [show r - 1 + 1 = r by omega] using hord'
  have hdvd_pred : 2 ^ r ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  exact ⟨p, hp, lt_of_le_of_lt (le_max_right 2 K₀) hp_gt_K, hdvd_pred⟩

/-- The inequality of `mcaConjecture` restricted to prime fields `ZMod p`, smooth dyadic
evaluation domains `[ReedSolomon.Smooth D]` of length `n ≥ max N₀ 16`, and the single dimension
`prizeDimension j` (rate `1/2, 1/4, 1/8, 1/16`). It quantifies over fewer codes than
`mcaConjecture`, so it is the weaker statement and its refutation is the stronger result; that
implication is read off the definitions and is not stated as a theorem here. -/
def SmoothPrimeMcaConjectureAtRateFrom (j : Fin 4) (N₀ : ℕ) : Prop :=
  ∃ c₁ c₂ c₃ : ℝ,
    ∀ (n p : ℕ) [NeZero n] [Fact p.Prime] (D : Fin n ↪ ZMod p) [ReedSolomon.Smooth D]
      (δ : ℝ≥0),
      N₀ ≤ n →
      16 ≤ n →
      (δ : ℝ) < 1 - (prizeDimension (ι := Fin n) j : ℝ) / n →
      epsMCA (F := ZMod p) (A := ZMod p)
          (ReedSolomon.code D (prizeDimension (ι := Fin n) j) : Set (Fin n → ZMod p)) δ ≤
        ENNReal.ofReal (mcaConjectureBound n p (prizeDimension (ι := Fin n) j) δ c₁ c₂ c₃)

/-- Specialization of `SmoothPrimeMcaConjectureAtRateFrom` with no auxiliary length floor. -/
def SmoothPrimeMcaConjectureAtRate (j : Fin 4) : Prop :=
  SmoothPrimeMcaConjectureAtRateFrom j 0

private theorem prizeDimension_bounds {r : ℕ} (hr : 4 ≤ r) (j : Fin 4) :
    let n := 2 ^ r
    let k := prizeDimension (ι := Fin n) j
    2 ^ (r - 4) ≤ k ∧ k ≤ 2 ^ (r - 1) ∧ 1 / 16 ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 / 2 := by
  dsimp only
  have hr_eq : 2 ^ r = 16 * 2 ^ (r - 4) := by
    rw [show r = 4 + (r - 4) by omega, pow_add]
    norm_num
  have hr1_eq : 2 ^ (r - 1) = 8 * 2 ^ (r - 4) := by
    rw [show r - 1 = 3 + (r - 4) by omega, pow_add]
    norm_num
  have hpos : 0 < (2 ^ (r - 4) : ℝ) := by positivity
  fin_cases j
  · dsimp only
    simp only [prizeDimension, prizeDenominator, Fintype.card_fin]
    rw [show (2 : ℕ) ^ (0 + 1) = 2 by decide]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hk : (2 ^ r / 2 : ℕ) = 8 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
    · have hk : (2 ^ r / 2 : ℕ) = 8 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
  · dsimp only
    simp only [prizeDimension, prizeDenominator, Fintype.card_fin]
    rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hk : (2 ^ r / 4 : ℕ) = 4 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
    · have hk : (2 ^ r / 4 : ℕ) = 4 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
  · dsimp only
    simp only [prizeDimension, prizeDenominator, Fintype.card_fin]
    rw [show (2 : ℕ) ^ (2 + 1) = 8 by decide]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hk : (2 ^ r / 8 : ℕ) = 2 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
    · have hk : (2 ^ r / 8 : ℕ) = 2 * 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
  · dsimp only
    simp only [prizeDimension, prizeDenominator, Fintype.card_fin]
    rw [show (2 : ℕ) ^ (3 + 1) = 16 by decide]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hk : (2 ^ r / 16 : ℕ) = 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num
    · have hk : (2 ^ r / 16 : ℕ) = 2 ^ (r - 4) := by omega
      rw [hk, hr_eq]
      push_cast
      field_simp [hpos.ne']
      norm_num

/-- **Unconditional disproof of `SmoothPrimeMcaConjectureAtRateFrom` at every sponsor rate and
every length floor `N₀`.** Even over prime fields `ZMod p` on smooth multiplicative cosets of
arbitrarily large dyadic length `n ≥ N₀` at any single rate `ρ ∈ {1/2, 1/4, 1/8, 1/16}`, the
ABF26 §4.5 polynomial inequality fails. The counterexample sits at `δ = 1 - (k + 1) / n`
(slack `1 / n`) over a prime `p` that grows with the constants. -/
theorem not_smoothPrimeMcaConjectureLargeDomain (j : Fin 4) (N₀ : ℕ) :
    ¬ SmoothPrimeMcaConjectureAtRateFrom j N₀ := by
  rintro ⟨c₁, c₂, c₃, hconj⟩
  classical
  generalize hS_def : max N₀ ⌈|c₁| + |c₂| + |c₃|⌉₊ = S
  generalize hr_def : 24 * S + 24 = r
  generalize hn_def : 2 ^ r = n
  have hr4 : 4 ≤ r := by omega
  have hn16 : 16 ≤ n := by
    rw [← hn_def]
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr4
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hnN₀ : N₀ ≤ n := by
    have hSN : N₀ ≤ r := by
      have : N₀ ≤ S := by rw [← hS_def]; exact le_max_left _ _
      omega
    rw [← hn_def]
    exact hSN.trans (Nat.lt_two_pow_self (n := r)).le
  have hpdb := prizeDimension_bounds hr4 j
  dsimp only at hpdb
  rw [hn_def] at hpdb
  generalize hk_def : prizeDimension (ι := Fin n) j = k
  rw [hk_def] at hpdb
  obtain ⟨hk_lo, hk_hi, hρ_lo, hρ_hi⟩ := hpdb
  have hk_ge_16 : 16 ≤ k := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ (r - 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ ≤ k := hk_lo
  have hkn : k + 1 < n := by
    have : 2 * 2 ^ (r - 1) = n := by
      rw [← hn_def]
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega
  generalize hB₀_def : 2 ^ (2 * r * S + 4 * S) = B₀
  generalize hm_def : B₀ + 1 = m
  have hm_le_choose : m ≤ n.choose (k + 1) := by
    have hexp : 2 * r * S + 4 * S + 1 ≤ 2 ^ (r - 4) := by
      have hb := exp_growth_partB S
      have heq1 : 2 * r * S + 4 * S + 1 = 48 * S * S + 52 * S + 1 := by
        rw [← hr_def]
        ring
      have heq2 : r - 4 = 24 * S + 20 := by omega
      rw [heq1, heq2]
      exact hb
    have hm_pow : m ≤ 2 ^ (2 ^ (r - 4)) := by
      have : m ≤ 2 ^ (2 * r * S + 4 * S + 1) := by
        rw [← hm_def, ← hB₀_def, pow_succ]
        have : 1 ≤ 2 ^ (2 * r * S + 4 * S) := Nat.one_le_pow _ _ (by decide)
        omega
      exact this.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
    have hmin_ge : 2 ^ (r - 4) ≤ min (k + 1) (n - (k + 1)) := by
      have : 2 * 2 ^ (r - 1) = n := by
        rw [← hn_def]
        conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have : 2 ^ (r - 1) = 8 * 2 ^ (r - 4) := by
        rw [show r - 1 = 3 + (r - 4) by omega, pow_add]
        norm_num
      omega
    have hchoose_ge : 2 ^ min (k + 1) (n - (k + 1)) ≤ n.choose (k + 1) := by
      rcases le_total (k + 1) (n - (k + 1)) with h | h
      · rw [min_eq_left h]
        exact ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count n _ (by omega)
      · rw [min_eq_right h, ← Nat.choose_symm (by omega : k + 1 ≤ n)]
        exact ArkLib.ProximityGap.Round8CosetWall.two_pow_le_choose_count n _ (by omega)
    exact hm_pow.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hmin_ge).trans hchoose_ge)
  obtain ⟨p, hp, hp_gt, hdvd⟩ :=
    exists_prime_gt_and_pow_two_dvd_pred r (m.choose 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, ⟨hSm⟩⟩ := SmoothPowerMcaDescent.exists_prime_domain (p := p) (n := n)
    (by rwa [hn_def] at hdvd) ⟨r, hn_def.symm⟩
  let : ReedSolomon.Smooth D := hSm
  let δ : ℝ≥0 := 1 - ((k + 1 : ℕ) : ℝ≥0) / n
  have hn_nnr : (0 : ℝ≥0) < n := by exact_mod_cast hn_pos
  have hrat_le : ((k + 1 : ℕ) : ℝ≥0) / n ≤ 1 :=
    (div_le_one hn_nnr).mpr (by exact_mod_cast hkn.le)
  have h1mδ : (1 - δ) * (Fintype.card (Fin n) : ℝ≥0) = ((k + 1 : ℕ) : ℝ≥0) := by
    rw [Fintype.card_fin, tsub_tsub_cancel_of_le hrat_le, div_mul_cancel₀ _ hn_nnr.ne']
  have hlo : (k : ℝ≥0) < (1 - δ) * (Fintype.card (Fin n) : ℝ≥0) := by
    rw [h1mδ]
    exact_mod_cast Nat.lt_succ_self k
  obtain ⟨Q, hQ⟩ := BoundaryPairSeparation.partial_mass D (m := m) (by omega : 1 ≤ k) hlo h1mδ.le
    hm_le_choose (by rw [ZMod.card]; exact hp_gt.le)
  let u := Code.finMapTwoWords (fun i => Q.eval (D i)) (fun i => (X ^ k : (ZMod p)[X]).eval (D i))
  have hmca_ge : ((m : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) ≤
      epsMCA (F := ZMod p) (ReedSolomon.code D k : Set (Fin n → ZMod p)) δ := by
    rw [← BoundarySecurityBudget.rsCode_eq_code]
    have hup := mcaEvent_prob_le_epsMCA (F := ZMod p)
      ((SpikeFloor.rsCode D k : Submodule (ZMod p) (Fin n → ZMod p)) : Set (Fin n → ZMod p)) δ u
    rw [prob_uniform_eq_card_filter_div_card, ZMod.card] at hup
    exact le_trans (ENNReal.div_le_div_right (by exact_mod_cast hQ) _) hup
  have hδR : (δ : ℝ) = 1 - ((k + 1 : ℕ) : ℝ) / n := by
    dsimp [δ]
    rw [NNReal.coe_sub hrat_le]
    push_cast
    rfl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hδ_lt : (δ : ℝ) < 1 - (k : ℝ) / n := by
    rw [hδR]
    have : (k : ℝ) / n < ((k + 1 : ℕ) : ℝ) / n := by
      apply div_lt_div_of_pos_right _ hnR
      exact_mod_cast Nat.lt_succ_self k
    linarith
  have hS_ceil : |c₁| + |c₂| + |c₃| ≤ (S : ℝ) := by
    rw [← hS_def]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₀ _)
  have hc₁ : c₁ ≤ (S : ℝ) := (le_abs_self c₁).trans (by linarith [abs_nonneg c₂, abs_nonneg c₃])
  have hc₂ : c₂ ≤ (S : ℝ) := (le_abs_self c₂).trans (by linarith [abs_nonneg c₁, abs_nonneg c₃])
  have hc₃ : c₃ ≤ (S : ℝ) := (le_abs_self c₃).trans (by linarith [abs_nonneg c₁, abs_nonneg c₂])
  have hη_eq : 1 - (k : ℝ) / n - (δ : ℝ) = 1 / (n : ℝ) := by
    rw [hδR]
    push_cast
    field_simp [hnR.ne']
    ring
  have hbnd_le := mcaConjectureBound_le_pow_div
    (n := n) (q := p) (k := k) (A := 16) (H := n) (S := S) (δ := δ)
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hp.pos (by omega) (by decide) (by omega) hc₁ hc₂ hc₃
    (by norm_num; exact hρ_lo) (hρ_hi.trans (by norm_num))
    (by rw [hη_eq]) (by rw [hη_eq]; exact div_le_one_of_le₀ (by exact_mod_cast hn_pos) hnR.le)
  have hB₀_eq : n ^ S * 16 ^ S * n ^ S = B₀ := by
    rw [← hn_def, ← hB₀_def, show (16 : ℕ) = 2 ^ 4 by decide,
      ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact congrArg (2 ^ ·) (by ring)
  rw [hB₀_eq] at hbnd_le
  have hconj_inst := hconj n p D δ hnN₀ hn16 (by rwa [hk_def])
  rw [hk_def] at hconj_inst
  have hchain : ((m : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) ≤ ENNReal.ofReal ((B₀ : ℝ) / (p : ℝ)) :=
    hmca_ge.trans (hconj_inst.trans (ENNReal.ofReal_le_ofReal hbnd_le))
  have hofReal_eq : ENNReal.ofReal ((B₀ : ℝ) / (p : ℝ)) = ((B₀ : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hp.pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [hofReal_eq] at hchain
  have hp_enn_pos : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp_enn_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hlt_div : ((B₀ : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) < ((m : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
    rw [ENNReal.div_lt_div_iff_left hp_enn_pos hp_enn_top]
    exact_mod_cast (show B₀ < m by omega)
  exact (not_lt_of_ge hchain) hlt_div

/-- **Unconditional disproof of `SmoothPrimeMcaConjectureAtRate` at every sponsor rate.** -/
theorem not_smoothPrimeMcaConjectureAtRate (j : Fin 4) : ¬ SmoothPrimeMcaConjectureAtRate j :=
  not_smoothPrimeMcaConjectureLargeDomain j 0

/-! ## §4 Positive unconditional counterpart: polynomial MCA bound in the Johnson regime -/

/-- **Unconditional polynomial MCA bound in the Johnson regime.**
Over *every* finite field `F` (prime or extension, arbitrary characteristic) and *every* injective
evaluation domain `D : I ↪ F` of size `n ≥ k + 1` (`k ≥ 2`), whenever `δ` has positive slack
`η > 0` below the finite-length Johnson radius `1 - √((k - 1) / n)`, the affine-line MCA error
satisfies `epsMCA ≤ 342 · n / (|F| · (k / n) · η ^ 3)`. -/
theorem johnson_regime_mca_poly_bound
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card I)
    {δ η : ℝ≥0} (hη : 0 < η)
    (hδ : (δ : ℝ) ≤ 1 - Real.sqrt (((k - 1 : ℕ) : ℝ) / Fintype.card I) - (η : ℝ)) :
    let n : ℝ := Fintype.card I
    let ρ : ℝ := (k : ℝ) / n
    epsMCA (F := F) (A := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ENNReal.ofReal (342 * n / (Fintype.card F * ρ * (η : ℝ) ^ 3)) := by
  classical
  let : SampleableType F := SampleableType.ofFintype F
  let nNat : ℕ := Fintype.card I
  let d : ℕ := k - 1
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hdn2 : d ≤ nNat - 2 := by dsimp [d, nNat]; omega
  have hn_pos : 0 < nNat := by dsimp [nNat]; omega
  have hnR : (0 : ℝ) < nNat := by exact_mod_cast hn_pos
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hsqrt_nn : 0 ≤ Real.sqrt ((d : ℝ) / nNat) := Real.sqrt_nonneg _
  have hδ_nn : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have hη_le_one : (η : ℝ) ≤ 1 := by
    have hd_eq : ((k - 1 : ℕ) : ℝ) = (d : ℝ) := rfl
    linarith [hδ, hsqrt_nn, hδ_nn]
  have hrJ_ge : (δ : ℝ) ≤ 1 - johnsonAgreement nNat d (η : ℝ) := by
    unfold johnsonAgreement johnsonRhoMinus
    change (δ : ℝ) ≤ 1 - (Real.sqrt (((k - 1 : ℕ) : ℝ) / Fintype.card I) + (η : ℝ))
    linarith [hδ]
  let δJ : ℝ≥0 := ⟨1 - johnsonAgreement nNat d (η : ℝ), le_trans hδ_nn hrJ_ge⟩
  have hδ_le_δJ : δ ≤ δJ := by
    rw [← NNReal.coe_le_coe]
    exact hrJ_ge
  let eqv := (Fintype.equivFin I).symm
  let x : Fin nNat ↪ F := eqv.toEmbedding.trans D
  have hstep1 : epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      epsMCA (F := F) (ReedSolomon.code x (d + 1) : Set (Fin nNat → F)) δJ := by
    have hk_eq : k = d + 1 := by dsimp [d]; omega
    rw [hk_eq, MCAReindexThresholdEquiv.epsMCA_reindex_reedSolomon_eq eqv x D (fun _ => rfl)]
    exact epsMCA_mono _ hδ_le_δJ
  have hstep2 : epsMCA (F := F) (ReedSolomon.code x (d + 1) : Set (Fin nNat → F)) δJ ≤
      ENNReal.ofReal (((8 / 3 : ℝ) * nNat * johnsonT nNat d (η : ℝ) ^ 3 /
        johnsonRhoMinus nNat d) / (Fintype.card F : ℝ)) := by
    rw [epsMCA_eq_mcaError]
    have hcoe : (δJ : ℝ) = 1 - johnsonAgreement nNat d (η : ℝ) := rfl
    rw [hcoe]
    refine (ReedSolomon.mcaError_affineLine_johnson_le x hd1 hdn2 hηR).trans ?_
    refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (johnsonExceptionCount_lt_closed hd1 hdn2 hηR (Nat.le_ceil _)).le
  refine hstep1.trans (hstep2.trans (ENNReal.ofReal_le_ofReal ?_))
  have h1_le_inv : 1 ≤ 1 / (η : ℝ) := (le_div_iff₀ hηR).mpr (by linarith)
  have hrho_le_1 : johnsonRhoMinus nNat d ≤ 1 := (johnsonRhoMinus_lt_one (by omega)).le
  have hsqrt_le_1 : Real.sqrt (johnsonRhoMinus nNat d) ≤ 1 := Real.sqrt_le_one.mpr hrho_le_1
  have hceil_le :
      (⌈Real.sqrt (johnsonRhoMinus nNat d) / (2 * (η : ℝ))⌉₊ : ℝ) ≤ 3 / (2 * (η : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one
      (div_nonneg (Real.sqrt_nonneg (johnsonRhoMinus nNat d))
        (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ)))
    have hdiv_le : Real.sqrt (johnsonRhoMinus nNat d) / (2 * (η : ℝ)) ≤ 1 / (2 * (η : ℝ)) :=
      div_le_div_of_nonneg_right hsqrt_le_1 (by positivity)
    linarith [h1_le_inv, show 3 / (2 * (η : ℝ)) - 1 / (2 * (η : ℝ)) = 1 / (η : ℝ) by ring]
  have hM_le : (johnsonM nNat d (η : ℝ) : ℝ) ≤ 3 / (η : ℝ) := by
    unfold johnsonM
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · linarith [hceil_le, one_div_pos.mpr hηR,
        show 3 / (2 * (η : ℝ)) = (3 / 2) * (1 / (η : ℝ)) by ring,
        show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring]
    · rw [Nat.cast_ofNat]
      have : (3 : ℝ) * 1 ≤ 3 * (1 / (η : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le_inv (by norm_num)
      linarith [show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring]
  have hT_le : johnsonT nNat d (η : ℝ) ≤ 4 / (η : ℝ) := by
    unfold johnsonT
    linarith [hM_le, h1_le_inv,
      show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring,
      show 4 / (η : ℝ) = 4 * (1 / (η : ℝ)) by ring]
  have hT_nn : 0 ≤ johnsonT nNat d (η : ℝ) := by
    unfold johnsonT
    positivity
  have hrho_pos : 0 < johnsonRhoMinus nNat d := johnsonRhoMinus_pos hd1 (by omega)
  have hk_le_2d : (k : ℝ) ≤ 2 * (d : ℝ) := by
    have : k ≤ 2 * d := by dsimp [d]; omega
    exact_mod_cast this
  have hrho_ge : ((k : ℝ) / nNat) / 2 ≤ johnsonRhoMinus nNat d := by
    unfold johnsonRhoMinus
    have : (k : ℝ) / (2 * nNat) ≤ (d : ℝ) / nNat := by
      rw [div_le_div_iff₀ (by positivity) hnR]
      nlinarith
    linarith [show ((k : ℝ) / nNat) / 2 = (k : ℝ) / (2 * nNat) by ring]
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < (k : ℝ) / nNat := by positivity
  have hnum_le :
      (8 / 3 : ℝ) * nNat * johnsonT nNat d (η : ℝ) ^ 3 / johnsonRhoMinus nNat d ≤
        342 * (nNat : ℝ) / (((k : ℝ) / nNat) * (η : ℝ) ^ 3) := by
    calc (8 / 3 : ℝ) * nNat * johnsonT nNat d (η : ℝ) ^ 3 / johnsonRhoMinus nNat d
        ≤ (8 / 3 : ℝ) * nNat * (4 / (η : ℝ)) ^ 3 / (((k : ℝ) / nNat) / 2) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_nn hT_le 3) (by positivity))
            (by positivity) hrho_ge
      _ = (1024 / 3 : ℝ) * nNat / (((k : ℝ) / nNat) * (η : ℝ) ^ 3) := by
          field_simp [hηR.ne', hkR.ne']
          ring
      _ ≤ 342 * (nNat : ℝ) / (((k : ℝ) / nNat) * (η : ℝ) ^ 3) := by
          gcongr
          norm_num
  refine (div_le_div_of_nonneg_right hnum_le hqR.le).trans_eq ?_
  dsimp only [nNat]
  rw [div_div]
  exact congrArg ((342 * (Fintype.card I : ℝ)) / ·) (by ring)

/-- **Unit-constant `mcaConjecture`-shaped Johnson bound.**
Since `342 ≤ 2 ^ 9 ≤ n ^ 9` for `n ≥ 3`, the universal exponent triple `(c₁, c₂, c₃) = (10, 1, 3)`
bounds `epsMCA` over *all* finite fields and *all* injective domains whenever `η_J` is the slack
below the finite-length Johnson radius `1 - √((k - 1) / n)`. -/
theorem johnson_regime_mca_conjecture_analogue
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card I)
    {δ η : ℝ≥0} (hη : 0 < η)
    (hδ : (δ : ℝ) ≤ 1 - Real.sqrt (((k - 1 : ℕ) : ℝ) / Fintype.card I) - (η : ℝ)) :
    let n : ℝ := Fintype.card I
    let ρ : ℝ := (k : ℝ) / n
    epsMCA (F := F) (A := F) (ReedSolomon.code D k : Set (I → F)) δ ≤
      ENNReal.ofReal
        ((1 / (Fintype.card F : ℝ)) * n ^ (10 : ℝ) / (ρ ^ (1 : ℝ) * (η : ℝ) ^ (3 : ℝ))) := by
  refine (johnson_regime_mca_poly_bound D hk hkn hη hδ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn3 : 3 ≤ Fintype.card I := by omega
  have hn2 : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast (show 2 ≤ Fintype.card I by omega)
  have hn_pos : (0 : ℝ) < Fintype.card I := by positivity
  have h342 : (342 : ℝ) * (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) ^ (10 : ℕ) := by
    calc (342 : ℝ) * (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) * (Fintype.card I : ℝ) := by
          gcongr; norm_num
      _ ≤ (Fintype.card I : ℝ) ^ (9 : ℕ) * (Fintype.card I : ℝ) := by
          gcongr
      _ = (Fintype.card I : ℝ) ^ (10 : ℕ) := by ring
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < (k : ℝ) / Fintype.card I := by positivity
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 342 * (Fintype.card I : ℝ) /
        ((Fintype.card F : ℝ) * ((k : ℝ) / Fintype.card I) * (η : ℝ) ^ 3)
      ≤ (Fintype.card I : ℝ) ^ 10 /
        ((Fintype.card F : ℝ) * ((k : ℝ) / Fintype.card I) * (η : ℝ) ^ 3) := by
        gcongr
    _ = 1 / (Fintype.card F : ℝ) * (Fintype.card I : ℝ) ^ 10 /
        (((k : ℝ) / Fintype.card I) * (η : ℝ) ^ 3) := by
        field_simp [hqR.ne', hkR.ne', hηR.ne']

/-! ## §5 Sharp domain-size classification of `GrandChallenges.continuousMcaPrize` -/

private theorem prizeRate_floor_bounds {n : ℕ} (hn : 16 ≤ n) (j : Fin 4) :
    0 < ⌊prizeRates j * (n : ℝ≥0)⌋₊ ∧ ⌊prizeRates j * (n : ℝ≥0)⌋₊ < n := by
  have hnR : (16 : ℝ≥0) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ≥0) < n := by positivity
  fin_cases j <;> unfold prizeRates <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · refine ⟨Nat.pos_of_ne_zero (by intro h0; have := (Nat.floor_eq_zero.mp h0); linarith), ?_⟩
    exact (Nat.floor_lt (by positivity)).mpr (by linarith)
  · refine ⟨Nat.pos_of_ne_zero (by intro h0; have := (Nat.floor_eq_zero.mp h0); linarith), ?_⟩
    exact (Nat.floor_lt (by positivity)).mpr (by linarith)
  · refine ⟨Nat.pos_of_ne_zero (by intro h0; have := (Nat.floor_eq_zero.mp h0); linarith), ?_⟩
    exact (Nat.floor_lt (by positivity)).mpr (by linarith)
  · refine ⟨Nat.pos_of_ne_zero (by intro h0; have := (Nat.floor_eq_zero.mp h0); linarith), ?_⟩
    exact (Nat.floor_lt (by positivity)).mpr (by linarith)

/-- **Exact binomial characterization of `GrandChallenges.continuousMcaPrize` below `2 ^ 256`.**
Over *any* finite field with `|F| < 2 ^ 256` and *any* injective domain of size `n ≥ 16`,
`continuousMcaPrize D` holds if and only if all four minimal-circuit binomials fit inside the
128-bit integer budget `|F| / 2 ^ 128`. -/
theorem continuousMcaPrize_iff_choose_le
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : 16 ≤ Fintype.card I) (hq : Fintype.card F < 2 ^ 256) :
    continuousMcaPrize D ↔
      ∀ j : Fin 4,
        (Fintype.card I).choose (⌊prizeRates j * (Fintype.card I : ℝ≥0)⌋₊ + 1) ≤
          Fintype.card F / 2 ^ 128 := by
  rw [mcaPrize_iff_forall_epsMCA_one D]
  have heps : (epsStar : ℝ≥0∞) = ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
    norm_num [epsStar, prizeThreshold]
  refine forall_congr' fun j => ?_
  obtain ⟨hk_pos, hk_lt⟩ := prizeRate_floor_bounds hn j
  rw [heps]
  exact JointAdjacentFieldReview.endpoint_iff D hk_pos hk_lt hq

private theorem choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem floor_half_eq (n : ℕ) : ⌊prizeRates 0 * (n : ℝ≥0)⌋₊ = n / 2 := by
  rw [show prizeRates 0 = (1 / 2 : ℝ≥0) by norm_num [prizeRates]]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by positivity)]
    have hlt : (n : ℝ) < 2 * ((n / 2 : ℕ) + 1 : ℝ) := by
      have : n < 2 * (n / 2 + 1) := by omega
      exact_mod_cast this
    rw [ ← NNReal.coe_lt_coe]
    push_cast
    linarith
  · apply Nat.le_floor
    rw [← NNReal.coe_le_coe]
    push_cast
    have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hR : (2 : ℝ) * (n / 2 : ℕ) ≤ n := by exact_mod_cast this
    linarith

/-- **Universal `n = 132` impossibility for `GrandChallenges.continuousMcaPrize` below `2 ^ 256`.**
Over *every* finite field with `|F| < 2 ^ 256` and *every* injective evaluation domain (smooth or
arbitrary) of size `n ≥ 132`, `continuousMcaPrize D` is false: at rate `1 / 2`,
`n.choose (⌊n / 2⌋ + 1) ≥ 132.choose 65 > 2 ^ 128 > |F| / 2 ^ 128`. -/
theorem not_continuousMcaPrize_of_card_ge_132
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : 132 ≤ Fintype.card I) (hq : Fintype.card F < 2 ^ 256) :
    ¬ continuousMcaPrize D := by
  intro hprize
  have h0 := (continuousMcaPrize_iff_choose_le D (by omega) hq).mp hprize 0
  rw [floor_half_eq] at h0
  let n := Fintype.card I
  have hanchor : 2 ^ 128 < (132 : ℕ).choose 65 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide
  have hgrow1 : (132 : ℕ).choose 65 ≤ n.choose 65 := Nat.choose_le_choose 65 hn
  have hsymm : n.choose (n / 2 + 1) = n.choose (n - (n / 2 + 1)) :=
    (Nat.choose_symm (by omega)).symm
  have hgrow2 : n.choose 65 ≤ n.choose (n - (n / 2 + 1)) :=
    choose_mono_le_half (by dsimp only [n]; omega) (by dsimp only [n]; omega)
  have hbig : 2 ^ 128 < n.choose (n / 2 + 1) := by
    rw [hsymm]
    exact hanchor.trans_le (hgrow1.trans hgrow2)
  have hbud : Fintype.card F / 2 ^ 128 < 2 ^ 128 :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hq)
  exact (hbud.trans hbig).not_ge h0

/-- **Sharp dyadic ceiling `n ≤ 128` for smooth domains below `2 ^ 256`.** -/
theorem continuousMcaPrize_smooth_le_128
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hq : Fintype.card F < 2 ^ 256)
    (hprize : continuousMcaPrize D) :
    Fintype.card I ≤ 128 := by
  obtain ⟨t, ht⟩ := ReedSolomon.Smooth.h_card_pow2 (domain := D)
  by_contra hgt
  push Not at hgt
  have ht8 : 8 ≤ t := by
    by_contra ht7
    have : 2 ^ t ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hn256 : 256 ≤ Fintype.card I := by
    rw [ht]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ht8
  exact not_continuousMcaPrize_of_card_ge_132 D (by omega) hq hprize

/-- **BLS12-381 realizes `continuousMcaPrize` at the maximum smooth length `n = 128`.** -/
theorem bls_continuousMcaPrize_128 :
    ∃ D : Fin 128 ↪ ZMod BlsScalarSubgroup.P,
      Nonempty (ReedSolomon.Smooth D) ∧ continuousMcaPrize D := by
  classical
  obtain ⟨D, hSm, _⟩ := JointDyadicCeilings.bls_realizes (n := 128) (k := 64)
    (Or.inl rfl) ⟨7, by decide⟩ (Or.inl le_rfl)
  refine ⟨D, hSm, ?_⟩
  have hq : Fintype.card (ZMod BlsScalarSubgroup.P) < 2 ^ 256 := by
    rw [ZMod.card]
    norm_num [BlsScalarSubgroup.P]
  rw [continuousMcaPrize_iff_choose_le D (by simp) hq]
  have h65 : (128 : ℕ).choose 65 ≤ Fintype.card (ZMod BlsScalarSubgroup.P) / 2 ^ 128 := by
    rw [ZMod.card, Nat.choose_eq_descFactorial_div_factorial]
    decide
  intro j
  rw [Fintype.card_fin]
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩
  · change Nat.choose 128 (⌊prizeRates 0 * ((128 : ℕ) : ℝ≥0)⌋₊ + 1) ≤ _
    rw [floor_half_eq 128]
    exact h65
  · change Nat.choose 128 (⌊prizeRates 1 * ((128 : ℕ) : ℝ≥0)⌋₊ + 1) ≤ _
    have hf : ⌊prizeRates 1 * ((128 : ℕ) : ℝ≥0)⌋₊ = 32 := by
      unfold prizeRates; norm_num
    rw [hf]
    refine le_trans ?_ h65
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · change Nat.choose 128 (⌊prizeRates 2 * ((128 : ℕ) : ℝ≥0)⌋₊ + 1) ≤ _
    have hf : ⌊prizeRates 2 * ((128 : ℕ) : ℝ≥0)⌋₊ = 16 := by
      unfold prizeRates; norm_num
    rw [hf]
    refine le_trans ?_ h65
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · change Nat.choose 128 (⌊prizeRates 3 * ((128 : ℕ) : ℝ≥0)⌋₊ + 1) ≤ _
    have hf : ⌊prizeRates 3 * ((128 : ℕ) : ℝ≥0)⌋₊ = 8 := by
      unfold prizeRates; norm_num
    rw [hf]
    refine le_trans ?_ h65
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · omega

/-- **Field-sensitivity at `n = 128`: `FourRateListPrime246.domain` fails `continuousMcaPrize`.** -/
theorem not_prime246_continuousMcaPrize_128 :
    ¬ continuousMcaPrize FourRateListPrime246.domain := by
  classical
  have : Nonempty FourRateListPrime246.H :=
    Fintype.card_pos_iff.mp (by rw [FourRateListPrime246.card_H]; decide)
  intro hprize
  have hq : Fintype.card FourRateListPrime246.K < 2 ^ 256 := by
    rw [FourRateListPrime246.card_K]
    decide
  have h0 := (continuousMcaPrize_iff_choose_le FourRateListPrime246.domain
    (by rw [FourRateListPrime246.card_H]; decide) hq).mp hprize 0
  rw [FourRateListPrime246.card_H, floor_half_eq, FourRateListPrime246.card_K] at h0
  revert h0
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

#print axioms cs25BreakdownBelowConjectureBound_holds
#print axioms not_mcaConjecture
#print axioms exists_prime_gt_and_pow_two_dvd_pred
#print axioms not_smoothPrimeMcaConjectureLargeDomain
#print axioms not_smoothPrimeMcaConjectureAtRate
#print axioms johnson_regime_mca_poly_bound
#print axioms johnson_regime_mca_conjecture_analogue
#print axioms continuousMcaPrize_iff_choose_le
#print axioms not_continuousMcaPrize_of_card_ge_132
#print axioms continuousMcaPrize_smooth_le_128
#print axioms bls_continuousMcaPrize_128
#print axioms not_prime246_continuousMcaPrize_128

end ArkLib.ProximityGap.Frontier.CarbonMCAGenConjectureResolution
