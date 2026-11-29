/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# Universal Closed-Form Sylvester Valuations, Exact `d = 1` Rank Convexity, and `Final50Order` Cutoffs

Standalone, axiom-clean algebraic & combinatorial lemmas written in support of the prime-field
`d = 1` beyond-Johnson list decoding argument (`#142`/`#150`/`#166`).

Honesty boundary: nothing in this module mentions a Reed–Solomon code, a list, or a prime field.
Part 1 is genuine commutative algebra about Mathlib's `Polynomial.resultant`; its theorems are
DIVISIBILITY statements (lower bounds on the `π`-adic order of a resultant under coefficient
divisibility hypotheses), with no matching upper bound, so "valuation" below always means
"proved lower bound on the valuation". Parts 2-4 are identities and inequalities about the
locally defined counting functions `ldRankD1`, `colDim`, `dimD1`, `final50Rhs`; that these
functions equal the ranks, dimensions and cofactor counts of the interpolation argument is part of
the written (unformalized) argument.

1. **Universal Closed-Form Sylvester Valuation Engine (ZERO hardcoded tables):**
   - `pow_dvd_resultant_resOrdExact`: over any commutative ring `R`, explicit 1-line Hungarian
     potentials prove `π ^ resOrdExact df mf dg mg ∣ Polynomial.resultant f g df dg`.
   - `pow_dvd_resultant_psiTrue` & `psiTrue_tail_eq`: the local-contact `Res_{Y₀}(A, B)`
     divisibility bound `π ^ psiTrue k da db ∣ resultant` for ALL `k, da, db ∈ ℕ`, plus exact
     linear tail growth of the function
     `psiTrue (max da db + 3 + Δ) da db = psiTrue (max da db + 3) da db + Δ * (da + db)`.
   - `pow_dvd_resultant_psiDiscABiMult` & `pow_dvd_resultant_psiDiscA`: discriminant
     divisibility bounds for `Res_{Y₀}(A₁, ∂_{Y₀} A₁)` under general multiplicity `s` and under the
     tight-node `a_{0, k-1} = 0` hit (bumping only row `2 * (k - 2)` by `+1`).
2. **Exact `d = 1` Rank Closed Form & Convexity (`ldRankD1`):**
   - `ldRankD1_row_eq`: exact per-row identity `(h + 1) * (i + s - h + 1)`.
   - `ldRankD1_closed_form`: exact `O(1)` formula
     `6 * ldRankD1 m s + 3 * (s + 1) * m * s = (s + 1) * (3 * m^2 + 3 * m + 2 * s^2 + s)`
     for all `2 * s ≤ m`.
   - `ldRankD1_step_mono` & `ldRankD1_sub_le_linear`: convexity of `ldRankD1` in `m`, yielding the
     exact linear upper bound on quotient-contact rank cost for EVERY `k ∈ ℕ`.
3. **Exact `dimD1` Quadratic Sandwich & `Final50Order` Weighted Cofactor Cutoffs:**
   - `colDim_quad_sandwich` & `dimD1_affine_lower_bound`: proves that verifying an affine line
     `V0 + V1 * ω` at the two endpoints `ω = 1` and `ω = omMax` establishes it for EVERY continuous
     `ω = (W_f + 1) / w ∈ [1, omMax]` with ZERO floor-rounding or grid gap.
   - `final50Rhs_antitone_Wf` & `final50Rhs_antitone_df`: antitonicity of the `Final50Order`
     weighted cofactor RHS, plus concrete kernel-verified cutoffs and quotient-contact endpoint
     bounds at `n = 2^30` for Rate `1/8` (`e = 694,116,763`, `ω_cut = 28/5`) and Rate `1/16`
     (`e = 805,306,371`, `ω_cut = 33/5`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

open Finset Matrix Polynomial BigOperators

namespace ArkLib.ProximityGap.Frontier.DrdosSylvesterRank

/-! ### Part 1: Universal Closed-Form Sylvester Valuation Engine -/

/-- Exact unweighted Sylvester resultant order lower bound:
`dg * (mf - min df mf) + df * (mg - min dg mg) + min df mf * min dg mg`. -/
def resOrdExact (df mf dg mg : ℕ) : ℕ :=
  dg * (mf - min df mf) + df * (mg - min dg mg) + min df mf * min dg mg

/-- Closed-form lower bound for the `Res_{Y₀}(A, B)` valuation at a local contact node of order
`k` (the divisibility is `pow_dvd_resultant_psiTrue`; sharpness is intended, not proved). -/
def psiTrue (k da db : ℕ) : ℕ :=
  if k = 0 then 0
  else if da = 0 then db * (if k = 1 then 1 else k - 1)
  else if db = 0 then da * k
  else if k = 1 then 1
  else resOrdExact da (k - 1) db (k - 1) + if k = da + 1 ∧ da < db then db - da else 0

/-- Closed-form lower bound for the `Res_{Y₀}(A₁, ∂_{Y₀} A₁)` valuation from bivariate
multiplicity `s` alone (`pow_dvd_resultant_psiDiscABiMult`; sharpness is not proved). -/
def psiDiscABiMult (s d1 : ℕ) : ℕ :=
  if d1 = 0 ∨ s = 0 then 0 else resOrdExact d1 s (d1 - 1) (s - 1)

/-- Closed-form lower bound for the `Res_{Y₀}(A₁, ∂_{Y₀} A₁)` valuation at a tight contact node
(`u = m = 0`, `a_{0, k-1} = 0`); see `pow_dvd_resultant_psiDiscA`. Sharpness is not proved. -/
def psiDiscA (k d1 : ℕ) : ℕ :=
  if k ≤ 1 ∨ d1 = 0 then 0
  else resOrdExact d1 (k - 1) (d1 - 1) (k - 2) + if k ≤ d1 + 1 then 1 else 0

/-- Exact linear tail growth of `psiTrue` for `k ≥ max da db + 3`. -/
theorem psiTrue_tail_eq (da db Δ : ℕ) :
    psiTrue (max da db + 3 + Δ) da db = psiTrue (max da db + 3) da db + Δ * (da + db) := by
  unfold psiTrue resOrdExact
  by_cases hda : da = 0
  · subst hda
    have h1 : db + 3 + Δ ≠ 0 := by omega
    have h2 : db + 3 + Δ ≠ 1 := by omega
    have h3 : db + 3 ≠ 0 := by omega
    have h4 : db + 3 ≠ 1 := by omega
    simp only [Nat.zero_max, h1, h2, h3, h4, ↓reduceIte, zero_add]
    have hsub1 : db + 3 + Δ - 1 = db + 2 + Δ := by omega
    have hsub2 : db + 3 - 1 = db + 2 := by omega
    rw [hsub1, hsub2]; ring
  · by_cases hdb : db = 0
    · subst hdb
      have h1 : da + 3 + Δ ≠ 0 := by omega
      have h2 : da + 3 ≠ 0 := by omega
      simp only [Nat.max_zero, hda, h1, h2, ↓reduceIte, add_zero]; ring
    · have h1 : max da db + 3 + Δ ≠ 0 := by omega
      have h2 : max da db + 3 ≠ 0 := by omega
      have h3 : max da db + 3 + Δ ≠ 1 := by omega
      have h4 : max da db + 3 ≠ 1 := by omega
      have h5 : ¬(max da db + 3 + Δ = da + 1 ∧ da < db) := by omega
      have h6 : ¬(max da db + 3 = da + 1 ∧ da < db) := by omega
      simp only [h1, h2, h3, h4, h5, h6, hda, hdb, ↓reduceIte, add_zero]
      have hma1 : min da (max da db + 3 + Δ - 1) = da := by omega
      have hmb1 : min db (max da db + 3 + Δ - 1) = db := by omega
      have hma2 : min da (max da db + 3 - 1) = da := by omega
      have hmb2 : min db (max da db + 3 - 1) = db := by omega
      rw [hma1, hmb1, hma2, hmb2]
      have hsubA : max da db + 3 + Δ - 1 - da = (max da db + 3 - 1 - da) + Δ := by omega
      have hsubB : max da db + 3 + Δ - 1 - db = (max da db + 3 - 1 - db) + Δ := by omega
      rw [hsubA, hsubB]; ring

theorem psiDiscABiMult_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (d1 : ℕ) :
    psiDiscABiMult s₁ d1 ≤ psiDiscABiMult s₂ d1 := by
  unfold psiDiscABiMult resOrdExact
  by_cases hd : d1 = 0
  · simp [hd]
  · by_cases hs1 : s₁ = 0
    · simp [hs1]
    · have hs2 : s₂ ≠ 0 := by omega
      simp only [hd, hs1, hs2, or_self, ↓reduceIte]
      have h1 : s₁ - min d1 s₁ ≤ s₂ - min d1 s₂ := by omega
      have h2 : s₁ - 1 - min (d1 - 1) (s₁ - 1) ≤ s₂ - 1 - min (d1 - 1) (s₂ - 1) := by omega
      have h3 : min d1 s₁ ≤ min d1 s₂ := by omega
      have h4 : min (d1 - 1) (s₁ - 1) ≤ min (d1 - 1) (s₂ - 1) := by omega
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))
        (Nat.mul_le_mul h3 h4)

/-- Self-contained Hungarian-potential Sylvester divisibility lemma over any commutative ring. -/
private theorem pow_dvd_resultant_of_potentials {R : Type*} [CommRing R] (π : R)
    (f g : R[X]) (m n B : ℕ) (ordF ordG : ℕ → ℕ)
    (hf : ∀ k ≤ m, π ^ ordF k ∣ f.coeff k)
    (hg : ∀ k ≤ n, π ^ ordG k ∣ g.coeff k)
    (u v : Fin (m + n) → ℤ)
    (hL : ∀ (i : Fin (m + n)) (j : Fin m), (j : ℕ) ≤ (i : ℕ) → (i : ℕ) ≤ (j : ℕ) + n →
      u i + v (Fin.castAdd n j) ≤ (ordG ((i : ℕ) - (j : ℕ)) : ℤ))
    (hR : ∀ (i : Fin (m + n)) (j : Fin n), (j : ℕ) ≤ (i : ℕ) → (i : ℕ) ≤ (j : ℕ) + m →
      u i + v (Fin.natAdd m j) ≤ (ordF ((i : ℕ) - (j : ℕ)) : ℤ))
    (hB : (B : ℤ) ≤ (∑ i : Fin (m + n), u i) + (∑ j : Fin (m + n), v j)) :
    π ^ B ∣ Polynomial.resultant f g m n := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  by_cases hzero : ∃ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    have hprod : (∏ i : Fin (m + n), Polynomial.sylvester f g m n (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hprod, smul_zero]; exact dvd_zero _
  · push Not at hzero
    let w : Fin (m + n) → ℕ := fun j =>
      j.addCases (fun j₁ => ordG ((σ (Fin.castAdd n j₁) : ℕ) - (j₁ : ℕ)))
                 (fun j₁ => ordF ((σ (Fin.natAdd m j₁) : ℕ) - (j₁ : ℕ)))
    have hcol : ∀ j : Fin (m + n),
        π ^ (w j) ∣ Polynomial.sylvester f g m n (σ j) j ∧ u (σ j) + v j ≤ (w j : ℤ) := by
      intro j
      induction j using Fin.addCases with
      | left j₁ =>
          have hne := hzero (Fin.castAdd n j₁)
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
          have hIcc : (j₁ : ℕ) ≤ (σ (Fin.castAdd n j₁) : ℕ) ∧
              (σ (Fin.castAdd n j₁) : ℕ) ≤ (j₁ : ℕ) + n := by
            by_contra hnot; exact hne (by simp [hnot])
          simp only [hIcc, and_self, ite_true, w, Fin.addCases_left]
          exact ⟨hg _ (by omega), hL (σ (Fin.castAdd n j₁)) j₁ hIcc.1 hIcc.2⟩
      | right j₁ =>
          have hne := hzero (Fin.natAdd m j₁)
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
          have hIcc : (j₁ : ℕ) ≤ (σ (Fin.natAdd m j₁) : ℕ) ∧
              (σ (Fin.natAdd m j₁) : ℕ) ≤ (j₁ : ℕ) + m := by
            by_contra hnot; exact hne (by simp [hnot])
          simp only [hIcc, and_self, ite_true, w, Fin.addCases_right]
          exact ⟨hf _ (by omega), hR (σ (Fin.natAdd m j₁)) j₁ hIcc.1 hIcc.2⟩
    have hsumW : (B : ℤ) ≤ ((∑ j : Fin (m + n), w j : ℕ) : ℤ) := by
      calc (B : ℤ) ≤ (∑ i : Fin (m + n), u i) + (∑ j : Fin (m + n), v j) := hB
        _ = (∑ j : Fin (m + n), u (σ j)) + (∑ j : Fin (m + n), v j) := by rw [Equiv.sum_comp σ u]
        _ = ∑ j : Fin (m + n), (u (σ j) + v j) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ j : Fin (m + n), (w j : ℤ) := Finset.sum_le_sum fun j _ => (hcol j).2
        _ = ((∑ j : Fin (m + n), w j : ℕ) : ℤ) := by simp
    have hdvd_prod : π ^ B ∣ ∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j := by
      refine (pow_dvd_pow π (Int.ofNat_le.mp hsumW)).trans ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => (hcol j).1
    obtain ⟨c, hc⟩ := hdvd_prod
    exact ⟨Equiv.Perm.sign σ • c, by rw [hc, mul_smul_comm]⟩

private lemma two_mul_sum_range_id (t : ℕ) : 2 * ∑ r ∈ Finset.range t, r = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel]; ring

private lemma sum_range_sub_eq_sum_range_id (t : ℕ) :
    ∑ r ∈ Finset.range t, (t - 1 - r) = ∑ r ∈ Finset.range t, r := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have hshift : ∑ x ∈ Finset.range k, (k - (x + 1)) = ∑ x ∈ Finset.range k, (k - 1 - x) :=
      Finset.sum_congr rfl fun x _ => by omega
    rw [hshift, ih, add_comm]

/-- Elementary triangular sum `2 * ∑_{r < M} (t - 1 - r) = t * (t - 1)` whenever `t ≤ M`. -/
private lemma two_mul_sum_sub_fin (t M : ℕ) (ht : t ≤ M) :
    2 * ∑ r : Fin M, (t - 1 - (r : ℕ)) = t * (t - 1) := by
  have h1 : (∑ r : Fin M, (t - 1 - (r : ℕ))) = ∑ r ∈ Finset.range M, (t - 1 - r) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
  have hsplit : ∑ r ∈ Finset.range M, (t - 1 - r) = ∑ r ∈ Finset.range t, (t - 1 - r) := by
    have hM : M = t + (M - t) := (Nat.add_sub_of_le ht).symm
    rw [hM, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range (M - t), (t - 1 - (t + x)) = 0 :=
      Finset.sum_eq_zero fun x _ => by omega
    rw [hzero, add_zero]
  rw [h1, hsplit, sum_range_sub_eq_sum_range_id, two_mul_sum_range_id]

/-- **Universal Closed-Form Sylvester Valuation Theorem (`resOrdExact`).** -/
theorem pow_dvd_resultant_resOrdExact {R : Type*} [CommRing R] (π : R)
    (f g : R[X]) (df mf dg mg : ℕ)
    (hf : ∀ i ≤ df, π ^ (mf - i) ∣ f.coeff i)
    (hg : ∀ j ≤ dg, π ^ (mg - j) ∣ g.coeff j) :
    π ^ resOrdExact df mf dg mg ∣ Polynomial.resultant f g df dg := by
  let p := min df mf
  let q := min dg mg
  let eA := mf - p
  let eB := mg - q
  let u : Fin (df + dg) → ℤ := fun r => ((p + q - 1 - (r : ℕ) : ℕ) : ℤ)
  let v : Fin (df + dg) → ℤ := fun c =>
    c.addCases
      (fun j => (eB : ℤ) - ((p - 1 - (j : ℕ) : ℕ) : ℤ))
      (fun j => (eA : ℤ) - ((q - 1 - (j : ℕ) : ℕ) : ℤ))
  refine pow_dvd_resultant_of_potentials π f g df dg (resOrdExact df mf dg mg)
    (fun i => mf - i) (fun j => mg - j) hf hg u v ?_ ?_ ?_
  · intro i j hji hle; simp only [u, v, Fin.addCases_left, p, q, eA, eB]; omega
  · intro i j hji hle; simp only [u, v, Fin.addCases_right, p, q, eA, eB]; omega
  · have hu := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin (p + q) (df + dg) (by omega))
    have hp := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin p df (by omega))
    have hq := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin q dg (by omega))
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hu hp hq
    have hv : 2 * (∑ c : Fin (df + dg), v c) =
        2 * ((df : ℤ) * (eB : ℤ) + (dg : ℤ) * (eA : ℤ)) -
        ((p : ℤ) * ((p - 1 : ℕ) : ℤ) + (q : ℤ) * ((q - 1 : ℕ) : ℤ)) := by
      rw [Fin.sum_univ_add]
      simp only [v, Fin.addCases_left, Fin.addCases_right, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have htri : ((p + q : ℕ) : ℤ) * ((p + q - 1 : ℕ) : ℤ) -
        ((p : ℤ) * ((p - 1 : ℕ) : ℤ) + (q : ℤ) * ((q - 1 : ℕ) : ℤ)) = 2 * ((p : ℤ) * (q : ℤ)) := by
      cases p with
      | zero => simp
      | succ p' =>
        cases q with
        | zero => simp
        | succ q' =>
          have h1 : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
          rw [h1]; simp only [Nat.add_sub_cancel]; push_cast; ring
    have hres : (resOrdExact df mf dg mg : ℤ) =
        (dg : ℤ) * (eA : ℤ) + (df : ℤ) * (eB : ℤ) + (p : ℤ) * (q : ℤ) := by
      simp only [resOrdExact, p, q, eA, eB, Nat.cast_add, Nat.cast_mul]
    have hu' : 2 * (∑ r : Fin (df + dg), u r) = ((p + q : ℕ) : ℤ) * ((p + q - 1 : ℕ) : ℤ) := hu
    linarith

/-- **Universal local-contact `Res_{Y₀}(A, B)` valuation lower bound (`psiTrue`).** Under the
stated coefficient-divisibility profile, `π ^ psiTrue k da db` divides the resultant. -/
theorem pow_dvd_resultant_psiTrue {R : Type*} [CommRing R] (π : R)
    (f g : R[X]) (k da db : ℕ)
    (hf : ∀ i ≤ da, π ^ (if k = 0 then 0 else if k = 1 then (if i = 0 then 1 else 0)
        else if i < k - 1 then k - 1 - i else if i = k - 1 then 1 else 0) ∣ f.coeff i)
    (hg : ∀ j ≤ db, π ^ (if k = 0 then 0 else if j = 0 then k else k - 1 - j) ∣ g.coeff j) :
    π ^ psiTrue k da db ∣ Polynomial.resultant f g da db := by
  by_cases hk0 : k = 0
  · subst hk0; simp [psiTrue]
  · by_cases hda : da = 0
    · subst hda
      have hf' : ∀ i ≤ 0, π ^ ((if k = 1 then 1 else k - 1) - i) ∣ f.coeff i := by
        intro i hi; have hi0 : i = 0 := by omega
        subst hi0; have h := hf 0 (le_refl 0)
        by_cases hk1 : k = 1
        · subst hk1; simpa using h
        · have hk2 : 0 < k - 1 := by omega
          simpa [hk0, hk1, hk2] using h
      have hres := pow_dvd_resultant_resOrdExact π f g 0 (if k = 1 then 1 else k - 1) db 0 hf'
        (fun j _ => by simp)
      simpa [psiTrue, hk0, resOrdExact] using hres
    · by_cases hdb : db = 0
      · subst hdb
        have hg' : ∀ j ≤ 0, π ^ (k - j) ∣ g.coeff j := by
          intro j hj; have hj0 : j = 0 := by omega
          subst hj0; simpa [hk0] using hg 0 (le_refl 0)
        have hres := pow_dvd_resultant_resOrdExact π f g da 0 0 k (fun i _ => by simp) hg'
        simpa [psiTrue, hk0, hda, resOrdExact] using hres
      · by_cases hk1 : k = 1
        · subst hk1
          have hf' : ∀ i ≤ da, π ^ (1 - i) ∣ f.coeff i := by
            intro i hi; have h := hf i hi
            by_cases hi0 : i = 0
            · subst hi0; simpa using h
            · have : 1 - i = 0 := by omega
              rw [this]; simp
          have hg' : ∀ j ≤ db, π ^ (1 - j) ∣ g.coeff j := by
            intro j hj; have h := hg j hj
            by_cases hj0 : j = 0
            · subst hj0; simpa using h
            · have : 1 - j = 0 := by omega
              rw [this]; simp
          have hres := pow_dvd_resultant_resOrdExact π f g da 1 db 1 hf' hg'
          have hval : resOrdExact da 1 db 1 = 1 := by
            unfold resOrdExact
            have h1 : min da 1 = 1 := by omega
            have h2 : min db 1 = 1 := by omega
            rw [h1, h2]; simp
          simpa [psiTrue, hda, hdb, hval] using hres
        · by_cases hbonus : k = da + 1 ∧ da < db
          · rcases hbonus with ⟨hkda, hdab⟩
            have hordF : ∀ i ≤ da, π ^ (1 + (da - 1 - i)) ∣ f.coeff i := by
              intro i hi; have h := hf i hi
              have hle : 1 + (da - 1 - i) ≤ (if k = 0 then 0 else if k = 1 then
                  (if i = 0 then 1 else 0) else if i < k - 1 then k - 1 - i
                  else if i = k - 1 then 1 else 0) := by
                simp only [hk0, hk1, ↓reduceIte]
                by_cases hlt : i < k - 1
                · simp [hlt]; omega
                · have heq : i = k - 1 := by omega
                  simp [heq]; omega
              exact (pow_dvd_pow π hle).trans h
            have hordG : ∀ j ≤ db, π ^ (da - j) ∣ g.coeff j := by
              intro j hj; have h := hg j hj
              have hle : da - j ≤ (if k = 0 then 0 else if j = 0 then k else k - 1 - j) := by
                by_cases hj0 : j = 0 <;> simp [hk0, hj0] <;> omega
              exact (pow_dvd_pow π hle).trans h
            let p := da - 1
            let q := da
            let u : Fin (da + db) → ℤ := fun r => ((p + q - 1 - (r : ℕ) : ℕ) : ℤ)
            let v : Fin (da + db) → ℤ := fun c =>
              c.addCases
                (fun j => -((p - 1 - (j : ℕ) : ℕ) : ℤ))
                (fun j => 1 - ((q - 1 - (j : ℕ) : ℕ) : ℤ))
            have htarget : psiTrue k da db = p * q + db := by
              unfold psiTrue resOrdExact
              have hda1_ne0 : da + 1 ≠ 0 := by omega
              have hda1_ne1 : da + 1 ≠ 1 := by omega
              simp only [hkda, hda1_ne0, hda1_ne1, hda, hdb, hdab, and_self, ↓reduceIte]
              have hm1 : min da (da + 1 - 1) = da := by omega
              have hm2 : min db (da + 1 - 1) = da := by omega
              rw [hm1, hm2]
              have : da + 1 - 1 - da = 0 := by omega
              rw [this]; simp only [mul_zero, add_zero, p, q]
              have h1 : (da - 1) * da + da = da * da := by
                cases da with
                | zero => omega
                | succ d' => simp only [Nat.add_sub_cancel]; ring
              omega
            rw [htarget]
            refine pow_dvd_resultant_of_potentials π f g da db (p * q + db)
              (fun i => 1 + (da - 1 - i)) (fun j => da - j) hordF hordG u v ?_ ?_ ?_
            · intro i j hji hle; simp only [u, v, Fin.addCases_left, p, q]; omega
            · intro i j hji hle; simp only [u, v, Fin.addCases_right, p, q]; omega
            · have hu := congrArg (Nat.cast (R := ℤ))
                (two_mul_sum_sub_fin (p + q) (da + db) (by omega))
              have hp := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin p da (by omega))
              have hq := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin q db (by omega))
              simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hu hp hq
              have hv : 2 * (∑ c : Fin (da + db), v c) =
                  2 * (db : ℤ) - ((p : ℤ) * ((p - 1 : ℕ) : ℤ) + (q : ℤ) * ((q - 1 : ℕ) : ℤ)) := by
                rw [Fin.sum_univ_add]
                simp only [v, Fin.addCases_left, Fin.addCases_right, Finset.sum_neg_distrib,
                  Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one]
                linarith
              have htri : ((p + q : ℕ) : ℤ) * ((p + q - 1 : ℕ) : ℤ) -
                  ((p : ℤ) * ((p - 1 : ℕ) : ℤ) + (q : ℤ) * ((q - 1 : ℕ) : ℤ)) =
                  2 * ((p : ℤ) * (q : ℤ)) := by
                have hq_pos : 1 ≤ q := by dsimp only [q]; omega
                cases hp0 : p with
                | zero => simp
                | succ p' =>
                  cases hq0 : q with
                  | zero => omega
                  | succ q' =>
                    have h1 : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
                    rw [h1]; simp only [Nat.add_sub_cancel]; push_cast; ring
              have hu' : 2 * (∑ r : Fin (da + db), u r) =
                  ((p + q : ℕ) : ℤ) * ((p + q - 1 : ℕ) : ℤ) := hu
              simp only [Nat.cast_add, Nat.cast_mul]
              linarith
          · have htarget : psiTrue k da db = resOrdExact da (k - 1) db (k - 1) := by
              unfold psiTrue; simp [hk0, hda, hdb, hk1, hbonus]
            rw [htarget]
            refine pow_dvd_resultant_resOrdExact π f g da (k - 1) db (k - 1) ?_ ?_
            · intro i hi; have h := hf i hi
              have hle : k - 1 - i ≤ (if k = 0 then 0 else if k = 1 then
                  (if i = 0 then 1 else 0) else if i < k - 1 then k - 1 - i
                  else if i = k - 1 then 1 else 0) := by
                simp only [hk0, hk1, ↓reduceIte]; split_ifs <;> omega
              exact (pow_dvd_pow π hle).trans h
            · intro j hj; have h := hg j hj
              have hle : k - 1 - j ≤ (if k = 0 then 0 else if j = 0 then k else k - 1 - j) := by
                by_cases hj0 : j = 0
                · simp [hk0, hj0]
                · simp [hk0, hj0]
              exact (pow_dvd_pow π hle).trans h

/-- **Universal `Disc_{Y₀}(A₁)` Valuation from Multiplicity `s` (`psiDiscABiMult`).** -/
theorem pow_dvd_resultant_psiDiscABiMult {R : Type*} [CommRing R] (π : R)
    (f : R[X]) (d1 s : ℕ)
    (hf : ∀ i ≤ d1, π ^ (s - i) ∣ f.coeff i) :
    π ^ psiDiscABiMult s d1 ∣ Polynomial.resultant f f.derivative d1 (d1 - 1) := by
  unfold psiDiscABiMult
  split_ifs with h0
  · simp
  · push Not at h0
    refine pow_dvd_resultant_resOrdExact π f f.derivative d1 s (d1 - 1) (s - 1) hf ?_
    intro j hj
    rw [Polynomial.coeff_derivative]
    have h := hf (j + 1) (by omega)
    have heq : s - (j + 1) = s - 1 - j := by omega
    rw [heq] at h
    exact dvd_mul_of_dvd_left h _

/-- **Universal Tight-Node `Disc_{Y₀}(A₁)` Valuation (`a_{0, k-1} = 0` Single-Row Bump).** -/
theorem pow_dvd_resultant_psiDiscA {R : Type*} [CommRing R] (π : R)
    (f : R[X]) (k d1 : ℕ)
    (hf : ∀ i ≤ d1, π ^ (if i < k - 1 then k - 1 - i else if i = k - 1 then 1 else 0) ∣
      f.coeff i) :
    π ^ psiDiscA k d1 ∣ Polynomial.resultant f f.derivative d1 (d1 - 1) := by
  unfold psiDiscA
  split_ifs with h0 hle
  · simp
  · push Not at h0
    rcases h0 with ⟨hk2, hd1⟩
    let m := k - 1
    have hmd : m ≤ d1 := by omega
    let rBump : ℕ := 2 * (m - 1)
    have hrBump : rBump < d1 + (d1 - 1) := by omega
    let ordF : ℕ → ℕ := fun i => if i < m then m - i else if i = m then 1 else 0
    let ordG : ℕ → ℕ := fun j => ordF (j + 1)
    have hg : ∀ j ≤ d1 - 1, π ^ ordG j ∣ f.derivative.coeff j := by
      intro j hj
      rw [Polynomial.coeff_derivative]
      exact dvd_mul_of_dvd_left (hf (j + 1) (by omega)) _
    let u : Fin (d1 + (d1 - 1)) → ℤ := fun r =>
      ((2 * m - 2 - (r : ℕ) : ℕ) : ℤ) + if (r : ℕ) = rBump then 1 else 0
    let v : Fin (d1 + (d1 - 1)) → ℤ := fun c =>
      c.addCases
        (fun j => -((m - 1 - (j : ℕ) : ℕ) : ℤ))
        (fun j => -((m - 2 - (j : ℕ) : ℕ) : ℤ))
    have hval : resOrdExact d1 m (d1 - 1) (m - 1) + 1 = m * (m - 1) + 1 := by
      unfold resOrdExact
      have h1 : min d1 m = m := by omega
      have h2 : min (d1 - 1) (m - 1) = m - 1 := by omega
      rw [h1, h2]; simp
    rw [show k - 1 = m from rfl, show k - 2 = m - 1 by omega, hval]
    refine pow_dvd_resultant_of_potentials π f f.derivative d1 (d1 - 1) (m * (m - 1) + 1)
      ordF ordG hf hg u v ?_ ?_ ?_
    · intro i j hji hle_ij
      simp only [u, v, Fin.addCases_left, ordG, ordF, m, rBump]
      split_ifs <;> omega
    · intro i j hji hle_ij
      simp only [u, v, Fin.addCases_right, ordF, m, rBump]
      split_ifs <;> omega
    · have hu_base := congrArg (Nat.cast (R := ℤ))
        (two_mul_sum_sub_fin (2 * m - 1) (d1 + (d1 - 1)) (by omega))
      have hp := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin m d1 hmd)
      have hq := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_sub_fin (m - 1) (d1 - 1) (by omega))
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at hu_base hp hq
      have hbump_sum : (∑ r : Fin (d1 + (d1 - 1)),
          (if (r : ℕ) = rBump then (1 : ℤ) else 0)) = 1 := by
        let rFin : Fin (d1 + (d1 - 1)) := ⟨rBump, hrBump⟩
        have hiff : ∀ r : Fin (d1 + (d1 - 1)),
            (if (r : ℕ) = rBump then (1 : ℤ) else 0) = (if r = rFin then 1 else 0) := fun r => by
          simp [Fin.ext_iff, rFin]
        simp_rw [hiff]
        rw [Finset.sum_ite_eq' Finset.univ rFin]
        simp
      have hu_eq : 2 * (∑ r : Fin (d1 + (d1 - 1)), u r) =
          ((2 * m - 1 : ℕ) : ℤ) * ((2 * m - 2 : ℕ) : ℤ) + 2 := by
        simp only [u, Finset.sum_add_distrib]
        rw [hbump_sum]
        have h2 : 2 * m - 1 - 1 = 2 * m - 2 := by omega
        rw [h2] at hu_base
        linarith
      have hv_eq : 2 * (∑ c : Fin (d1 + (d1 - 1)), v c) =
          -((m : ℤ) * ((m - 1 : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) * ((m - 2 : ℕ) : ℤ)) := by
        rw [Fin.sum_univ_add]
        simp only [v, Fin.addCases_left, Fin.addCases_right, Finset.sum_neg_distrib]
        have h3 : m - 1 - 1 = m - 2 := by omega
        rw [h3] at hq
        linarith
      have htri : ((2 * m - 1 : ℕ) : ℤ) * ((2 * m - 2 : ℕ) : ℤ) -
          ((m : ℤ) * ((m - 1 : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) * ((m - 2 : ℕ) : ℤ)) =
          2 * ((m : ℤ) * ((m - 1 : ℕ) : ℤ)) := by
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => simp
          | succ m'' =>
            have h1 : 2 * (m'' + 1 + 1) - 1 = 2 * m'' + 3 := by omega
            have h2 : 2 * (m'' + 1 + 1) - 2 = 2 * m'' + 2 := by omega
            have h3 : m'' + 1 + 1 - 1 = m'' + 1 := by omega
            have h4 : m'' + 1 + 1 - 2 = m'' := by omega
            rw [h1, h2, h3, h4]; push_cast; ring
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      linarith
  · push Not at h0 hle
    have hf' : ∀ i ≤ d1, π ^ (k - 1 - i) ∣ f.coeff i := by
      intro i hi; have hlt : i < k - 1 := by omega
      simpa [hlt] using hf i hi
    have hbm := pow_dvd_resultant_psiDiscABiMult π f d1 (k - 1) hf'
    have hne : ¬(d1 = 0 ∨ k - 1 = 0) := by omega
    simpa [psiDiscABiMult, hne, show k - 2 = k - 1 - 1 by omega] using hbm

/-! ### Part 2: Exact `ldRankD1` Closed Form & Convexity -/

/-- Counting function intended to equal the prime-field `d = 1` per-node evaluation rank
`rank₁(m, s)` (without degree truncation). The identification with an actual rank is part of the
written argument; this module only proves identities about the sum itself. -/
def ldRankD1 (m s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + s + 1),
    (min (min (m - 1 - i) j) (min i j - (j - s)) + 1)

/-- Exact closed-form row sum of `ldRankD1` for every `(m, s, i)`. -/
theorem ldRankD1_row_eq (m s i : ℕ) (hi : i < m) :
    (∑ j ∈ Finset.range (i + s + 1), (min (min (m - 1 - i) j) (min i j - (j - s)) + 1)) =
    (min (m - 1 - i) (min i s) + 1) * (i + s - min (m - 1 - i) (min i s) + 1) := by
  set h := min (m - 1 - i) (min i s)
  set L := i + s
  have h2L : 2 * h ≤ L := by omega
  have hsim : ∀ j ∈ Finset.range (L + 1),
      min (min (m - 1 - i) j) (min i j - (j - s)) + 1 = min h (min j (L - j)) + 1 := by
    intro j hj; rw [Finset.mem_range] at hj; omega
  rw [Finset.sum_congr rfl hsim]
  have hsplit1 : L + 1 = h + (L + 1 - 2 * h) + h := by omega
  rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add]
  have hp1 : ∑ x ∈ Finset.range h, (min h (min x (L - x)) + 1) = ∑ x ∈ Finset.range h, (x + 1) :=
    Finset.sum_congr rfl fun x hx => by rw [Finset.mem_range] at hx; omega
  have hp2 : ∑ x ∈ Finset.range (L + 1 - 2 * h), (min h (min (h + x) (L - (h + x))) + 1) =
      (L + 1 - 2 * h) * (h + 1) := by
    have hc : ∀ x ∈ Finset.range (L + 1 - 2 * h),
        min h (min (h + x) (L - (h + x))) + 1 = h + 1 := fun x hx => by
      rw [Finset.mem_range] at hx; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hp3 : ∑ x ∈ Finset.range h, (min h (min (h + (L + 1 - 2 * h) + x)
      (L - (h + (L + 1 - 2 * h) + x))) + 1) = ∑ x ∈ Finset.range h, (h - x) :=
    Finset.sum_congr rfl fun x hx => by rw [Finset.mem_range] at hx; omega
  rw [hp1, hp2, hp3]
  have hsum1 : ∑ x ∈ Finset.range h, (x + 1) + ∑ x ∈ Finset.range h, (h - x) = h * (h + 1) := by
    rw [← Finset.sum_add_distrib]
    have hc : ∀ x ∈ Finset.range h, (x + 1) + (h - x) = h + 1 := fun x hx => by
      rw [Finset.mem_range] at hx; omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hrearr : (∑ x ∈ Finset.range h, (x + 1)) + (L + 1 - 2 * h) * (h + 1) +
      (∑ x ∈ Finset.range h, (h - x)) =
      ((∑ x ∈ Finset.range h, (x + 1)) + ∑ x ∈ Finset.range h, (h - x)) +
      (L + 1 - 2 * h) * (h + 1) := by ring
  rw [hrearr, hsum1]
  have hLsub : h + (L + 1 - 2 * h) = L - h + 1 := by omega
  calc h * (h + 1) + (L + 1 - 2 * h) * (h + 1)
      = (h + (L + 1 - 2 * h)) * (h + 1) := by ring
    _ = (L - h + 1) * (h + 1) := by rw [hLsub]
    _ = (h + 1) * (L - h + 1) := by ring

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ x ∈ Finset.range n, (x + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma sum_range_sub_succ (n : ℕ) :
    ∑ x ∈ Finset.range n, (n - x) = ∑ x ∈ Finset.range n, (x + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero]
    have hsh : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) :=
      Finset.sum_congr rfl fun x _ => by omega
    rw [hsh, ih, add_comm]

private lemma six_mul_sum_range_tri (n : ℕ) :
    6 * ∑ x ∈ Finset.range n, (n - x) * (x + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsh : ∑ x ∈ Finset.range k, (k + 1 - x) * (x + 1) =
        (∑ x ∈ Finset.range k, (k - x) * (x + 1)) + ∑ x ∈ Finset.range k, (x + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have : k + 1 - x = (k - x) + 1 := by omega
      rw [this]; ring
    rw [hsh]
    have hlast : (k + 1 - k) * (k + 1) = k + 1 := by simp
    rw [hlast]
    have hs := two_mul_sum_range_succ k
    linarith

/-- Exact closed form for `ldRankD1 m s` whenever `2 * s ≤ m` (division-free, zero `ℕ` underflow). -/
theorem ldRankD1_closed_form (m s : ℕ) (hm : 2 * s ≤ m) :
    6 * ldRankD1 m s + 3 * (s + 1) * m * s = (s + 1) * (3 * m ^ 2 + 3 * m + 2 * s ^ 2 + s) := by
  have hrow : ldRankD1 m s = ∑ i ∈ Finset.range m,
      (min (m - 1 - i) (min i s) + 1) * (i + s - min (m - 1 - i) (min i s) + 1) :=
    Finset.sum_congr rfl fun i hi => ldRankD1_row_eq m s i (Finset.mem_range.mp hi)
  have hsplit_eq : ldRankD1 m s =
      (∑ i ∈ Finset.range s, (i + 1) * (s + 1)) +
      (∑ x ∈ Finset.range (m - 2 * s), (s + 1) * (s + x + 1)) +
      (∑ x ∈ Finset.range s, (s - x) * (m - s + 2 * x + 2)) := by
    rw [hrow]
    have hsplit : m = s + (m - 2 * s) + s := by omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_add, Finset.sum_range_add]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have h1 : min (s + (m - 2 * s) + s - 1 - i) (min i s) = i := by omega
        rw [h1]; congr 1; omega
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mem_range] at hx
        have h1 : min (s + (m - 2 * s) + s - 1 - (s + x)) (min (s + x) s) = s := by omega
        rw [h1]; congr 1; omega
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have h1 : min (s + (m - 2 * s) + s - 1 - (s + (m - 2 * s) + x))
          (min (s + (m - 2 * s) + x) s) = s - 1 - x := by omega
      rw [h1]
      have h2 : s - 1 - x + 1 = s - x := by omega
      have h3 : s + (m - 2 * s) + x + s - (s - 1 - x) + 1 = m - s + 2 * x + 2 := by omega
      rw [h2, h3]
  set S1 := ∑ i ∈ Finset.range s, (i + 1) * (s + 1)
  set S2 := ∑ x ∈ Finset.range (m - 2 * s), (s + 1) * (s + x + 1)
  set S3 := ∑ x ∈ Finset.range s, (s - x) * (m - s + 2 * x + 2)
  have h1_val : 2 * S1 = s * (s + 1) * (s + 1) := by
    dsimp only [S1]; rw [← Finset.sum_mul, ← mul_assoc, two_mul_sum_range_succ s]
  have h2_val : 2 * S2 = (s + 1) * (m - 2 * s) * (m + 1) := by
    set T := ∑ x ∈ Finset.range (m - 2 * s), (x + 1)
    have hsplit2 : S2 = (s + 1) * ((m - 2 * s) * s + T) := by
      dsimp only [S2, T]; rw [← Finset.mul_sum]; congr 1
      have hre : ∀ x, s + x + 1 = s + (x + 1) := fun _ => by omega
      simp_rw [hre, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsplit2]
    have hs : 2 * T = (m - 2 * s) * (m - 2 * s + 1) := two_mul_sum_range_succ (m - 2 * s)
    zify [hm] at hs ⊢
    nlinarith
  have h3_val : 6 * S3 = 3 * s * (s + 1) * (m - s) + 2 * s * (s + 1) * (s + 2) := by
    have hre : ∀ x ∈ Finset.range s,
        (s - x) * (m - s + 2 * x + 2) = (s - x) * (m - s) + 2 * ((s - x) * (x + 1)) := fun _ _ => by ring
    have hS3 : S3 = (∑ x ∈ Finset.range s, (x + 1)) * (m - s) +
        2 * ∑ x ∈ Finset.range s, (s - x) * (x + 1) := by
      dsimp only [S3]
      rw [Finset.sum_congr rfl hre, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_range_sub_succ s]
    rw [hS3]
    have hs := two_mul_sum_range_succ s
    have ht := six_mul_sum_range_tri s
    nlinarith
  rw [hsplit_eq]
  zify [hm, show s ≤ m by omega] at h1_val h2_val h3_val ⊢
  linarith

/-- Monotonicity of first differences (convexity) of `ldRankD1 m s` in `m` for ALL `m, s : ℕ`. -/
theorem ldRankD1_step_mono (m s : ℕ) :
    ldRankD1 (m + 1) s - ldRankD1 m s ≤ ldRankD1 (m + 2) s - ldRankD1 (m + 1) s := by
  have hdiff : ∀ n : ℕ, ldRankD1 (n + 1) s - ldRankD1 n s =
      (n + s + 1) + ∑ u ∈ Finset.range n,
        (min (u + 1) (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) -
      ∑ u ∈ Finset.range n,
        (min u (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min u (min (n - 1 - u) s) + 1) := by
    intro n
    have hr : ∀ k : ℕ, ldRankD1 k s = ∑ i ∈ Finset.range k,
        (min (k - 1 - i) (min i s) + 1) * (i + s - min (k - 1 - i) (min i s) + 1) := fun k =>
      Finset.sum_congr rfl fun i hi => ldRankD1_row_eq k s i (Finset.mem_range.mp hi)
    rw [hr (n + 1), hr n, Finset.sum_range_succ]
    have hlast : (min (n + 1 - 1 - n) (min n s) + 1) *
        (n + s - min (n + 1 - 1 - n) (min n s) + 1) = n + s + 1 := by
      have h0 : min (n + 1 - 1 - n) (min n s) = 0 := by omega
      rw [h0]; simp
    rw [hlast]
    have hrev : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range n, f i = ∑ u ∈ Finset.range n, f (n - 1 - u) := by
      intro f
      refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro u hu; rw [Finset.mem_range] at hu; exact ⟨n - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 1; omega
    rw [hrev (fun i => (min (n + 1 - 1 - i) (min i s) + 1) * (i + s - min (n + 1 - 1 - i) (min i s) + 1)),
        hrev (fun i => (min (n - 1 - i) (min i s) + 1) * (i + s - min (n - 1 - i) (min i s) + 1))]
    have hs1 : ∑ u ∈ Finset.range n,
        (min (n + 1 - 1 - (n - 1 - u)) (min (n - 1 - u) s) + 1) *
          (n - 1 - u + s - min (n + 1 - 1 - (n - 1 - u)) (min (n - 1 - u) s) + 1) =
        ∑ u ∈ Finset.range n,
          (min (u + 1) (min (n - 1 - u) s) + 1) *
            (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) :=
      Finset.sum_congr rfl fun u hu => by
        rw [Finset.mem_range] at hu; rw [show n + 1 - 1 - (n - 1 - u) = u + 1 by omega]
    have hs2 : ∑ u ∈ Finset.range n,
        (min (n - 1 - (n - 1 - u)) (min (n - 1 - u) s) + 1) *
          (n - 1 - u + s - min (n - 1 - (n - 1 - u)) (min (n - 1 - u) s) + 1) =
        ∑ u ∈ Finset.range n,
          (min u (min (n - 1 - u) s) + 1) *
            (n - 1 - u + s - min u (min (n - 1 - u) s) + 1) :=
      Finset.sum_congr rfl fun u hu => by
        rw [Finset.mem_range] at hu; rw [show n - 1 - (n - 1 - u) = u by omega]
    rw [hs1, hs2]; omega
  have hquad_diff : ∀ u L : ℕ, 2 * u + 1 ≤ L →
      (u + 1 + 1) * (L - (u + 1) + 1) = (u + 1) * (L - u + 1) + (L - 2 * u - 1) := by
    intro u L hL
    set A := L - (u + 1) + 1
    have h1 : L - u + 1 = A + 1 := by omega
    have h2 : L - 2 * u - 1 = A - (u + 1) := by omega
    have h3 : u + 1 ≤ A := by omega
    rw [h1, h2]; zify [h3]; ring
  have hterm_mono : ∀ n u, u < n →
      (min u (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min u (min (n - 1 - u) s) + 1) ≤
      (min (u + 1) (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) := by
    intro n u hu
    by_cases h : u < min (n - 1 - u) s
    · rw [show min u (min (n - 1 - u) s) = u by omega,
          show min (u + 1) (min (n - 1 - u) s) = u + 1 by omega]
      rw [hquad_diff u (n - 1 - u + s) (by omega)]
      exact Nat.le_add_right _ _
    · rw [show min u (min (n - 1 - u) s) = min (n - 1 - u) s by omega,
          show min (u + 1) (min (n - 1 - u) s) = min (n - 1 - u) s by omega]
  have hstep_eq : ∀ n : ℕ, ldRankD1 (n + 1) s - ldRankD1 n s =
      (n + s + 1) + ∑ u ∈ Finset.range n,
        ((min (u + 1) (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) -
         (min u (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min u (min (n - 1 - u) s) + 1)) := by
    intro n; rw [hdiff n]
    have hsub_sum : ∑ u ∈ Finset.range n,
        ((min (u + 1) (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) -
         (min u (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min u (min (n - 1 - u) s) + 1)) +
        ∑ u ∈ Finset.range n,
        (min u (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min u (min (n - 1 - u) s) + 1) =
        ∑ u ∈ Finset.range n,
        (min (u + 1) (min (n - 1 - u) s) + 1) * (n - 1 - u + s - min (u + 1) (min (n - 1 - u) s) + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hterm_mono n u (Finset.mem_range.mp hu))
    omega
  rw [hstep_eq m, hstep_eq (m + 1), Finset.sum_range_succ]
  have hsum_le : ∑ u ∈ Finset.range m,
      ((min (u + 1) (min (m - 1 - u) s) + 1) * (m - 1 - u + s - min (u + 1) (min (m - 1 - u) s) + 1) -
       (min u (min (m - 1 - u) s) + 1) * (m - 1 - u + s - min u (min (m - 1 - u) s) + 1)) ≤
      ∑ u ∈ Finset.range m,
      ((min (u + 1) (min (m + 1 - 1 - u) s) + 1) * (m + 1 - 1 - u + s - min (u + 1) (min (m + 1 - 1 - u) s) + 1) -
       (min u (min (m + 1 - 1 - u) s) + 1) * (m + 1 - 1 - u + s - min u (min (m + 1 - 1 - u) s) + 1)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mem_range] at hu
    by_cases h1 : u < min (m - 1 - u) s
    · rw [show min u (min (m - 1 - u) s) = u by omega,
          show min (u + 1) (min (m - 1 - u) s) = u + 1 by omega,
          show min u (min (m + 1 - 1 - u) s) = u by omega,
          show min (u + 1) (min (m + 1 - 1 - u) s) = u + 1 by omega]
      rw [hquad_diff u (m - 1 - u + s) (by omega), hquad_diff u (m + 1 - 1 - u + s) (by omega)]
      simp only [Nat.add_sub_cancel_left]; omega
    · rw [show min u (min (m - 1 - u) s) = min (m - 1 - u) s by omega,
          show min (u + 1) (min (m - 1 - u) s) = min (m - 1 - u) s by omega,
          Nat.sub_self]
      exact Nat.zero_le _
  omega

/-- Exact linear upper bound on quotient-contact rank cost for EVERY `k ∈ ℕ` (including `k > m_q`). -/
theorem ldRankD1_sub_le_linear (m_q s_q k : ℕ) (hm : 1 ≤ m_q) (hs : 1 ≤ s_q) :
    ldRankD1 m_q s_q - ldRankD1 (m_q - k) (s_q - 1) ≤
    (ldRankD1 m_q s_q - ldRankD1 m_q (s_q - 1)) +
      k * (ldRankD1 m_q (s_q - 1) - ldRankD1 (m_q - 1) (s_q - 1)) := by
  have hmono_s : ldRankD1 m_q (s_q - 1) ≤ ldRankD1 m_q s_q := by
    unfold ldRankD1
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.sum_le_sum fun j _ => by omega).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have hmono_m : ∀ a b, a ≤ b → ldRankD1 a (s_q - 1) ≤ ldRankD1 b (s_q - 1) := by
    intro a b hab
    have hstep : ∀ n, ldRankD1 n (s_q - 1) ≤ ldRankD1 (n + 1) (s_q - 1) := fun n => by
      unfold ldRankD1
      rw [Finset.sum_range_succ]
      exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by omega).trans
        (Nat.le_add_right _ _)
    induction hab with
    | refl => exact le_refl _
    | step _ ih => exact ih.trans (hstep _)
  have hdiff_mono : ∀ a b, 1 ≤ a → a ≤ b →
      ldRankD1 a (s_q - 1) - ldRankD1 (a - 1) (s_q - 1) ≤
      ldRankD1 b (s_q - 1) - ldRankD1 (b - 1) (s_q - 1) := by
    intro a b ha hab
    induction hab with
    | refl => exact le_refl _
    | @step b' hle ih =>
      refine ih.trans ?_
      have hb'1 : 1 ≤ b' := le_trans ha hle
      have hstep := ldRankD1_step_mono (b' - 1) (s_q - 1)
      have e1 : b' - 1 + 1 = b' := by omega
      have e2 : b' - 1 + 2 = b' + 1 := by omega
      rw [e1, e2] at hstep
      simpa [show b' + 1 - 1 = b' by omega] using hstep
  have htele : ∀ t : ℕ, ldRankD1 m_q (s_q - 1) - ldRankD1 (m_q - t) (s_q - 1) ≤
      t * (ldRankD1 m_q (s_q - 1) - ldRankD1 (m_q - 1) (s_q - 1)) := by
    intro t
    induction t with
    | zero => simp
    | succ t' ih =>
      by_cases ht : t' < m_q
      · have hle1 := hmono_m (m_q - (t' + 1)) (m_q - t') (by omega)
        have hle2 := hmono_m (m_q - t') m_q (by omega)
        have hd := hdiff_mono (m_q - t') m_q (by omega) (by omega)
        rw [show m_q - t' - 1 = m_q - (t' + 1) by omega] at hd
        have hstep : ldRankD1 m_q (s_q - 1) - ldRankD1 (m_q - (t' + 1)) (s_q - 1) =
            (ldRankD1 m_q (s_q - 1) - ldRankD1 (m_q - t') (s_q - 1)) +
            (ldRankD1 (m_q - t') (s_q - 1) - ldRankD1 (m_q - (t' + 1)) (s_q - 1)) := by omega
        rw [hstep, Nat.succ_mul]; exact Nat.add_le_add ih hd
      · rw [show m_q - (t' + 1) = m_q - t' by omega, Nat.succ_mul]
        exact ih.trans (Nat.le_add_right _ _)
  have hle_mq := hmono_m (m_q - k) m_q (Nat.sub_le m_q k)
  have ht := htele k
  omega

/-! ### Part 3: Exact `dimD1` Quadratic Sandwich & `Final50Order` Weighted Cofactor Cutoffs -/

/-- Exact column dimension `∑_{b₀=0}^{⌊(M-1)/w⌋} (M - w * b₀)` for `M ≥ 1`. -/
def colDim (w M : ℕ) : ℕ :=
  if M = 0 then 0
  else
    let q := (M - 1) / w
    (q + 1) * M - w * q * (q + 1) / 2

/-- Counting function intended to equal the `d = 1` interpolation space dimension
`dim V_{D_cut}(s)` for weight `(1, w, w - 1)`. No vector space is constructed in this module. -/
def dimD1 (s w D_cut : ℕ) : ℕ :=
  ∑ b1 ∈ Finset.range (s + 1), colDim w (D_cut - (w - 1) * b1)

/-- Exact elementary quadratic sandwich: `M^2 + w * M ≤ 2 * w * colDim w M ≤ M^2 + w * M + w^2 / 4`. -/
theorem colDim_quad_sandwich (w M : ℕ) (hw : 1 ≤ w) (hM : 1 ≤ M) :
    ((M : ℚ) ^ 2 + (w : ℚ) * M) ≤ 2 * (w : ℚ) * (colDim w M : ℚ) ∧
    2 * (w : ℚ) * (colDim w M : ℚ) ≤ ((M : ℚ) ^ 2 + (w : ℚ) * M + (w : ℚ) ^ 2 / 4) := by
  have hMne : M ≠ 0 := by omega
  set q := (M - 1) / w
  set r := (M - 1) % w
  have hr : r < w := Nat.mod_lt _ (by omega)
  have hdiv : w * q + r = M - 1 := Nat.div_add_mod (M - 1) w
  have hwq_le : w * q ≤ M := by omega
  have heven : 2 ∣ w * q * (q + 1) := by
    have h2 : 2 ∣ q * (q + 1) := (Nat.even_mul_succ_self q).two_dvd
    rw [mul_assoc]; exact dvd_mul_of_dvd_right h2 w
  have hle : w * q * (q + 1) / 2 ≤ (q + 1) * M := by
    have h1 : w * q * (q + 1) ≤ 2 * ((q + 1) * M) := by nlinarith [hwq_le]
    omega
  have hcol_nat : 2 * colDim w M + w * q * (q + 1) = 2 * ((q + 1) * M) := by
    unfold colDim
    simp only [hMne, ↓reduceIte]
    have hd : 2 * (w * q * (q + 1) / 2) = w * q * (q + 1) := Nat.mul_div_cancel' heven
    change 2 * ((q + 1) * M - w * q * (q + 1) / 2) + w * q * (q + 1) = 2 * ((q + 1) * M)
    rw [Nat.mul_sub, hd, Nat.sub_add_cancel (by omega)]
  have hcol_q : 2 * (w : ℚ) * (colDim w M : ℚ) =
      ((w : ℚ) * q + w) * (2 * (M : ℚ) - (w : ℚ) * q) := by
    have hq := congrArg (Nat.cast (R := ℚ)) hcol_nat
    push_cast at hq
    linear_combination (w : ℚ) * hq
  have hdiv_q : (w : ℚ) * q = (M : ℚ) - 1 - (r : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) hdiv
    push_cast [hM] at h; linarith
  have hid : 2 * (w : ℚ) * (colDim w M : ℚ) =
      (M : ℚ) ^ 2 + (w : ℚ) * M + ((w : ℚ) - 1 - r) * (1 + r) := by
    rw [hcol_q, hdiv_q]; ring
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  have hrw : (r : ℚ) ≤ (w : ℚ) - 1 := by
    have h := (Nat.cast_le (α := ℚ)).mpr (show r + 1 ≤ w from hr)
    push_cast at h; linarith
  rw [hid]
  refine ⟨by nlinarith, ?_⟩
  have hsq : (w : ℚ) ^ 2 / 4 - ((w : ℚ) - 1 - r) * (1 + r) = ((w : ℚ) / 2 - 1 - r) ^ 2 := by ring
  linarith [sq_nonneg ((w : ℚ) / 2 - 1 - r)]

/-- Closed-form concave quadratic lower bound on `2 * w * (dimD1 s_q w D_q - dimD1 (s_q - 1) w (D_q - Wf))`. -/
def dimDiffQuadLB (s_q w D_q : ℕ) (Wf : ℚ) : ℚ :=
  (∑ b1 ∈ Finset.range (s_q + 1),
      (((D_q : ℚ) - ((w : ℚ) - 1) * b1) ^ 2 + (w : ℚ) * ((D_q : ℚ) - ((w : ℚ) - 1) * b1))) -
  (∑ b1 ∈ Finset.range s_q,
      (((D_q : ℚ) - Wf - ((w : ℚ) - 1) * b1) ^ 2 +
        (w : ℚ) * ((D_q : ℚ) - Wf - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4))

/-- **Exact Endpoint-to-Continuum Quotient-Contact Threshold Theorem (`dimD1_affine_lower_bound`).** -/
theorem dimD1_affine_lower_bound (n s_q w D_q R0 R1 Wf : ℕ) (V0 V1 omMax : ℚ)
    (hn : 1 ≤ n) (hs : 1 ≤ s_q) (hw : 1 ≤ w) (hR1 : 1 ≤ R1)
    (hom : (1 : ℚ) < omMax)
    (hWf_lo : w ≤ Wf + 1)
    (hWf_hi : ((Wf + 1 : ℕ) : ℚ) / (w : ℚ) ≤ omMax)
    (hDq_big : Wf + (w - 1) * s_q + 1 ≤ D_q)
    (hlo : V0 + V1 * 1 ≤ (dimDiffQuadLB s_q w D_q ((w : ℚ) - 1) / (2 * w) - (n : ℚ) * R0) / ((n : ℚ) * R1))
    (hhi : V0 + V1 * omMax ≤
      (dimDiffQuadLB s_q w D_q (omMax * (w : ℚ) - 1) / (2 * w) - (n : ℚ) * R0) / ((n : ℚ) * R1)) :
    V0 + V1 * (((Wf + 1 : ℕ) : ℚ) / (w : ℚ)) ≤
      (((dimD1 s_q w D_q : ℚ) - (dimD1 (s_q - 1) w (D_q - Wf) : ℚ) - (n : ℚ) * R0) /
        ((n : ℚ) * R1)) := by
  have hw_pos : (0 : ℚ) < (w : ℚ) := by positivity
  have hnR1_pos : (0 : ℚ) < (n : ℚ) * (R1 : ℚ) := by positivity
  have hsand : dimDiffQuadLB s_q w D_q (Wf : ℚ) ≤
      2 * (w : ℚ) * ((dimD1 s_q w D_q : ℚ) - (dimD1 (s_q - 1) w (D_q - Wf) : ℚ)) := by
    unfold dimDiffQuadLB dimD1
    rw [show s_q - 1 + 1 = s_q by omega, mul_sub]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sub_le_sub (Finset.sum_le_sum fun b1 hb1 => ?_) (Finset.sum_le_sum fun b1 hb1 => ?_)
    · rw [Finset.mem_range] at hb1
      have hmul : (w - 1) * b1 ≤ (w - 1) * s_q := Nat.mul_le_mul_left _ (by omega)
      have hM : 1 ≤ D_q - (w - 1) * b1 := by omega
      have hle : (w - 1) * b1 ≤ D_q := by omega
      have hc := (colDim_quad_sandwich w (D_q - (w - 1) * b1) hw hM).1
      push_cast [hle, hw] at hc; exact hc
    · rw [Finset.mem_range] at hb1
      have hmul : (w - 1) * b1 ≤ (w - 1) * s_q := Nat.mul_le_mul_left _ (by omega)
      have hM : 1 ≤ D_q - Wf - (w - 1) * b1 := by omega
      have hle1 : Wf ≤ D_q := by omega
      have hle2 : (w - 1) * b1 ≤ D_q - Wf := by omega
      have hc := (colDim_quad_sandwich w (D_q - Wf - (w - 1) * b1) hw hM).2
      push_cast [hle1, hle2, hw] at hc; exact hc
  set ω : ℚ := ((Wf + 1 : ℕ) : ℚ) / (w : ℚ)
  have hω_lo : (1 : ℚ) ≤ ω := by
    rw [le_div_iff₀ hw_pos, one_mul]; exact_mod_cast hWf_lo
  set t : ℚ := (ω - 1) / (omMax - 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hω_eq : ω = (1 - t) * 1 + t * omMax := by
    dsimp only [t]; field_simp [show omMax - 1 ≠ 0 by linarith]; ring
  set Wlo : ℚ := (w : ℚ) - 1
  set Whi : ℚ := omMax * (w : ℚ) - 1
  have hWf_eq : (Wf : ℚ) = (1 - t) * Wlo + t * Whi := by
    have hWf_ω : (Wf : ℚ) = ω * (w : ℚ) - 1 := by
      dsimp only [ω]; field_simp [ne_of_gt hw_pos]; push_cast; ring
    rw [hWf_ω, hω_eq]; dsimp only [Wlo, Whi]; ring
  have hconc : (1 - t) * dimDiffQuadLB s_q w D_q Wlo + t * dimDiffQuadLB s_q w D_q Whi ≤
      dimDiffQuadLB s_q w D_q (Wf : ℚ) := by
    unfold dimDiffQuadLB
    have hcomb : ∀ b1 : ℕ,
        (((D_q : ℚ) - (Wf : ℚ) - ((w : ℚ) - 1) * b1) ^ 2 +
          (w : ℚ) * ((D_q : ℚ) - (Wf : ℚ) - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4) ≤
        (1 - t) * (((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) ^ 2 +
          (w : ℚ) * ((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4) +
        t * (((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) ^ 2 +
          (w : ℚ) * ((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4) := by
      intro b1; rw [hWf_eq]
      have hdiff : ((1 - t) * (((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) ^ 2 +
            (w : ℚ) * ((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4) +
          t * (((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) ^ 2 +
            (w : ℚ) * ((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4)) -
          (((D_q : ℚ) - ((1 - t) * Wlo + t * Whi) - ((w : ℚ) - 1) * b1) ^ 2 +
            (w : ℚ) * ((D_q : ℚ) - ((1 - t) * Wlo + t * Whi) - ((w : ℚ) - 1) * b1) +
            (w : ℚ) ^ 2 / 4) = t * (1 - t) * (Whi - Wlo) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * (Whi - Wlo) ^ 2 :=
        mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
      linarith
    have hsum_le : ∑ b1 ∈ Finset.range s_q,
        (((D_q : ℚ) - (Wf : ℚ) - ((w : ℚ) - 1) * b1) ^ 2 +
          (w : ℚ) * ((D_q : ℚ) - (Wf : ℚ) - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4) ≤
        (1 - t) * (∑ b1 ∈ Finset.range s_q,
          (((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) ^ 2 +
            (w : ℚ) * ((D_q : ℚ) - Wlo - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4)) +
        t * (∑ b1 ∈ Finset.range s_q,
          (((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) ^ 2 +
            (w : ℚ) * ((D_q : ℚ) - Whi - ((w : ℚ) - 1) * b1) + (w : ℚ) ^ 2 / 4)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b1 _ => hcomb b1
    linarith
  have hcomb_ep : V0 + V1 * ω ≤
      (dimDiffQuadLB s_q w D_q (Wf : ℚ) / (2 * w) - (n : ℚ) * R0) / ((n : ℚ) * R1) := by
    have h1 := mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ 1 - t)
    have h2 := mul_le_mul_of_nonneg_left hhi ht0
    have hlhs : V0 + V1 * ω = (1 - t) * (V0 + V1 * 1) + t * (V0 + V1 * omMax) := by
      rw [hω_eq]; ring
    have hrhs : (1 - t) * ((dimDiffQuadLB s_q w D_q Wlo / (2 * w) - (n : ℚ) * R0) / ((n : ℚ) * R1)) +
        t * ((dimDiffQuadLB s_q w D_q Whi / (2 * w) - (n : ℚ) * R0) / ((n : ℚ) * R1)) =
        (((1 - t) * dimDiffQuadLB s_q w D_q Wlo + t * dimDiffQuadLB s_q w D_q Whi) / (2 * w) -
          (n : ℚ) * R0) / ((n : ℚ) * R1) := by
      field_simp [ne_of_gt hw_pos, ne_of_gt hnR1_pos]; ring
    rw [hlhs]
    refine (add_le_add h1 h2).trans ?_
    rw [hrhs]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (div_le_div_of_nonneg_right hconc (by positivity)) _) (le_of_lt hnR1_pos)
  refine hcomb_ep.trans ?_
  have hdiv2w : dimDiffQuadLB s_q w D_q (Wf : ℚ) / (2 * w) ≤
      (dimD1 s_q w D_q : ℚ) - (dimD1 (s_q - 1) w (D_q - Wf) : ℚ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact div_le_div_of_nonneg_right (sub_le_sub_right hdiv2w _) (le_of_lt hnR1_pos)

/-- Counting function intended to equal the `Final50Order` weighted cofactor RHS for an
irreducible factor of `Y₁`-degree `df` and `(1, w, w - 1)`-weighted degree `Wf`. The link to an
actual cofactor count is part of the written argument. -/
def final50LayerCnt (S w remW : ℕ) : ℕ :=
  match S with
  | 0 => remW / w + 1
  | s' + 1 =>
    let tail := final50LayerCnt s' w remW
    if (w - 1) * (s' + 1) ≤ remW then tail + ((remW - (w - 1) * (s' + 1)) / w + 1) else tail

def final50RhsLoop (remL m_pri s_pri w A df Wf : ℕ) : ℕ :=
  match remL with
  | 0 => 0
  | k + 1 =>
    let a := k + 1
    let lw := A - w + 1
    let D_pri := m_pri * A
    let rest := final50RhsLoop k m_pri s_pri w A df Wf
    if a * df ≤ s_pri ∧ k * lw + 1 ≤ D_pri ∧ a * Wf ≤ D_pri - 1 - k * lw then
      rest + lw * final50LayerCnt (s_pri - a * df) w (D_pri - 1 - k * lw - a * Wf)
    else rest

def final50Rhs (m_pri s_pri w A df Wf : ℕ) : ℕ :=
  final50RhsLoop s_pri m_pri s_pri w A df Wf

private lemma final50LayerCnt_mono_remW {S w r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    final50LayerCnt S w r₁ ≤ final50LayerCnt S w r₂ := by
  induction S with
  | zero => exact Nat.add_le_add_right (Nat.div_le_div_right hr) 1
  | succ s' ih =>
    simp only [final50LayerCnt]
    split_ifs with h1 h2 h2
    · exact Nat.add_le_add ih (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
    · omega
    · exact ih.trans (Nat.le_add_right _ _)
    · exact ih

private lemma final50LayerCnt_mono_S {S₁ S₂ w r : ℕ} (hS : S₁ ≤ S₂) :
    final50LayerCnt S₁ w r ≤ final50LayerCnt S₂ w r := by
  induction hS with
  | refl => exact le_refl _
  | @step k _ ih =>
    refine ih.trans ?_
    simp only [final50LayerCnt]
    split_ifs
    · exact Nat.le_add_right _ _
    · exact le_refl _

/-- Antitonicity of `final50Rhs` in `Wf`. -/
theorem final50Rhs_antitone_Wf (m_pri s_pri w A df : ℕ) {Wf₁ Wf₂ : ℕ} (h : Wf₁ ≤ Wf₂) :
    final50Rhs m_pri s_pri w A df Wf₂ ≤ final50Rhs m_pri s_pri w A df Wf₁ := by
  unfold final50Rhs
  suffices ∀ remL, final50RhsLoop remL m_pri s_pri w A df Wf₂ ≤
      final50RhsLoop remL m_pri s_pri w A df Wf₁ from this s_pri
  intro remL
  induction remL with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [final50RhsLoop]
    have hmul : (k + 1) * Wf₁ ≤ (k + 1) * Wf₂ := Nat.mul_le_mul_left _ h
    split_ifs with h2 h1 h1
    · exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (final50LayerCnt_mono_remW (by omega)))
    · exfalso; apply h1; exact ⟨h2.1, h2.2.1, le_trans hmul h2.2.2⟩
    · exact ih.trans (Nat.le_add_right _ _)
    · exact ih

/-- Antitonicity of `final50Rhs` in `(df, Wf)`. -/
theorem final50Rhs_antitone_df (m_pri s_pri w A : ℕ) {df₁ df₂ Wf₁ Wf₂ : ℕ}
    (hdf : df₁ ≤ df₂) (hWf : Wf₁ ≤ Wf₂) :
    final50Rhs m_pri s_pri w A df₂ Wf₂ ≤ final50Rhs m_pri s_pri w A df₁ Wf₁ := by
  unfold final50Rhs
  suffices ∀ remL, final50RhsLoop remL m_pri s_pri w A df₂ Wf₂ ≤
      final50RhsLoop remL m_pri s_pri w A df₁ Wf₁ from this s_pri
  intro remL
  induction remL with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [final50RhsLoop]
    have hmulD : (k + 1) * df₁ ≤ (k + 1) * df₂ := Nat.mul_le_mul_left _ hdf
    have hmulW : (k + 1) * Wf₁ ≤ (k + 1) * Wf₂ := Nat.mul_le_mul_left _ hWf
    split_ifs with h2 h1 h1
    · refine Nat.add_le_add ih (Nat.mul_le_mul_left _ ?_)
      exact (final50LayerCnt_mono_S (by omega)).trans (final50LayerCnt_mono_remW (by omega))
    · exfalso; apply h1; exact ⟨le_trans hmulD h2.1, h2.2.1, le_trans hmulW h2.2.2⟩
    · exact ih.trans (Nat.le_add_right _ _)
    · exact ih

/-- Fast pure-`Nat` version of `dimD1` for instant kernel verification (`decide`). -/
def dimD1Loop (rem s w D_cut : ℕ) : ℕ :=
  match rem with
  | 0 => 0
  | b1 + 1 => dimD1Loop b1 s w D_cut + colDim w (D_cut - (w - 1) * b1)

lemma dimD1_eq_loop (s w D_cut : ℕ) : dimD1 s w D_cut = dimD1Loop (s + 1) s w D_cut := by
  unfold dimD1
  suffices ∀ r, ∑ b1 ∈ Finset.range r, colDim w (D_cut - (w - 1) * b1) = dimD1Loop r s w D_cut from
    this (s + 1)
  intro r; induction r with
  | zero => simp [dimD1Loop]
  | succ k ih => rw [Finset.sum_range_succ, ih, dimD1Loop]

/-! ### Part 4: Kernel-Verified Production `Final50Order` Cutoffs & Quotient-Contact Thresholds -/

/-- Closed-form polynomial evaluation of `dimDiffQuadLB` (instant `norm_num` in `O(1)` time). -/
lemma dimDiffQuadLB_closed_form (s_q w D_q : ℕ) (Wf : ℚ) :
    let s : ℚ := (s_q : ℚ)
    let D : ℚ := (D_q : ℚ)
    let wq : ℚ := (w : ℚ)
    let sumQ : ℚ → ℕ → ℚ := fun A m =>
      let mq : ℚ := (m : ℚ)
      mq * (A ^ 2 + wq * A) - (2 * A + wq) * (wq - 1) * (mq * (mq - 1) / 2) +
      (wq - 1) ^ 2 * (mq * (mq - 1) * (2 * mq - 1) / 6)
    dimDiffQuadLB s_q w D_q Wf =
      sumQ D (s_q + 1) - (sumQ (D - Wf) s_q + s * (wq ^ 2 / 4)) := by
  have hsum_id : ∀ m : ℕ, (∑ b ∈ Finset.range m, (b : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_sq : ∀ m : ℕ, (∑ b ∈ Finset.range m, (b : ℚ) ^ 2) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hpart : ∀ (A : ℚ) (m : ℕ),
      (∑ b ∈ Finset.range m, ((A - ((w : ℚ) - 1) * b) ^ 2 + (w : ℚ) * (A - ((w : ℚ) - 1) * b))) =
      (m : ℚ) * (A ^ 2 + (w : ℚ) * A) - (2 * A + (w : ℚ)) * ((w : ℚ) - 1) * ((m : ℚ) * ((m : ℚ) - 1) / 2) +
      ((w : ℚ) - 1) ^ 2 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6) := by
    intro A m
    have hexp : ∀ b ∈ Finset.range m,
        (A - ((w : ℚ) - 1) * b) ^ 2 + (w : ℚ) * (A - ((w : ℚ) - 1) * b) =
        (A ^ 2 + (w : ℚ) * A) - (2 * A + (w : ℚ)) * ((w : ℚ) - 1) * b + ((w : ℚ) - 1) ^ 2 * (b : ℚ) ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_id m, hsum_sq m]
  unfold dimDiffQuadLB
  dsimp only
  rw [hpart (D_q : ℚ) (s_q + 1), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hpart ((D_q : ℚ) - Wf) s_q]

/-- Exact `ldRankD1` values for `m_pri = 400, s_pri = 140`, `m_q = 500, s_q = 32`, and
`m_q = 400, s_q = 28` derived directly from `ldRankD1_closed_form`. -/
theorem ldRankD1_production_values :
    ldRankD1 400 140 = 8284690 ∧
    ldRankD1 500 32 = 3880690 ∧
    ldRankD1 500 31 = 3770416 ∧
    ldRankD1 499 31 = 3754912 ∧
    ldRankD1 400 28 = 2171114 ∧
    ldRankD1 400 27 = 2101330 ∧
    ldRankD1 399 27 = 2090508 := by
  have h1 := ldRankD1_closed_form 400 140 (by decide)
  have h2 := ldRankD1_closed_form 500 32 (by decide)
  have h3 := ldRankD1_closed_form 500 31 (by decide)
  have h4 := ldRankD1_closed_form 499 31 (by decide)
  have h5 := ldRankD1_closed_form 400 28 (by decide)
  have h6 := ldRankD1_closed_form 400 27 (by decide)
  have h7 := ldRankD1_closed_form 399 27 (by decide)
  generalize ldRankD1 400 140 = x1 at h1 ⊢
  generalize ldRankD1 500 32 = x2 at h2 ⊢
  generalize ldRankD1 500 31 = x3 at h3 ⊢
  generalize ldRankD1 499 31 = x4 at h4 ⊢
  generalize ldRankD1 400 28 = x5 at h5 ⊢
  generalize ldRankD1 400 27 = x6 at h6 ⊢
  generalize ldRankD1 399 27 = x7 at h7 ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Rate `1/8` (`n = 2^30`, `e = 694,116,763`) Exact `Final50Order` Weighted Cofactor Cutoff:**
At `(m_pri = 400, s_pri = 140)`, `dim V_{D_pri}(140) - n * rank₁(400, 140)` strictly beats
`final50Rhs` for ALL `df ≥ 2` (`Wf ≥ 2 * (w - 1)`) AND for ALL `df = 1` with `Wf ≥ 751619271`
(zero-gap complement of `(Wf + 1)/w ≤ 28/5`)! -/
theorem rateEight_final50_cutoff :
    let n : ℕ := 2 ^ 30
    let w : ℕ := 2 ^ 27 - 1
    let A : ℕ := n - 694116763
    let src : ℕ := dimD1 140 w (400 * A) - n * ldRankD1 400 140
    (∀ df Wf, 2 ≤ df → 2 * (w - 1) ≤ Wf → final50Rhs 400 140 w A df Wf < src) ∧
    (∀ Wf, 751619271 ≤ Wf → final50Rhs 400 140 w A 1 Wf < src) := by
  dsimp only
  rw [dimD1_eq_loop, ldRankD1_production_values.1]
  have h_df2 : final50Rhs 400 140 (2 ^ 27 - 1) (2 ^ 30 - 694116763) 2 (2 * (2 ^ 27 - 1 - 1)) <
      dimD1Loop 141 140 (2 ^ 27 - 1) (400 * (2 ^ 30 - 694116763)) - 2 ^ 30 * 8284690 := by decide
  have h_df1 : final50Rhs 400 140 (2 ^ 27 - 1) (2 ^ 30 - 694116763) 1 751619271 <
      dimD1Loop 141 140 (2 ^ 27 - 1) (400 * (2 ^ 30 - 694116763)) - 2 ^ 30 * 8284690 := by decide
  exact ⟨fun df Wf hdf hWf => lt_of_le_of_lt (final50Rhs_antitone_df _ _ _ _ hdf hWf) h_df2,
         fun Wf hWf => lt_of_le_of_lt (final50Rhs_antitone_Wf _ _ _ _ _ hWf) h_df1⟩

/-- **Rate `1/16` (`n = 2^30`, `e = 805,306,371`) Exact `Final50Order` Weighted Cofactor Cutoff:**
At `(m_pri = 400, s_pri = 140)`, `src` strictly beats `final50Rhs` for ALL `df ≥ 2` (`Wf ≥ 2*(w-1)`)
AND for ALL `df = 1` with `Wf ≥ 442918495` (zero-gap complement of `(Wf + 1)/w ≤ 33/5`)! -/
theorem rateSixteen_final50_cutoff :
    let n : ℕ := 2 ^ 30
    let w : ℕ := 2 ^ 26 - 1
    let A : ℕ := n - 805306371
    let src : ℕ := dimD1 140 w (400 * A) - n * ldRankD1 400 140
    (∀ df Wf, 2 ≤ df → 2 * (w - 1) ≤ Wf → final50Rhs 400 140 w A df Wf < src) ∧
    (∀ Wf, 442918495 ≤ Wf → final50Rhs 400 140 w A 1 Wf < src) := by
  dsimp only
  rw [dimD1_eq_loop, ldRankD1_production_values.1]
  have h_df2 : final50Rhs 400 140 (2 ^ 26 - 1) (2 ^ 30 - 805306371) 2 (2 * (2 ^ 26 - 1 - 1)) <
      dimD1Loop 141 140 (2 ^ 26 - 1) (400 * (2 ^ 30 - 805306371)) - 2 ^ 30 * 8284690 := by decide
  have h_df1 : final50Rhs 400 140 (2 ^ 26 - 1) (2 ^ 30 - 805306371) 1 442918495 <
      dimD1Loop 141 140 (2 ^ 26 - 1) (400 * (2 ^ 30 - 805306371)) - 2 ^ 30 * 8284690 := by decide
  exact ⟨fun df Wf hdf hWf => lt_of_le_of_lt (final50Rhs_antitone_df _ _ _ _ hdf hWf) h_df2,
         fun Wf hWf => lt_of_le_of_lt (final50Rhs_antitone_Wf _ _ _ _ _ hWf) h_df1⟩

/-- **Rate `1/8` (`n = 2^30`, `e = 694,116,763`, `m_q = 500, s_q = 32`) Exact Continuum Quotient Threshold:** -/
theorem rateEight_quotient_threshold (Wf : ℕ)
    (hlo : 2 ^ 27 - 1 ≤ Wf + 1)
    (hhi : ((Wf + 1 : ℕ) : ℚ) / ((2 ^ 27 - 1 : ℕ) : ℚ) ≤ (28 : ℚ) / 5) :
    let n : ℕ := 2 ^ 30
    let w : ℕ := 2 ^ 27 - 1
    let A : ℕ := n - 694116763
    let D_q : ℕ := 500 * A
    let R0 : ℕ := ldRankD1 500 32 - ldRankD1 500 31
    let R1 : ℕ := ldRankD1 500 31 - ldRankD1 499 31
    (5953 : ℚ) / 10000 + ((3601 : ℚ) / 10000) * (((Wf + 1 : ℕ) : ℚ) / (w : ℚ)) ≤
      ((dimD1 32 w D_q : ℚ) - (dimD1 31 w (D_q - Wf) : ℚ) - (n : ℚ) * R0) / ((n : ℚ) * R1) := by
  dsimp only
  have hR := ldRankD1_production_values
  rw [hR.2.1, hR.2.2.1, hR.2.2.2.1]
  have hWf_ub : Wf ≤ 751619272 := by
    have hq : ((Wf + 1 : ℕ) : ℚ) ≤ (28 : ℚ) / 5 * ((2 ^ 27 - 1 : ℕ) : ℚ) :=
      (div_le_iff₀ (by norm_num)).mp hhi
    have h5 : (5 : ℚ) * ((Wf + 1 : ℕ) : ℚ) ≤ (28 : ℚ) * ((2 ^ 27 - 1 : ℕ) : ℚ) :=
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℚ) ≤ 5)).trans_eq (by ring)
    have hnat : 5 * (Wf + 1) ≤ 28 * (2 ^ 27 - 1) := by exact_mod_cast h5
    omega
  refine dimD1_affine_lower_bound (2 ^ 30) 32 (2 ^ 27 - 1) (500 * (2 ^ 30 - 694116763))
    (3880690 - 3770416) (3770416 - 3754912) Wf (5953 / 10000) (3601 / 10000) (28 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hlo hhi (by omega) ?_ ?_
  · rw [dimDiffQuadLB_closed_form]; norm_num
  · rw [dimDiffQuadLB_closed_form]; norm_num

/-- **Rate `1/16` (`n = 2^30`, `e = 805,306,371`, `m_q = 400, s_q = 28`) Exact Continuum Quotient Threshold:** -/
theorem rateSixteen_quotient_threshold (Wf : ℕ)
    (hlo : 2 ^ 26 - 1 ≤ Wf + 1)
    (hhi : ((Wf + 1 : ℕ) : ℚ) / ((2 ^ 26 - 1 : ℕ) : ℚ) ≤ (33 : ℚ) / 5) :
    let n : ℕ := 2 ^ 30
    let w : ℕ := 2 ^ 26 - 1
    let A : ℕ := n - 805306371
    let D_q : ℕ := 400 * A
    let R0 : ℕ := ldRankD1 400 28 - ldRankD1 400 27
    let R1 : ℕ := ldRankD1 400 27 - ldRankD1 399 27
    (6925 : ℚ) / 10000 + ((2560 : ℚ) / 10000) * (((Wf + 1 : ℕ) : ℚ) / (w : ℚ)) ≤
      ((dimD1 28 w D_q : ℚ) - (dimD1 27 w (D_q - Wf) : ℚ) - (n : ℚ) * R0) / ((n : ℚ) * R1) := by
  dsimp only
  have hR := ldRankD1_production_values
  rw [hR.2.2.2.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2]
  have hWf_ub : Wf ≤ 442918497 := by
    have hq : ((Wf + 1 : ℕ) : ℚ) ≤ (33 : ℚ) / 5 * ((2 ^ 26 - 1 : ℕ) : ℚ) :=
      (div_le_iff₀ (by norm_num)).mp hhi
    have h5 : (5 : ℚ) * ((Wf + 1 : ℕ) : ℚ) ≤ (33 : ℚ) * ((2 ^ 26 - 1 : ℕ) : ℚ) :=
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℚ) ≤ 5)).trans_eq (by ring)
    have hnat : 5 * (Wf + 1) ≤ 33 * (2 ^ 26 - 1) := by exact_mod_cast h5
    omega
  refine dimD1_affine_lower_bound (2 ^ 30) 28 (2 ^ 26 - 1) (400 * (2 ^ 30 - 805306371))
    (2171114 - 2101330) (2101330 - 2090508) Wf (6925 / 10000) (2560 / 10000) (33 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hlo hhi (by omega) ?_ ?_
  · rw [dimDiffQuadLB_closed_form]; norm_num
  · rw [dimDiffQuadLB_closed_form]; norm_num

#print axioms pow_dvd_resultant_resOrdExact
#print axioms pow_dvd_resultant_psiTrue
#print axioms pow_dvd_resultant_psiDiscABiMult
#print axioms pow_dvd_resultant_psiDiscA
#print axioms psiTrue_tail_eq
#print axioms ldRankD1_closed_form
#print axioms ldRankD1_step_mono
#print axioms ldRankD1_sub_le_linear
#print axioms dimD1_affine_lower_bound
#print axioms rateEight_final50_cutoff
#print axioms rateSixteen_final50_cutoff
#print axioms rateEight_quotient_threshold
#print axioms rateSixteen_quotient_threshold

end ArkLib.ProximityGap.Frontier.DrdosSylvesterRank
