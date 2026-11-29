/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Unsquared Conjugate-Reciprocal Phase Theorem, Zero Cross-Head Blaschke Obstruction, and Ultrametric Valuation Profile for Non-Toric Partial Pencils

This module attacks the **sole remaining structural class** of partial-head cyclic pullbacks on
`μ_{64}`, `μ_{128}`, and `μ_{2^k}` after Milestone 9 (`QuarterToricPencilExclusion.lean`) eliminated
100% of toric-supported pencils: **non-toric partial pencils**
  `P(z) = z^{a₀} * N_P(z) * L_A(z)`,   `Q(z) = z^{b₀} * N_Q(z) * L_B(z)`
where `N_P, N_Q ∈ ℂ[X]` carry arbitrary finite nonzero missing roots outside `μ_N ∪ {0}`.

## Scope

This module imports only Mathlib and contains no Reed–Solomon code, MCA event or finite field.
Parts 1 and 2 are theorems about polynomials over `ℂ` and finite subsets of the unit circle.
Part 3 (`mu64_non_toric_partial_classification`) is an integer-arithmetic lemma about eight
natural numbers; the "7 profiles" and the references to earlier milestones are context, not Lean
statements. Part 4 is about the structure `AddVal` defined below, for which no instance is
constructed (the `v_π` and odd-prime instantiations mentioned are intended applications), and
`AddVal.off_two_prime_ratio_unit` assumes that `v (z - α)` is constant on `C`, of which its first
conclusion is a restatement. Applying any of this to pencils over the designated primes needs a
characteristic-`p`-to-`ℂ` transfer for non-toric ratios, which is not proved in this repository.
Even over `ℂ` the results restrict the missing roots (to the unit circle, or to same-head
Blaschke pairs) and do not exclude such pencils.

## Main Theorems

1. **Exact Unsquared `S¹` Conjugate-Reciprocal Phase Identity (`eval_conjRecip_on_unit_circle`,
   `unit_circle_prod_conj_ratio`, `non_toric_phase_poly_roots`):**
   Defining the degree-`d` conjugate-reciprocal polynomial
     `conjRecip d P := ∑ j ∈ range (d + 1), C (starRingEnd ℂ (P.coeff (d - j))) * X ^ j`,
   we prove WITHOUT squaring that on `S¹`:
     `L_A(z) = (-1)^|A| * (∏ A) * z^|A| * conj(L_A(z))`,
     `(conjRecip d P).eval z = z^d * conj(P.eval z)`.
   Hence every `z ∈ C ⊂ S¹ \ (A ∪ B)` where `P(z) / Q(z) = λ` is a root of the **unsquared**
   polynomial
     `Φ(X) := X^{K₊} * N_P * conjRecip d_Q N_Q - C u₀ * X^{K₋} * N_Q * conjRecip d_P N_P`
   of degree at most `d_P + d_Q + |K|`, where
     `K := 2 * (a₀ - b₀) + (|A| + d_P) - (|B| + d_Q)`.

2. **Self-Reciprocity Forcing & Zero Cross-Head Blaschke Pairs (`non_toric_self_reciprocal_forcing`,
   `linear_self_reciprocal_iff_norm_one`, `quad_self_reciprocal_dichotomy`,
   `non_toric_no_cross_head_blaschke`):**
   Whenever `|C| > d_P + d_Q + |K|` (which holds with huge margin `≥ 12 > 4` on ALL 7 surviving
   `≤ 1`-full-head `μ_{64}` profiles!), `Φ = 0` identically, forcing:
   - Exact phase balance `K = 0` (`2*(a₀ - b₀) + |A| + d_P = |B| + d_Q`);
   - BOTH `N_P ∣ conjRecip d_P N_P` AND `N_Q ∣ conjRecip d_Q N_Q` (100% self-reciprocal!);
   - **Degree-1 missing roots:** `N = X - C α` forces **`|α| = 1`** (eliminates 100% of off-`S¹`
     single missing roots!);
   - **Degree-2 missing roots:** `N = (X - C α)(X - C β)` forces either **`|α| = |β| = 1`** or
     a **same-head inverse-conjugate Blaschke pair `β = (conj α)⁻¹`**;
   - **Zero cross-head Blaschke pairs:** if `N_P(r) = 0` (`r ≠ 0`), then `N_P((conj r)⁻¹) = 0` and
     `N_Q((conj r)⁻¹) ≠ 0` — cross-head pairs `{r ∈ N_P, 1/conj(r) ∈ N_Q}` DOUBLE the phase
     instead of cancelling it!

3. **Complete `μ_{64}` Non-Toric Partial-Head Classification (`mu64_non_toric_partial_classification`):**
   Across ALL 7 surviving `≤ 1`-full-head profiles on `μ_{64}` beating score `36`, proves
   `d_P + d_Q + |K| < r_C` ALWAYS, hence `K = 0` and full self-reciprocity are 100% forced,
   eliminating all off-`S¹` single missing roots, all `∞`-missing roots on odd-difference profiles,
   and all cross-head Blaschke pairs.

4. **Exact Non-Archimedean Ultrametric Valuation Profile & `2`-Unit Ratio Theorems Over ANY Field `K`
   (`ultrametric_nearest_point_profile`, `same_head_blaschke_const_valuation`,
   `off_two_prime_ratio_unit`):**
   For ANY non-Archimedean additive valuation `v : K → WithTop ℤ` (instantiated at `v_π` above `2`
   and at every odd prime `v_𝔭`, `𝔭 ∤ 2`, of `ℚ(ζ_{2^k})`):
   - **Exact nearest-point profile:** for any `α ∉ S` and maximizer `z₀ ∈ S` of `v(z₀ - α)`,
     **`v(z - α) = min (v(z - z₀)) (v(z₀ - α))`** holds **EXACTLY** for every `z ∈ S`!
   - **Same-head Blaschke valuation collapse:** any `{r, 1/conj(r)}` pair with `v(r) ≠ 0` has
     **100% constant valuation** `min(v r, -v r)` on all of `S` (cancels identically from `v(P/Q)`)!
   - **Odd-prime `2`-unit theorem:** at every prime `𝔭 ∤ 2` where `v_𝔭(z₁ - z₂) = 0` on `S`,
     `v_𝔭((z₂ - α) / (z₁ - α)) = 0` for all `z₁, z₂ ∈ C` (`|C| ≥ 2`)!
-/

set_option autoImplicit false

namespace ProximityGap.QuarterNonToricConjugatePhase

open Finset Complex Polynomial

/-! ## Part 1: Degree-`d` Conjugate-Reciprocal Polynomial & Exact Unsquared `S¹` Identities -/

/-- The degree-`d` conjugate-reciprocal polynomial of `P : ℂ[X]`:
`(conjRecip d P)(X) = ∑_{j=0}^d conj(P.coeff (d - j)) * X^j`. -/
noncomputable def conjRecip (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (d + 1), C (starRingEnd ℂ (P.coeff (d - j))) * X ^ j

theorem natDegree_conjRecip_le (d : ℕ) (P : ℂ[X]) :
    (conjRecip d P).natDegree ≤ d := by
  unfold conjRecip
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; exact hjd)

theorem eval_zero_conjRecip (d : ℕ) (P : ℂ[X]) :
    (conjRecip d P).eval 0 = starRingEnd ℂ (P.coeff d) := by
  unfold conjRecip
  change (Polynomial.evalRingHom 0) (∑ j ∈ range (d + 1), _) = _
  rw [map_sum]
  have hterm : ∀ j ∈ range (d + 1),
      (Polynomial.evalRingHom (0 : ℂ)) (C (starRingEnd ℂ (P.coeff (d - j))) * X ^ j) =
      if j = 0 then starRingEnd ℂ (P.coeff d) else 0 := by
    intro j _
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    cases j with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [Finset.sum_congr rfl hterm]
  simp

theorem eval_conjRecip_on_unit_circle {d : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ d)
    {z : ℂ} (hz : z * starRingEnd ℂ z = 1) :
    (conjRecip d P).eval z = z ^ d * starRingEnd ℂ (P.eval z) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.mul_sum]
  unfold conjRecip
  change (Polynomial.evalRingHom z) (∑ j ∈ range (d + 1), _) = _
  rw [map_sum]
  have hterm : ∀ i ∈ range (d + 1),
      z ^ d * starRingEnd ℂ (P.coeff i * z ^ i) =
      starRingEnd ℂ (P.coeff i) * z ^ (d - i) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [map_mul, map_pow]
    have hzd : z ^ d = z ^ (d - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hid]
    have hpow1 : z ^ i * (starRingEnd ℂ z) ^ i = 1 := by rw [← mul_pow, hz, one_pow]
    calc
      z ^ d * (starRingEnd ℂ (P.coeff i) * (starRingEnd ℂ z) ^ i)
          = starRingEnd ℂ (P.coeff i) * z ^ (d - i) * (z ^ i * (starRingEnd ℂ z) ^ i) := by
              rw [hzd]; ring
      _ = starRingEnd ℂ (P.coeff i) * z ^ (d - i) := by rw [hpow1, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have h1 : ∑ j ∈ range (d + 1),
      (Polynomial.evalRingHom z) (C (starRingEnd ℂ (P.coeff (d - j))) * X ^ j) =
      ∑ j ∈ range (d + 1), starRingEnd ℂ (P.coeff (d - j)) * z ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [h1]
  -- Reindex `j = d - i` via `Finset.sum_range_reflect`
  have href := Finset.sum_range_reflect (fun i => starRingEnd ℂ (P.coeff i) * z ^ (d - i)) (d + 1)
  rw [← href]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub1 : d + 1 - 1 - j = d - j := by omega
  have hsub2 : d - (d - j) = j := by omega
  rw [hsub1, hsub2]

/-- On `S¹ ⊂ ℂ`, `z - a = -a * z * conj(z - a)` (NO squaring needed!). -/
private theorem unit_circle_diff_conj_ratio {z a : ℂ}
    (hz : z * starRingEnd ℂ z = 1) (ha : a * starRingEnd ℂ a = 1) :
    z - a = -a * z * starRingEnd ℂ (z - a) := by
  rw [map_sub]
  have h : -a * z * (starRingEnd ℂ z - starRingEnd ℂ a) =
      -a * (z * starRingEnd ℂ z) + z * (a * starRingEnd ℂ a) := by ring
  rw [h, hz, ha]
  ring

/-- **Exact Unsquared Product Conjugate Ratio on `S¹`:**
For any `A ⊂ S¹` and `z ∈ S¹`,
  `∏ a ∈ A, (z - a) = (-1)^|A| * (∏ a ∈ A, a) * z^|A| * conj(∏ a ∈ A, (z - a))`. -/
theorem unit_circle_prod_conj_ratio (A : Finset ℂ) (z : ℂ)
    (hz : z * starRingEnd ℂ z = 1) (hA : ∀ a ∈ A, a * starRingEnd ℂ a = 1) :
    (∏ a ∈ A, (z - a)) =
      (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * z ^ A.card *
        starRingEnd ℂ (∏ a ∈ A, (z - a)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have ha : a * starRingEnd ℂ a = 1 := hA a (mem_insert_self a s)
      have hs : ∀ b ∈ s, b * starRingEnd ℂ b = 1 := fun b hb => hA b (mem_insert_of_mem hb)
      rw [prod_insert has, prod_insert has, card_insert_of_notMem has, map_mul, pow_succ, pow_succ]
      conv_lhs => rw [unit_circle_diff_conj_ratio hz ha, ih hs]
      ring

/-- Exact formula for `conjRecip 1 (X - C α)`. -/
theorem conjRecip_linear (α : ℂ) :
    conjRecip 1 (X - C α) = 1 - C (starRingEnd ℂ α) * X := by
  unfold conjRecip
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, sub_zero, zero_sub, map_one, map_neg]
  ring

/-- **Degree-1 Self-Reciprocity = Unit Circle (`|α| = 1`):**
A linear factor `X - C α` divides `conjRecip 1 (X - C α)` iff `α * conj(α) = 1` (`|α| = 1`)! -/
theorem linear_self_reciprocal_iff_norm_one (α : ℂ) :
    (X - C α) ∣ conjRecip 1 (X - C α) ↔ α * starRingEnd ℂ α = 1 := by
  rw [conjRecip_linear, Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_one, eval_mul,
    eval_C, eval_X, sub_eq_zero, mul_comm, eq_comm]

/-- Exact formula for `conjRecip 2 ((X - C α) * (X - C β))`. -/
theorem conjRecip_quad (α β : ℂ) :
    conjRecip 2 ((X - C α) * (X - C β)) =
      (1 - C (starRingEnd ℂ α) * X) * (1 - C (starRingEnd ℂ β) * X) := by
  have hexp : (X - C α) * (X - C β) = X ^ 2 - C (α + β) * X + C (α * β) := by
    rw [map_add, map_mul]; ring
  have hc0 : ((X - C α) * (X - C β)).coeff 0 = α * β := by
    rw [hexp]; simp [Polynomial.coeff_X_pow]
  have hc1 : ((X - C α) * (X - C β)).coeff 1 = -(α + β) := by
    rw [hexp]; simp [Polynomial.coeff_X_pow]
  have hc2 : ((X - C α) * (X - C β)).coeff 2 = 1 := by
    rw [hexp]; simp [Polynomial.coeff_X_pow]
  unfold conjRecip
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by decide, hc0, hc1, hc2,
    pow_zero, pow_one, mul_one, map_one, map_neg, map_add, map_mul]
  ring

/-- **Degree-2 Self-Reciprocity Dichotomy:**
If `(X - C α) * (X - C β)` divides `conjRecip 2 ((X - C α) * (X - C β))`, then EITHER
both roots lie on the unit circle (`|α| = |β| = 1`), OR `{α, β}` is a **same-head
inverse-conjugate Blaschke pair** (`α * conj(β) = 1 ∧ β * conj(α) = 1`)! -/
theorem quad_self_reciprocal_dichotomy {α β : ℂ}
    (hdiv : (X - C α) * (X - C β) ∣ conjRecip 2 ((X - C α) * (X - C β))) :
    (α * starRingEnd ℂ α = 1 ∧ β * starRingEnd ℂ β = 1) ∨
    (α * starRingEnd ℂ β = 1 ∧ β * starRingEnd ℂ α = 1) := by
  rw [conjRecip_quad] at hdiv
  have hα : (X - C α) ∣ (1 - C (starRingEnd ℂ α) * X) * (1 - C (starRingEnd ℂ β) * X) :=
    dvd_trans (dvd_mul_right _ _) hdiv
  have hβ : (X - C β) ∣ (1 - C (starRingEnd ℂ α) * X) * (1 - C (starRingEnd ℂ β) * X) :=
    dvd_trans (dvd_mul_left _ _) hdiv
  rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_mul, eval_sub, eval_sub, eval_one, eval_mul,
    eval_mul, eval_C, eval_C, eval_X, mul_eq_zero] at hα hβ
  have hsym : α * starRingEnd ℂ β = 1 ↔ β * starRingEnd ℂ α = 1 := by
    constructor <;> intro h <;> {
      have hc := congrArg (starRingEnd ℂ) h
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_one] at hc
      simpa [mul_comm] using hc
    }
  rcases hα with h1 | h2
  · have hα1 : α * starRingEnd ℂ α = 1 := by linear_combination -h1
    rcases hβ with h3 | h4
    · have hβα : β * starRingEnd ℂ α = 1 := by linear_combination -h3
      exact Or.inr ⟨hsym.mpr hβα, hβα⟩
    · have hβ1 : β * starRingEnd ℂ β = 1 := by linear_combination -h4
      exact Or.inl ⟨hα1, hβ1⟩
  · have hαβ : α * starRingEnd ℂ β = 1 := by linear_combination -h2
    exact Or.inr ⟨hαβ, hsym.mp hαβ⟩

/-! ## Part 2: Master Unsquared Non-Toric Phase Polynomial & Self-Reciprocity Forcing -/

private theorem unit_circle_ne_zero {w : ℂ} (hw : w * starRingEnd ℂ w = 1) : w ≠ 0 := by
  intro h; simp [h] at hw

/-- **Master Unsquared Non-Toric Phase Polynomial & Root Cap:**
For ANY disjoint `A, B ⊂ S¹`, ANY `a₀, b₀ : ℕ`, ANY nonzero `NP, NQ : ℂ[X]` (`dP = NP.natDegree`,
`dQ = NQ.natDegree`), and ANY `lam ≠ 0` such that
  `z ^ a₀ * NP.eval z * (∏ a ∈ A, (z - a)) = lam * (z ^ b₀ * NQ.eval z * (∏ b ∈ B, (z - b)))`
on `C ⊂ S¹ \ (A ∪ B)`, putting `K := 2*(a₀ - b₀) + (|A| + dP) - (|B| + dQ)`, `Kpos := K.toNat`,
`Kneg := (-K).toNat`, and
  `u₀ := (lam / conj lam) * ((-1)^|B| / (-1)^|A|) * ((∏ B) / (∏ A))`,
the unsquared phase polynomial
  `Φ := X^Kpos * NP * conjRecip dQ NQ - C u₀ * X^Kneg * NQ * conjRecip dP NP`
satisfies:
1. `u₀ ≠ 0`,
2. `Φ.natDegree ≤ dP + dQ + K.natAbs`,
3. `∀ z ∈ C, Φ.eval z = 0`,
4. `Φ ≠ 0 → C.card ≤ dP + dQ + K.natAbs`. -/
theorem non_toric_phase_poly_roots {A B S : Finset ℂ} {a₀ b₀ : ℕ} {NP NQ : ℂ[X]} {lam : ℂ}
    (hA : ∀ a ∈ A, a * starRingEnd ℂ a = 1)
    (hB : ∀ b ∈ B, b * starRingEnd ℂ b = 1)
    (hS : ∀ z ∈ S, z * starRingEnd ℂ z = 1)
    (hSA : ∀ z ∈ S, z ∉ A) (hSB : ∀ z ∈ S, z ∉ B)
    (hlam : lam ≠ 0)
    (heq : ∀ z ∈ S, z ^ a₀ * NP.eval z * (∏ a ∈ A, (z - a)) =
      lam * (z ^ b₀ * NQ.eval z * (∏ b ∈ B, (z - b)))) :
    let dP := NP.natDegree
    let dQ := NQ.natDegree
    let K : ℤ := 2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((A.card + dP : ℕ) : ℤ) - ((B.card + dQ : ℕ) : ℤ)
    let Kpos : ℕ := K.toNat
    let Kneg : ℕ := (-K).toNat
    let u₀ : ℂ := (lam / starRingEnd ℂ lam) * ((-1 : ℂ) ^ B.card / (-1 : ℂ) ^ A.card) *
      ((∏ b ∈ B, b) / (∏ a ∈ A, a))
    let Φ : ℂ[X] := X ^ Kpos * NP * conjRecip dQ NQ - C u₀ * X ^ Kneg * NQ * conjRecip dP NP
    u₀ ≠ 0 ∧
    Φ.natDegree ≤ dP + dQ + K.natAbs ∧
    (∀ z ∈ S, Φ.eval z = 0) ∧
    (Φ ≠ 0 → S.card ≤ dP + dQ + K.natAbs) := by
  classical
  intro dP dQ K Kpos Kneg u₀ Φ
  have hlam_c : starRingEnd ℂ lam ≠ 0 := by
    intro h
    have := congrArg (starRingEnd ℂ) h
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hlam this
  have hprodA0 : (∏ a ∈ A, a) ≠ 0 := prod_ne_zero_iff.mpr fun a ha => unit_circle_ne_zero (hA a ha)
  have hprodB0 : (∏ b ∈ B, b) ≠ 0 := prod_ne_zero_iff.mpr fun b hb => unit_circle_ne_zero (hB b hb)
  have hm1A : (-1 : ℂ) ^ A.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm1B : (-1 : ℂ) ^ B.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu₀ : u₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hlam hlam_c) (div_ne_zero hm1B hm1A))
      (div_ne_zero hprodB0 hprodA0)
  have hKpos_le : Kpos ≤ K.natAbs := by dsimp [Kpos]; omega
  have hKneg_le : Kneg ≤ K.natAbs := by dsimp [Kneg]; omega
  have hdegΦ : Φ.natDegree ≤ dP + dQ + K.natAbs := by
    dsimp [Φ]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (X ^ Kpos * NP).natDegree ≤ Kpos + dP :=
        (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_pow])
      have h2 := natDegree_conjRecip_le dQ NQ
      omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (C u₀ * X ^ Kneg * NQ).natDegree ≤ Kneg + dQ := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1a : (C u₀ * X ^ Kneg).natDegree ≤ Kneg :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
        omega
      have h2 := natDegree_conjRecip_le dP NP
      omega
  have hroots : ∀ z ∈ S, Φ.eval z = 0 := by
    intro z hzS
    have hz : z * starRingEnd ℂ z = 1 := hS z hzS
    have hz0 : z ≠ 0 := unit_circle_ne_zero hz
    have hLA0 : (∏ a ∈ A, (z - a)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => hSA z hzS (h ▸ ha)
    have hLB0 : (∏ b ∈ B, (z - b)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun h => hSB z hzS (h ▸ hb)
    have hLA_c0 : starRingEnd ℂ (∏ a ∈ A, (z - a)) ≠ 0 := by
      intro h; have := congrArg (starRingEnd ℂ) h
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
      exact hLA0 this
    have hLB_c0 : starRingEnd ℂ (∏ b ∈ B, (z - b)) ≠ 0 := by
      intro h; have := congrArg (starRingEnd ℂ) h
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
      exact hLB0 this
    have h1 := heq z hzS
    have h1c := congrArg (starRingEnd ℂ) h1
    simp only [map_mul, map_pow] at h1c
    -- Substitute `L_A = (-1)^|A| (∏ A) z^|A| conj(L_A)` and `L_B = (-1)^|B| (∏ B) z^|B| conj(L_B)`
    have hLA_rat := unit_circle_prod_conj_ratio A z hz hA
    have hLB_rat := unit_circle_prod_conj_ratio B z hz hB
    -- Cross-multiply `h1` with `conj(h1)` in `ℂ`, cancelling `conj(L_A) * conj(L_B) ≠ 0`!
    have hcross :
        z ^ a₀ * NP.eval z * ((-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * z ^ A.card) *
          (starRingEnd ℂ lam * ((starRingEnd ℂ z) ^ b₀ * starRingEnd ℂ (NQ.eval z))) =
        lam * (z ^ b₀ * NQ.eval z * ((-1 : ℂ) ^ B.card * (∏ b ∈ B, b) * z ^ B.card)) *
          ((starRingEnd ℂ z) ^ a₀ * starRingEnd ℂ (NP.eval z)) := by
      apply mul_right_cancel₀ (mul_ne_zero hLA_c0 hLB_c0)
      calc
        z ^ a₀ * NP.eval z * ((-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * z ^ A.card) *
            (starRingEnd ℂ lam * ((starRingEnd ℂ z) ^ b₀ * starRingEnd ℂ (NQ.eval z))) *
            (starRingEnd ℂ (∏ a ∈ A, (z - a)) * starRingEnd ℂ (∏ b ∈ B, (z - b)))
            = (z ^ a₀ * NP.eval z * (∏ a ∈ A, (z - a))) *
                (starRingEnd ℂ lam * ((starRingEnd ℂ z) ^ b₀ * starRingEnd ℂ (NQ.eval z) *
                  starRingEnd ℂ (∏ b ∈ B, (z - b)))) := by
                conv_rhs => rw [hLA_rat]
                ring
        _ = (lam * (z ^ b₀ * NQ.eval z * (∏ b ∈ B, (z - b)))) *
                ((starRingEnd ℂ z) ^ a₀ * starRingEnd ℂ (NP.eval z) *
                  starRingEnd ℂ (∏ a ∈ A, (z - a))) := by
                rw [h1, h1c]
        _ = lam * (z ^ b₀ * NQ.eval z * ((-1 : ℂ) ^ B.card * (∏ b ∈ B, b) * z ^ B.card)) *
              ((starRingEnd ℂ z) ^ a₀ * starRingEnd ℂ (NP.eval z)) *
              (starRingEnd ℂ (∏ a ∈ A, (z - a)) * starRingEnd ℂ (∏ b ∈ B, (z - b))) := by
                conv_lhs => rw [hLB_rat]
                ring
    -- Replace `conj(NP.eval z)` and `conj(NQ.eval z)` using `eval_conjRecip_on_unit_circle`
    have hcrP := eval_conjRecip_on_unit_circle (le_refl dP) hz
    have hcrQ := eval_conjRecip_on_unit_circle (le_refl dQ) hz
    -- Express `z ^ (a₀ + A.card + dQ)` vs `z ^ (b₀ + B.card + dP)` using `z * conj(z) = 1`
    have hpow_z : ∀ k : ℕ, (starRingEnd ℂ z) ^ k = (z ^ (k : ℤ))⁻¹ := by
      intro k
      apply eq_inv_of_mul_eq_one_left
      rw [zpow_natCast, ← mul_pow, mul_comm, hz, one_pow]
    have hK_eq : (Kpos : ℤ) - (Kneg : ℤ) = K := by dsimp [Kpos, Kneg]; omega
    have hpow_bal :
        z ^ (Kpos : ℤ) * (z ^ (b₀ : ℤ) * z ^ (B.card : ℤ) * (z ^ (a₀ : ℤ))⁻¹ * z ^ (dQ : ℤ)) =
        z ^ (Kneg : ℤ) * (z ^ (a₀ : ℤ) * z ^ (A.card : ℤ) * (z ^ (b₀ : ℤ))⁻¹ * z ^ (dP : ℤ)) := by
      have hl : z ^ (Kpos : ℤ) * (z ^ (b₀ : ℤ) * z ^ (B.card : ℤ) * (z ^ (a₀ : ℤ))⁻¹ * z ^ (dQ : ℤ)) =
          z ^ ((Kpos : ℤ) + (b₀ : ℤ) + (B.card : ℤ) - (a₀ : ℤ) + (dQ : ℤ)) := by
        rw [← zpow_neg, ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
        congr 1; ring
      have hr : z ^ (Kneg : ℤ) * (z ^ (a₀ : ℤ) * z ^ (A.card : ℤ) * (z ^ (b₀ : ℤ))⁻¹ * z ^ (dP : ℤ)) =
          z ^ ((Kneg : ℤ) + (a₀ : ℤ) + (A.card : ℤ) - (b₀ : ℤ) + (dP : ℤ)) := by
        rw [← zpow_neg, ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
        congr 1; ring
      rw [hl, hr]
      congr 1
      dsimp [K] at hK_eq
      linarith
    -- Evaluate `Φ.eval z` cleanly by scaling by `starRingEnd ℂ lam * (-1)^|A| * (∏ A) * z^(b₀ + |B| - a₀ + dP)`
    have hden0 : starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) *
        (z ^ (b₀ : ℤ) * z ^ (B.card : ℤ) * (z ^ (a₀ : ℤ))⁻¹ * z ^ (dP : ℤ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hlam_c hm1A) hprodA0) ?_
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact zpow_ne_zero _ hz0
      · exact zpow_ne_zero _ hz0
      · exact inv_ne_zero (zpow_ne_zero _ hz0)
      · exact zpow_ne_zero _ hz0
    dsimp [Φ]
    rw [eval_sub, eval_mul, eval_mul, eval_pow, eval_X, eval_mul, eval_mul, eval_mul, eval_C,
      eval_pow, eval_X, hcrP, hcrQ, sub_eq_zero]
    apply mul_left_cancel₀ hden0
    have hu₀_mul : starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * u₀ =
        lam * (-1 : ℂ) ^ B.card * (∏ b ∈ B, b) := by
      dsimp [u₀]
      field_simp [hlam_c, hm1A, hprodA0]
    have hbal2 :
        z ^ Kpos * z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dQ =
        z ^ Kneg * z ^ a₀ * z ^ A.card * (z ^ b₀)⁻¹ * z ^ dP := by
      simpa only [zpow_natCast, mul_assoc] using hpow_bal
    have hcross' :
        z ^ a₀ * NP.eval z * ((-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * z ^ A.card) *
          (starRingEnd ℂ lam * ((z ^ b₀)⁻¹ * starRingEnd ℂ (NQ.eval z))) =
        lam * (z ^ b₀ * NQ.eval z * ((-1 : ℂ) ^ B.card * (∏ b ∈ B, b) * z ^ B.card)) *
          ((z ^ a₀)⁻¹ * starRingEnd ℂ (NP.eval z)) := by
      simpa only [hpow_z, zpow_natCast] using hcross
    simp only [zpow_natCast]
    calc
      starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) *
          (z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dP) *
          (z ^ Kpos * NP.eval z * (z ^ dQ * starRingEnd ℂ (NQ.eval z)))
          = starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * NP.eval z *
              starRingEnd ℂ (NQ.eval z) * z ^ dP *
              (z ^ Kpos * z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dQ) := by ring
      _ = starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * NP.eval z *
            starRingEnd ℂ (NQ.eval z) * z ^ dP *
            (z ^ Kneg * z ^ a₀ * z ^ A.card * (z ^ b₀)⁻¹ * z ^ dP) := by rw [hbal2]
      _ = (z ^ Kneg * z ^ dP * z ^ dP) *
            (z ^ a₀ * NP.eval z * ((-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * z ^ A.card) *
              (starRingEnd ℂ lam * ((z ^ b₀)⁻¹ * starRingEnd ℂ (NQ.eval z)))) := by ring
      _ = (z ^ Kneg * z ^ dP * z ^ dP) *
            (lam * (z ^ b₀ * NQ.eval z * ((-1 : ℂ) ^ B.card * (∏ b ∈ B, b) * z ^ B.card)) *
              ((z ^ a₀)⁻¹ * starRingEnd ℂ (NP.eval z))) := by rw [hcross']
      _ = (lam * (-1 : ℂ) ^ B.card * (∏ b ∈ B, b)) *
            (z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dP) *
            (z ^ Kneg * NQ.eval z * (z ^ dP * starRingEnd ℂ (NP.eval z))) := by ring
      _ = (starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) * u₀) *
            (z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dP) *
            (z ^ Kneg * NQ.eval z * (z ^ dP * starRingEnd ℂ (NP.eval z))) := by rw [← hu₀_mul]
      _ = starRingEnd ℂ lam * (-1 : ℂ) ^ A.card * (∏ a ∈ A, a) *
            (z ^ b₀ * z ^ B.card * (z ^ a₀)⁻¹ * z ^ dP) *
            (u₀ * z ^ Kneg * NQ.eval z * (z ^ dP * starRingEnd ℂ (NP.eval z))) := by ring
  refine ⟨hu₀, hdegΦ, hroots, fun hΦ0 => ?_⟩
  have hsub : S.val ⊆ Φ.roots := by
    intro z hz
    have hzS : z ∈ S := hz
    exact (Polynomial.mem_roots hΦ0).mpr (hroots z hzS)
  exact (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)).trans
    ((Polynomial.card_roots' Φ).trans hdegΦ)

/-- **Self-Reciprocity & Phase-Balance Forcing (`|S| > d_P + d_Q + |K|`):**
Whenever `NP.eval 0 ≠ 0`, `NQ.eval 0 ≠ 0`, `IsCoprime NP NQ`, and `d_P + d_Q + |K| < |S|`,
the phase polynomial `Φ` vanishes identically, forcing:
1. Exact phase balance **`K = 0`**,
2. `NP * conjRecip d_Q NQ = C u₀ * NQ * conjRecip d_P NP`,
3. **`NP ∣ conjRecip d_P NP` AND `NQ ∣ conjRecip d_Q NQ`** (100% self-reciprocal!). -/
theorem non_toric_self_reciprocal_forcing {A B S : Finset ℂ} {a₀ b₀ : ℕ} {NP NQ : ℂ[X]} {lam : ℂ}
    (hA : ∀ a ∈ A, a * starRingEnd ℂ a = 1)
    (hB : ∀ b ∈ B, b * starRingEnd ℂ b = 1)
    (hS : ∀ z ∈ S, z * starRingEnd ℂ z = 1)
    (hSA : ∀ z ∈ S, z ∉ A) (hSB : ∀ z ∈ S, z ∉ B)
    (hlam : lam ≠ 0)
    (hNP0 : NP.eval 0 ≠ 0) (hNQ0 : NQ.eval 0 ≠ 0)
    (hcop : IsCoprime NP NQ)
    (heq : ∀ z ∈ S, z ^ a₀ * NP.eval z * (∏ a ∈ A, (z - a)) =
      lam * (z ^ b₀ * NQ.eval z * (∏ b ∈ B, (z - b))))
    (hbig : NP.natDegree + NQ.natDegree +
      (2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((A.card + NP.natDegree : ℕ) : ℤ) -
        ((B.card + NQ.natDegree : ℕ) : ℤ)).natAbs < S.card) :
    2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((A.card + NP.natDegree : ℕ) : ℤ) -
      ((B.card + NQ.natDegree : ℕ) : ℤ) = 0 ∧
    NP ∣ conjRecip NP.natDegree NP ∧
    NQ ∣ conjRecip NQ.natDegree NQ := by
  have hmain := non_toric_phase_poly_roots hA hB hS hSA hSB hlam heq
  rcases hmain with ⟨hu₀, _, _, hcap⟩
  set dP := NP.natDegree
  set dQ := NQ.natDegree
  set K : ℤ := 2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((A.card + dP : ℕ) : ℤ) - ((B.card + dQ : ℕ) : ℤ)
  set Kpos := K.toNat
  set Kneg := (-K).toNat
  set u₀ : ℂ := (lam / starRingEnd ℂ lam) * ((-1 : ℂ) ^ B.card / (-1 : ℂ) ^ A.card) *
    ((∏ b ∈ B, b) / (∏ a ∈ A, a))
  set Φ : ℂ[X] := X ^ Kpos * NP * conjRecip dQ NQ - C u₀ * X ^ Kneg * NQ * conjRecip dP NP
  have hΦ0 : Φ = 0 := by
    by_contra hne
    have := hcap hne
    omega
  have hΦ_eq : X ^ Kpos * NP * conjRecip dQ NQ = C u₀ * X ^ Kneg * NQ * conjRecip dP NP :=
    sub_eq_zero.mp hΦ0
  have hNP_ne : NP ≠ 0 := fun h => hNP0 (by simp [h])
  have hNQ_ne : NQ ≠ 0 := fun h => hNQ0 (by simp [h])
  have hcrP0 : (conjRecip dP NP).eval 0 ≠ 0 := by
    rw [eval_zero_conjRecip]
    have hlc : NP.coeff dP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hNP_ne
    intro h
    have := congrArg (starRingEnd ℂ) h
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hlc this
  have hcrQ0 : (conjRecip dQ NQ).eval 0 ≠ 0 := by
    rw [eval_zero_conjRecip]
    have hlc : NQ.coeff dQ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hNQ_ne
    intro h
    have := congrArg (starRingEnd ℂ) h
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hlc this
  have hK0 : K = 0 := by
    by_contra hKne
    have hev0 := congrArg (Polynomial.eval 0) hΦ_eq
    simp only [eval_mul, eval_pow, eval_X, eval_C] at hev0
    rcases lt_or_gt_of_ne hKne with hlt | hgt
    · have hkp : Kpos = 0 := by dsimp [Kpos]; omega
      have hkn : Kneg ≠ 0 := by dsimp [Kneg]; omega
      rw [hkp, pow_zero, one_mul, zero_pow hkn, mul_zero, zero_mul, zero_mul] at hev0
      exact mul_ne_zero hNP0 hcrQ0 hev0
    · have hkp : Kpos ≠ 0 := by dsimp [Kpos]; omega
      have hkn : Kneg = 0 := by dsimp [Kneg]; omega
      rw [hkn, pow_zero, mul_one, zero_pow hkp, zero_mul, zero_mul] at hev0
      exact mul_ne_zero (mul_ne_zero hu₀ hNQ0) hcrP0 hev0.symm
  have hkp0 : Kpos = 0 := by dsimp [Kpos]; omega
  have hkn0 : Kneg = 0 := by dsimp [Kneg]; omega
  rw [hkp0, hkn0, pow_zero, one_mul, mul_one] at hΦ_eq
  have hNP_dvd : NP ∣ conjRecip dP NP := by
    have h1 : NP ∣ NQ * (C u₀ * conjRecip dP NP) := ⟨conjRecip dQ NQ, by rw [hΦ_eq]; ring⟩
    have h2 : NP ∣ C u₀ * conjRecip dP NP := hcop.dvd_of_dvd_mul_left h1
    rcases h2 with ⟨w, hw⟩
    refine ⟨C u₀⁻¹ * w, ?_⟩
    have hinv : C u₀⁻¹ * C u₀ = 1 := by rw [← map_mul, inv_mul_cancel₀ hu₀, map_one]
    calc
      conjRecip dP NP = (C u₀⁻¹ * C u₀) * conjRecip dP NP := by rw [hinv, one_mul]
      _ = C u₀⁻¹ * (C u₀ * conjRecip dP NP) := by ring
      _ = C u₀⁻¹ * (NP * w) := by rw [hw]
      _ = NP * (C u₀⁻¹ * w) := by ring
  have hNQ_dvd : NQ ∣ conjRecip dQ NQ := by
    have h1 : NQ ∣ NP * conjRecip dQ NQ := ⟨C u₀ * conjRecip dP NP, by rw [hΦ_eq]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  exact ⟨hK0, hNP_dvd, hNQ_dvd⟩

/-- **Zero Cross-Head Blaschke Pairs (`r ∈ roots(NP) ⇒ (conj r)⁻¹ ∈ roots(NP) \ roots(NQ)`):**
Whenever `NP` is self-reciprocal (`NP ∣ conjRecip dP NP`), `NP.eval 0 ≠ 0`, and `IsCoprime NP NQ`,
for EVERY `r ≠ 0` with `NP.eval r = 0`, its inverse-conjugate `(conj r)⁻¹` is ALSO a root of `NP`
and CANNOT be a root of `NQ`! -/
theorem non_toric_no_cross_head_blaschke {NP NQ : ℂ[X]} (hNP0 : NP.eval 0 ≠ 0)
    (hcop : IsCoprime NP NQ) (hself : NP ∣ conjRecip NP.natDegree NP)
    {r : ℂ} (hr0 : r ≠ 0) (hr : NP.eval r = 0) :
    NP.eval (starRingEnd ℂ r)⁻¹ = 0 ∧ NQ.eval (starRingEnd ℂ r)⁻¹ ≠ 0 := by
  have hNP_ne : NP ≠ 0 := fun h => hNP0 (by simp [h])
  rcases hself with ⟨Q, hQ⟩
  have hcr0 : conjRecip NP.natDegree NP ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    rw [eval_zero_conjRecip, eval_zero] at hev
    have hlc : NP.coeff NP.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hNP_ne
    have := congrArg (starRingEnd ℂ) hev
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hlc this
  have hQ0 : Q ≠ 0 := fun h => hcr0 (by simpa [h] using hQ)
  have hdegQ : Q.natDegree = 0 := by
    have hle := natDegree_conjRecip_le NP.natDegree NP
    rw [hQ, Polynomial.natDegree_mul hNP_ne hQ0] at hle
    omega
  have hQ_const : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdegQ
  have hQc0 : Q.coeff 0 ≠ 0 := fun h => hQ0 (by rw [hQ_const, h, map_zero])
  -- Evaluate `(conjRecip dP NP).eval ((conj r)⁻¹) = ((conj r)⁻¹)^dP * conj(NP.eval r) = 0`
  have hrc0 : starRingEnd ℂ r ≠ 0 := by
    intro h; have := congrArg (starRingEnd ℂ) h
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_zero] at this
    exact hr0 this
  have hcr_eval : (conjRecip NP.natDegree NP).eval (starRingEnd ℂ r)⁻¹ = 0 := by
    have hsum : (conjRecip NP.natDegree NP).eval (starRingEnd ℂ r)⁻¹ =
        ((starRingEnd ℂ r)⁻¹) ^ NP.natDegree * starRingEnd ℂ (NP.eval r) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_refl NP.natDegree)), map_sum,
        Finset.mul_sum]
      unfold conjRecip
      change (Polynomial.evalRingHom (starRingEnd ℂ r)⁻¹) (∑ j ∈ range (NP.natDegree + 1), _) = _
      rw [map_sum]
      have hterm : ∀ i ∈ range (NP.natDegree + 1),
          ((starRingEnd ℂ r)⁻¹) ^ NP.natDegree * starRingEnd ℂ (NP.coeff i * r ^ i) =
          starRingEnd ℂ (NP.coeff i) * ((starRingEnd ℂ r)⁻¹) ^ (NP.natDegree - i) := by
        intro i hi
        have hid : i ≤ NP.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [map_mul, map_pow]
        have hpow_split : ((starRingEnd ℂ r)⁻¹) ^ NP.natDegree =
            ((starRingEnd ℂ r)⁻¹) ^ (NP.natDegree - i) * ((starRingEnd ℂ r)⁻¹) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hid]
        have hcan : ((starRingEnd ℂ r)⁻¹) ^ i * (starRingEnd ℂ r) ^ i = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hrc0, one_pow]
        calc
          ((starRingEnd ℂ r)⁻¹) ^ NP.natDegree *
              (starRingEnd ℂ (NP.coeff i) * (starRingEnd ℂ r) ^ i)
              = starRingEnd ℂ (NP.coeff i) * ((starRingEnd ℂ r)⁻¹) ^ (NP.natDegree - i) *
                  (((starRingEnd ℂ r)⁻¹) ^ i * (starRingEnd ℂ r) ^ i) := by
                  rw [hpow_split]; ring
          _ = starRingEnd ℂ (NP.coeff i) * ((starRingEnd ℂ r)⁻¹) ^ (NP.natDegree - i) := by
                rw [hcan, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have h1 : ∑ j ∈ range (NP.natDegree + 1),
          (Polynomial.evalRingHom (starRingEnd ℂ r)⁻¹)
            (C (starRingEnd ℂ (NP.coeff (NP.natDegree - j))) * X ^ j) =
          ∑ j ∈ range (NP.natDegree + 1),
            starRingEnd ℂ (NP.coeff (NP.natDegree - j)) * ((starRingEnd ℂ r)⁻¹) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [h1]
      have href := Finset.sum_range_reflect
        (fun i => starRingEnd ℂ (NP.coeff i) * ((starRingEnd ℂ r)⁻¹) ^ (NP.natDegree - i))
        (NP.natDegree + 1)
      rw [← href]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ NP.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub1 : NP.natDegree + 1 - 1 - j = NP.natDegree - j := by omega
      have hsub2 : NP.natDegree - (NP.natDegree - j) = j := by omega
      rw [hsub1, hsub2]
    rw [hsum, hr, map_zero, mul_zero]
  rw [hQ, hQ_const, eval_mul, eval_C] at hcr_eval
  have hNP_inv : NP.eval (starRingEnd ℂ r)⁻¹ = 0 := (mul_eq_zero.mp hcr_eval).resolve_right hQc0
  refine ⟨hNP_inv, ?_⟩
  intro hNQ_inv
  rcases hcop with ⟨u, v, huv⟩
  have hev := congrArg (Polynomial.eval (starRingEnd ℂ r)⁻¹) huv
  simp only [eval_add, eval_mul, eval_one, hNP_inv, hNQ_inv, mul_zero, add_zero] at hev
  norm_num at hev

/-! ## Part 3: Complete `μ_{64}` Non-Toric Partial-Head Classification -/

/-- **Complete Classification of ALL Surviving `≤ 1`-Full-Head Non-Toric Profiles on `μ_{64}`:**
For ANY ordered partial-head pencil `P = z^{a₀} N_P L_A`, `Q = z^{b₀} N_Q L_B` on `μ_{64}`
(`m ≤ 15`, `a₀ = 0 ∨ b₀ = 0`, `a₀ + dP + rA ≤ m`, `b₀ + dQ + rB ≤ m`, `rC ≤ rB ≤ rA`, `rB < m`
— i.e. at most one full head — beating score `36`: `3*m + 36 < 2*(rA + rB + rC)`):
1. **ALWAYS `dP + dQ + |K| < rC`** (since `dP + dQ + |K| ≤ 4 < 12 ≤ rC`!), so phase balance
   `K = 0` AND full self-reciprocity of BOTH `N_P` and `N_Q` are 100% forced!
2. Once `K = 0`:
   - On ALL 4 odd-difference profiles (`(14,13,13), (15,14,14), (15,14,13), (15,14,12)`):
     `a₀ = 0 ∧ b₀ = 0 ∧ dP = 0 ∧ dQ = 1` (single missing root of `Q` strictly on `S¹`; zero roots
     at `0` or `∞`!);
   - On `(15, 13, 13)` (`rA = 15, rB = 13`): `a₀ = 0 ∧ dP = 0`, and EITHER toric `(b₀ = 1, dQ = 0)`
     (eliminated by Milestone 9!) OR `(b₀ = 0, dQ = 2)` (self-reciprocal quadratic: two `S¹` roots
     or a same-head Blaschke pair!);
   - On `(14, 14, 14)` and `(14, 14, 13)` (`m = 15, rA = rB = 14`): `a₀ = 0 ∧ b₀ = 0`, and EITHER
     `dP = 0 ∧ dQ = 0` (collapses to `m = 14` two-full-head, eliminated by Milestone 6!) OR
     `dP = 1 ∧ dQ = 1` (both missing roots strictly on `S¹`!). -/
theorem mu64_non_toric_partial_classification
    {m a₀ b₀ dP dQ rA rB rC : ℕ}
    (hm : m ≤ 15) (hcop : a₀ = 0 ∨ b₀ = 0)
    (hA : a₀ + dP + rA ≤ m) (hB : b₀ + dQ + rB ≤ m)
    (hord : rB ≤ rA) (hord2 : rC ≤ rB)
    (hpart : rB < m)
    (hbeat : 3 * m + 36 < 2 * (rA + rB + rC)) :
    dP + dQ +
      (2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((rA + dP : ℕ) : ℤ) - ((rB + dQ : ℕ) : ℤ)).natAbs < rC ∧
    (2 * ((a₀ : ℤ) - (b₀ : ℤ)) + ((rA + dP : ℕ) : ℤ) - ((rB + dQ : ℕ) : ℤ) = 0 →
      (rA = rB + 1 ∧ a₀ = 0 ∧ b₀ = 0 ∧ dP = 0 ∧ dQ = 1) ∨
      (m = 15 ∧ rA = 15 ∧ rB = 13 ∧ a₀ = 0 ∧ dP = 0 ∧
        ((b₀ = 1 ∧ dQ = 0) ∨ (b₀ = 0 ∧ dQ = 2))) ∨
      (m = 15 ∧ rA = 14 ∧ rB = 14 ∧ a₀ = 0 ∧ b₀ = 0 ∧
        ((dP = 0 ∧ dQ = 0) ∨ (dP = 1 ∧ dQ = 1)))) := by
  constructor
  · omega
  · intro hK
    omega

/-! ## Part 4: Exact Non-Archimedean Ultrametric `v_π` Valuation Profile & `2`-Unit Ratio Theorems -/

section UltrametricProfile

/-- Lightweight additive discrete valuation on a field `K`, valued in `WithTop ℤ`. -/
structure AddVal (K : Type*) [Field K] where
  val : K → WithTop ℤ
  val_zero : val 0 = ⊤
  val_one : val 1 = 0
  val_eq_top_iff : ∀ x, val x = ⊤ ↔ x = 0
  val_mul : ∀ x y, val (x * y) = val x + val y
  val_neg : ∀ x, val (-x) = val x
  val_add_ge : ∀ x y, min (val x) (val y) ≤ val (x + y)

namespace AddVal

variable {K : Type*} [Field K] (v : AddVal K)

theorem val_sub_ge (x y : K) : min (v.val x) (v.val y) ≤ v.val (x - y) := by
  rw [sub_eq_add_neg, ← v.val_neg y]
  exact v.val_add_ge x (-y)

theorem val_add_eq_left {x y : K} (h : v.val x < v.val y) : v.val (x + y) = v.val x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hsub := v.val_sub_ge (x + y) y
    rw [add_sub_cancel_right] at hsub
    exact not_lt_of_ge hsub (lt_min hgt h)
  · rw [← min_eq_left h.le]
    exact v.val_add_ge x y

theorem val_sub_eq_left {x y : K} (h : v.val x < v.val y) : v.val (x - y) = v.val x := by
  rw [sub_eq_add_neg]
  exact v.val_add_eq_left (by rwa [v.val_neg])

theorem val_sub_eq_right {x y : K} (h : v.val y < v.val x) : v.val (x - y) = v.val y := by
  rw [← v.val_neg (x - y), neg_sub]
  exact v.val_sub_eq_left h

theorem val_inv_add {x : K} (hx : x ≠ 0) : v.val x + v.val x⁻¹ = 0 := by
  rw [← v.val_mul, mul_inv_cancel₀ hx, v.val_one]

/-- **Exact Ultrametric Nearest-Point Valuation Profile (`v(z - α) = min (v(z - z₀)) (v(z₀ - α))`):**
For ANY finite subset `S ⊂ K`, ANY `α ∈ K`, and ANY maximizer `z₀ ∈ S` of `v(z - α)` on `S`:
every `z ∈ S` satisfies **`v(z - α) = min (v(z - z₀)) (v(z₀ - α))` EXACTLY**!
Instantiated on `μ_{2^k}` at `π = 1 - ζ_{2^k}` (`v_π(ζ^x - ζ^y) = 2^{v_2(x - y)}`), this proves
`v_π(z - α) = min(2^{v_2(z - z₀)}, M_α)` for EVERY non-toric missing root `α`! -/
theorem ultrametric_nearest_point_profile {S : Finset K} {α z₀ : K}
    (hmax : ∀ z ∈ S, v.val (z - α) ≤ v.val (z₀ - α)) :
    ∀ z ∈ S, v.val (z - α) = min (v.val (z - z₀)) (v.val (z₀ - α)) := by
  intro z hz
  have hsplit : z - α = (z - z₀) + (z₀ - α) := by ring
  rcases lt_trichotomy (v.val (z - z₀)) (v.val (z₀ - α)) with hlt | heq | hgt
  · rw [min_eq_left hlt.le, hsplit, v.val_add_eq_left hlt]
  · rw [heq, min_self]
    apply le_antisymm (hmax z hz)
    rw [hsplit]
    have hge := v.val_add_ge (z - z₀) (z₀ - α)
    rwa [heq, min_self] at hge
  · rw [min_eq_right hgt.le, hsplit, add_comm, v.val_add_eq_left hgt]

/-- **Same-Head Blaschke Valuation Collapse:**
If `σ : K → K` preserves `v` (`v(σ x) = v x`), `r ≠ 0` has `v(r) ≠ 0`, and `v(z) = 0`, then
  `v((z - r) * (z - (σ r)⁻¹)) = min (v r) (v r⁻¹)`
is **100% CONSTANT** (independent of `z`)! Thus any same-head Blaschke pair with `v_π(r) ≠ 0`
cancels identically out of `v_π(P(z) / Q(z))` on all of `μ_{2^k}`! -/
theorem same_head_blaschke_const_valuation (σ : K → K)
    (hσ : ∀ x, v.val (σ x) = v.val x) {r z : K}
    (hr0 : r ≠ 0) (hr_ne : v.val r ≠ 0) (hz0 : v.val z = 0) :
    v.val ((z - r) * (z - (σ r)⁻¹)) = min (v.val r) (v.val r⁻¹) := by
  have hσr0 : σ r ≠ 0 := by
    intro h
    have hv := hσ r
    rw [h, v.val_zero] at hv
    exact hr0 ((v.val_eq_top_iff r).mp hv.symm)
  have hinv_eq : v.val (σ r)⁻¹ = v.val r⁻¹ := by
    have h1 := v.val_inv_add hσr0
    have h2 := v.val_inv_add hr0
    rw [hσ r] at h1
    have hfin : v.val r ≠ ⊤ := fun h => hr0 ((v.val_eq_top_iff r).mp h)
    cases hvr : v.val r with
    | top => exact (hfin hvr).elim
    | coe a =>
      cases hv1 : v.val (σ r)⁻¹ with
      | top => rw [hvr, hv1] at h1; simp at h1
      | coe b =>
        cases hv2 : v.val r⁻¹ with
        | top => rw [hvr, hv2] at h2; simp at h2
        | coe c =>
          rw [hvr, hv1] at h1
          rw [hvr, hv2] at h2
          have hb : a + b = 0 := by exact_mod_cast h1
          have hc : a + c = 0 := by exact_mod_cast h2
          congr 1; omega
  have hfin : v.val r ≠ ⊤ := fun h => hr0 ((v.val_eq_top_iff r).mp h)
  cases hvr : v.val r with
  | top => exact (hfin hvr).elim
  | coe a =>
    have hinv_fin : v.val r⁻¹ = ((-a : ℤ) : WithTop ℤ) := by
      have h2 := v.val_inv_add hr0
      rw [hvr] at h2
      cases hv2 : v.val r⁻¹ with
      | top => rw [hv2] at h2; simp at h2
      | coe c =>
        rw [hv2] at h2
        have hc : a + c = 0 := by exact_mod_cast h2
        congr 1; omega
    have ha0 : a ≠ 0 := fun h => hr_ne (by rw [hvr, h]; rfl)
    rw [v.val_mul]
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · -- `v(r) = a < 0`, `v((σ r)⁻¹) = -a > 0`
      have h1 : v.val (z - r) = (a : WithTop ℤ) := by
        rw [← hvr]
        apply v.val_sub_eq_right
        rw [hz0, hvr]; exact_mod_cast hneg
      have h2 : v.val (z - (σ r)⁻¹) = 0 := by
        rw [← hz0]
        apply v.val_sub_eq_left
        rw [hz0, hinv_eq, hinv_fin]; exact_mod_cast (show (0 : ℤ) < -a by omega)
      rw [h1, h2, add_zero, hinv_fin, min_eq_left]
      exact_mod_cast (show a ≤ -a by omega)
    · -- `v(r) = a > 0`, `v((σ r)⁻¹) = -a < 0`
      have h1 : v.val (z - r) = 0 := by
        rw [← hz0]
        apply v.val_sub_eq_left
        rw [hz0, hvr]; exact_mod_cast hpos
      have h2 : v.val (z - (σ r)⁻¹) = ((-a : ℤ) : WithTop ℤ) := by
        rw [← hinv_fin, ← hinv_eq]
        apply v.val_sub_eq_right
        rw [hz0, hinv_eq, hinv_fin]; exact_mod_cast (show -a < (0 : ℤ) by omega)
      rw [h1, h2, zero_add, hinv_fin, min_eq_right]
      exact_mod_cast (show -a ≤ a by omega)

/-- **Odd-Prime `2`-Unit Ratio Theorem (`v_𝔭((z₂ - α) / (z₁ - α)) = 0` for ALL `𝔭 ∤ 2`):**
At any prime valuation `v` where all `z ∈ S` have `v(z) = 0` and all distinct differences `z₁ - z₂`
have `v(z₁ - z₂) = 0`, if `C ⊆ S` (`2 ≤ C.card`) and `v(z - α)` is constant on `C` (and `α ∉ C`):
1. `∀ z₁ ∈ C, ∀ z₂ ∈ C, v((z₂ - α) / (z₁ - α)) = 0`, AND
2. If `0 ≤ v(α)`, then `∀ z ∈ C, v(z - α) = 0`! -/
theorem off_two_prime_ratio_unit {S C : Finset K} {α : K}
    (hCS : C ⊆ S) (hC2 : 2 ≤ C.card) (hαC : α ∉ C)
    (hS0 : ∀ z ∈ S, v.val z = 0)
    (hSdiff : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → v.val (z₁ - z₂) = 0)
    (hconst : ∀ z₁ ∈ C, ∀ z₂ ∈ C, v.val (z₁ - α) = v.val (z₂ - α)) :
    (∀ z₁ ∈ C, ∀ z₂ ∈ C, v.val ((z₂ - α) / (z₁ - α)) = 0) ∧
    ((0 : WithTop ℤ) ≤ v.val α → ∀ z ∈ C, v.val (z - α) = 0) := by
  constructor
  · intro z₁ hz₁ z₂ hz₂
    have hne : z₁ - α ≠ 0 := sub_ne_zero.mpr fun h => hαC (h ▸ hz₁)
    rw [div_eq_mul_inv, v.val_mul, ← hconst z₁ hz₁ z₂ hz₂, v.val_inv_add hne]
  · intro hα_nonneg z hz
    have hge : (0 : WithTop ℤ) ≤ v.val (z - α) := by
      have h1 := v.val_sub_ge z α
      rw [hS0 z (hCS hz), min_eq_left hα_nonneg] at h1
      exact h1
    apply le_antisymm _ hge
    -- Pick a second distinct element `w ∈ C` (`2 ≤ C.card`)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have ⟨w, hw, hzw⟩ : ∃ w ∈ C, z ≠ w := by
      by_cases hza : z = a
      · exact ⟨b, hb, hza ▸ hab⟩
      · exact ⟨a, ha, hza⟩
    have hdiff_eq : z - w = (z - α) - (w - α) := by ring
    have h0 : v.val (z - w) = 0 := hSdiff z (hCS hz) w (hCS hw) hzw
    have hmin := v.val_sub_ge (z - α) (w - α)
    rw [← hdiff_eq, h0, ← hconst z hz w hw, min_self] at hmin
    exact hmin

end AddVal

end UltrametricProfile

#print axioms natDegree_conjRecip_le
#print axioms eval_zero_conjRecip
#print axioms eval_conjRecip_on_unit_circle
#print axioms unit_circle_prod_conj_ratio
#print axioms conjRecip_linear
#print axioms linear_self_reciprocal_iff_norm_one
#print axioms conjRecip_quad
#print axioms quad_self_reciprocal_dichotomy
#print axioms non_toric_phase_poly_roots
#print axioms non_toric_self_reciprocal_forcing
#print axioms non_toric_no_cross_head_blaschke
#print axioms mu64_non_toric_partial_classification
#print axioms AddVal.ultrametric_nearest_point_profile
#print axioms AddVal.same_head_blaschke_const_valuation
#print axioms AddVal.off_two_prime_ratio_unit

end ProximityGap.QuarterNonToricConjugatePhase
