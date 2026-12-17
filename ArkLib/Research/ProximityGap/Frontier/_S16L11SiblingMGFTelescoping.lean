/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib

/-!
# S16 lane 11: sibling exponential-moment factorisation along the tower, telescoped

Swarm 2026-12-16, lane 11, second pass.

## Setting

Along the 2-power tower `μ_2 ⊂ μ_4 ⊂ … ⊂ μ_n` the level-`2m` period is the sum of its two
children, `η^{(2m)}_b = η^{(m)}_b + η^{(m)}_{bζ}` (`parentSum` in
`_S16L11TowerQuadraticRecursion`).  Write `Z j > 0` for the normalised exponential moment
of the level-`2^{j+1}` family at a fixed rate `λ` (the mean over `b ∈ 𝔽_p^×` of
`exp(λ η_b)`), so `Z (j+1)` is the mean of `exp(λ A_b) exp(λ B_b)` over the sibling pairs.
The *sibling ratio* `ρ_j = Z (j+1) / Z j ^ 2` equals `1` exactly when the two children
have factorising exponential moment (both children have the marginal law of level `j`,
because `b ↦ bζ` permutes `𝔽_p^×`).

## Proven here (pure algebra and Markov; no character-sum input)

* `telescoping` : `Z k = Z 0 ^ (2^k) * ∏_{j<k} ρ_j ^ (2^(k-1-j))` for any positive sequence.
  So "sibling factorisation at every level with errors `ε_j`" is an exact reformulation
  of the leaf statement, with the error at level `j` weighted by `2^(k-1-j)` (the number of
  level-`j` sibling pairs inside one leaf): it is not weaker than the leaf statement, and
  the bottom levels carry the largest weights.
* `card_le_mgf` : `#{i : x ≤ t_i} · e^{λx} ≤ Σ_i e^{λ t_i}` (`λ ≥ 0`).
* `forall_lt_of_mgf_lt` : `Σ_i e^{λ t_i} < e^{λx}` ⇒ every `t_i < x`.
* `max_lt_of_siblingFactorization` (**conditional**) : if the leaf exponential sum is
  `|s| · Z k`, `SiblingMGFFactorization Z k ε` holds and
  `|s| · Z 0^(2^k) · ∏_{j<k} (1 + ε_j)^(2^(k-1-j)) < e^{λx}`, then every leaf value is `< x`.

With `Z 0 = I_0(2λ)` (the arcsine law of `2 cos(2πb/p)`, exact up to `O(1/p)`) and all
`ε_j = 0` this is the Chernoff bound of the independent-cosine model, which gives the
first-order maximum `√(2 n log d)`; it does **not** give the second-order REM term
(Chernoff misses the `−(1/2) log log d / √(2 log d)` correction).

## Not proven here

`SiblingMGFFactorization` is not proved for any production instance; it is equivalent,
through `telescoping`, to the leaf exponential-moment bound, i.e. to relation-count
(DC-subtracted moment) control at depth `≍ log d`, the open deep rung.  This file names the
single sibling statement and shows it is a reformulation, not a reduction.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L11SiblingMGFTelescoping

open Finset

/-- **Telescoping of sibling ratios.** -/
theorem telescoping (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (k : ℕ) :
    Z k = Z 0 ^ (2 ^ k) * ∏ j ∈ range k, (Z (j + 1) / Z j ^ 2) ^ (2 ^ (k - 1 - j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : Z k ≠ 0 := (hZ k).ne'
    have hP : ∏ j ∈ range k, (Z (j + 1) / Z j ^ 2) ^ (2 ^ (k + 1 - 1 - j))
        = (∏ j ∈ range k, (Z (j + 1) / Z j ^ 2) ^ (2 ^ (k - 1 - j))) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← pow_mul]
      congr 1
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ]
    rw [Finset.prod_range_succ, hP, show k + 1 - 1 - k = 0 by omega, pow_zero, pow_one]
    set P := ∏ j ∈ range k, (Z (j + 1) / Z j ^ 2) ^ (2 ^ (k - 1 - j)) with hPdef
    set r := Z (k + 1) / Z k ^ 2 with hr
    have hZk1 : Z (k + 1) = r * Z k ^ 2 := by rw [hr]; field_simp
    rw [hZk1, ih, pow_succ 2 k, pow_mul]
    ring

/-- Markov / Chernoff counting bound. -/
theorem card_le_mgf {ι : Type*} (s : Finset ι) (t : ι → ℝ) (lam x : ℝ) (hlam : 0 ≤ lam) :
    ((s.filter fun i => x ≤ t i).card : ℝ) * Real.exp (lam * x)
      ≤ ∑ i ∈ s, Real.exp (lam * t i) := by
  classical
  calc ((s.filter fun i => x ≤ t i).card : ℝ) * Real.exp (lam * x)
      = ∑ i ∈ s.filter (fun i => x ≤ t i), Real.exp (lam * x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => x ≤ t i), Real.exp (lam * t i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.2 hlam)
    _ ≤ ∑ i ∈ s, Real.exp (lam * t i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => (Real.exp_pos _).le)

/-- If the exponential sum is below `e^{λx}`, no value reaches `x`. -/
theorem forall_lt_of_mgf_lt {ι : Type*} (s : Finset ι) (t : ι → ℝ) (lam x : ℝ)
    (hlam : 0 ≤ lam) (h : ∑ i ∈ s, Real.exp (lam * t i) < Real.exp (lam * x)) :
    ∀ i ∈ s, t i < x := by
  intro i hi
  by_contra hcon'
  have hcon : x ≤ t i := not_lt.mp hcon'
  have h1 : Real.exp (lam * x) ≤ Real.exp (lam * t i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcon hlam)
  have h2 : Real.exp (lam * t i) ≤ ∑ j ∈ s, Real.exp (lam * t j) :=
    Finset.single_le_sum (f := fun j => Real.exp (lam * t j))
      (fun j _ => (Real.exp_pos _).le) hi
  linarith

/-- **The sibling statement.**  At every level `j < k` the two children have exponential
moment factorising up to the factor `1 + ε j`. -/
def SiblingMGFFactorization (Z : ℕ → ℝ) (k : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ j < k, Z (j + 1) / Z j ^ 2 ≤ 1 + ε j

/-- **Conditional maximum bound from sibling factorisation** (conditional on
`SiblingMGFFactorization`, which is open at production). -/
theorem max_lt_of_siblingFactorization {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (Z : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (k : ℕ) (ε : ℕ → ℝ) (lam x : ℝ) (hlam : 0 ≤ lam)
    (hleaf : ∑ i ∈ s, Real.exp (lam * t i) = (s.card : ℝ) * Z k)
    (hsib : SiblingMGFFactorization Z k ε)
    (hbudget : (s.card : ℝ) * Z 0 ^ (2 ^ k) * ∏ j ∈ range k, (1 + ε j) ^ (2 ^ (k - 1 - j))
      < Real.exp (lam * x)) :
    ∀ i ∈ s, t i < x := by
  apply forall_lt_of_mgf_lt s t lam x hlam
  rw [hleaf, telescoping Z hZ k, ← mul_assoc]
  refine lt_of_le_of_lt ?_ hbudget
  apply mul_le_mul_of_nonneg_left _ (by
    have := hZ 0
    positivity)
  apply Finset.prod_le_prod₀
  · intro j _
    have : 0 < Z (j + 1) / Z j ^ 2 := div_pos (hZ _) (pow_pos (hZ _) 2)
    positivity
  · intro j hj
    rw [Finset.mem_range] at hj
    exact pow_le_pow_left₀ (div_pos (hZ _) (pow_pos (hZ _) 2)).le (hsib j hj) _

#print axioms telescoping
#print axioms card_le_mgf
#print axioms forall_lt_of_mgf_lt
#print axioms max_lt_of_siblingFactorization

end ArkLib.ProximityGap.Frontier.S16L11SiblingMGFTelescoping
