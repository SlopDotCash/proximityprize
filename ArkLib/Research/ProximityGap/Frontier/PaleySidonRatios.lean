/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A packing test on the original Paley matrix (`paley-sidon-ratios.md`)

Standalone Mathlib-only formalization of the Cauchy-Schwarz cyclic-quotient packing bound, the
excess-collision multiplicative energy identity at `r = 1`, the `r = 1` Gram-entry mean identity,
and the `t = 1` numerator identity from `docs/research/proximity-gap/paley-sidon-ratios.md`:

1. **`cyclic_quotient_cauchy_bound`:** for any finite quotient of size `q ≥ 1`, signed balanced
   character `ψ : Fin q → ℝ` (`∑ z, ψ z = 0`, `∀ z, ψ z ^ 2 = 1`), and multiplicity count
   `R : Fin q → ℕ` with `∑ z, R z = M` (`0 < M`), setting `C = ∑ z, (R z : ℝ) * ((R z : ℝ) - 1)`:
   - `(∑ z, ψ z * (R z : ℝ) / M) ^ 2 ≤ q * ∑ z, ((R z : ℝ) / M - 1 / q) ^ 2`,
   - `q * ∑ z, ((R z : ℝ) / M - 1 / q) ^ 2 = (q / M) * (1 + C / M) - 1`.
2. **`r1_conditional_sign_mean`:** for `K : Fin n → ℝ` with `∀ c, K c ^ 2 = 1` and `2 ≤ n`,
   setting `S = ∑ c, K c`, proves
   `∑ c₁, ∑ c₂, (if c₁ ≠ c₂ then K c₁ * K c₂ else 0) = S ^ 2 - n`, so the conditional mean
   divided by `n * (n - 1)` equals `(n * (S / n) ^ 2 - 1) / (n - 1)`.
3. **`r1_excess_collision_from_energy`:** proves the exact algebraic identity
   `C_ab = E_mul - 2 * n^2 + n` relating the excess pair-quotient collision count `S_rest_sq -
   S_rest` to `E_mul = n^2 + S_rest_sq` when `S_rest = n * (n - 1)`.
4. **`quotient_shift_one_identity`:** over any commutative ring, proves
   `(c - b) * (d - a) - 1 * (c - a) * (d - b) = (b - a) * (c - d)`.

This file does NOT formalize the Gram eigenvalue bound `D^4 ≤ m^{-2} ∑ K_{ab}^2`, the `O_r(1/n)`
distinct-sampling error term, the complete character correlation sum `∑_t |E χ(z - t)|^2`, or the
unrestricted nonzero shift theorem.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySidonRatios

/-! ### 1. Cauchy-Schwarz packing bound on a cyclic quotient -/

theorem cyclic_quotient_cauchy_bound {q : ℕ} (hq : 0 < q)
    (ψ : Fin q → ℝ) (hsumψ : ∑ z : Fin q, ψ z = 0) (hsqψ : ∀ z : Fin q, ψ z ^ 2 = 1)
    (R : Fin q → ℕ) (M : ℝ) (hM : 0 < M) (hsumR : ∑ z : Fin q, (R z : ℝ) = M) :
    let C : ℝ := ∑ z : Fin q, (R z : ℝ) * ((R z : ℝ) - 1)
    (∑ z : Fin q, ψ z * ((R z : ℝ) / M)) ^ 2 ≤
      (q : ℝ) * ∑ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 ∧
    (q : ℝ) * ∑ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 =
      ((q : ℝ) / M) * (1 + C / M) - 1 := by
  dsimp only
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcent : ∑ z : Fin q, ψ z * ((R z : ℝ) / M) =
      ∑ z : Fin q, ψ z * ((R z : ℝ) / M - 1 / (q : ℝ)) := by
    have hzero : ∑ z : Fin q, ψ z * (1 / (q : ℝ)) = 0 := by
      rw [← Finset.sum_mul, hsumψ, zero_mul]
    have hsub : ∑ z : Fin q, ψ z * ((R z : ℝ) / M - 1 / (q : ℝ)) =
        (∑ z : Fin q, ψ z * ((R z : ℝ) / M)) - ∑ z : Fin q, ψ z * (1 / (q : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hcs : (∑ z : Fin q, ψ z * ((R z : ℝ) / M)) ^ 2 ≤
      (q : ℝ) * ∑ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 := by
    rw [hcent]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ψ
      (fun z : Fin q => (R z : ℝ) / M - 1 / (q : ℝ))
    have hψ2 : ∑ z : Fin q, ψ z ^ 2 = (q : ℝ) := by
      simp [hsqψ]
    rwa [hψ2] at h
  have hid : (q : ℝ) * ∑ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 =
      ((q : ℝ) / M) * (1 + (∑ z : Fin q, (R z : ℝ) * ((R z : ℝ) - 1)) / M) - 1 := by
    have hexp : ∑ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 =
        (∑ z : Fin q, (R z : ℝ) ^ 2) / M ^ 2 - 1 / (q : ℝ) := by
      have h1 : ∀ z : Fin q, ((R z : ℝ) / M - 1 / (q : ℝ)) ^ 2 =
          (R z : ℝ) ^ 2 / M ^ 2 - 2 / (M * (q : ℝ)) * (R z : ℝ) + 1 / (q : ℝ) ^ 2 :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, hsumR]
      have hc : (∑ _z : Fin q, (1 : ℝ)) / (q : ℝ) ^ 2 = 1 / (q : ℝ) := by
        simp [sq]
      rw [hc]
      field_simp [hM.ne', hqR.ne']
      ring
    have hC : ∑ z : Fin q, (R z : ℝ) * ((R z : ℝ) - 1) =
        (∑ z : Fin q, (R z : ℝ) ^ 2) - M := by
      have h1 : ∀ z : Fin q, (R z : ℝ) * ((R z : ℝ) - 1) = (R z : ℝ) ^ 2 - (R z : ℝ) :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, hsumR]
    rw [hexp, hC]
    field_simp [hM.ne', hqR.ne']
    ring
  exact ⟨hcs, hid⟩

/-! ### 2. Exact `r = 1` conditional sign mean -/

theorem r1_conditional_sign_mean {n : ℕ} (hn : 2 ≤ n)
    (χ : Fin n → ℝ) (hχ : ∀ c, χ c ^ 2 = 1) :
    let K : ℝ := (∑ c : Fin n, χ c) / (n : ℝ)
    (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁ ≠ c₂ then χ c₁ * χ c₂ else 0) /
      ((n : ℝ) * ((n : ℝ) - 1)) = ((n : ℝ) * K ^ 2 - 1) / ((n : ℝ) - 1) := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htot : ∑ c₁ : Fin n, ∑ c₂ : Fin n, χ c₁ * χ c₂ = (∑ c : Fin n, χ c) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => (Finset.mul_sum _ _ _).symm
  have hdiag : ∑ c : Fin n, χ c * χ c = (n : ℝ) := by
    have : ∀ c : Fin n, χ c * χ c = 1 := fun c => by rw [← sq, hχ c]
    simp [this]
  have hoff : ∑ c₁ : Fin n, ∑ c₂ : Fin n, (if c₁ ≠ c₂ then χ c₁ * χ c₂ else 0) =
      (∑ c : Fin n, χ c) ^ 2 - (n : ℝ) := by
    have hsplit : ∑ c₁ : Fin n, ∑ c₂ : Fin n, χ c₁ * χ c₂ =
        (∑ c₁ : Fin n, ∑ c₂ : Fin n, if c₁ ≠ c₂ then χ c₁ * χ c₂ else 0) +
        (∑ c : Fin n, χ c * χ c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      have h := Finset.add_sum_erase Finset.univ (fun c₂ : Fin n => χ c₁ * χ c₂)
        (Finset.mem_univ c₁)
      have he : ∑ c₂ ∈ Finset.univ.erase c₁, χ c₁ * χ c₂ =
          ∑ c₂ : Fin n, if c₁ ≠ c₂ then χ c₁ * χ c₂ else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c₂; simp [Finset.mem_erase, ne_comm]
      linarith
    linarith
  rw [hoff]
  field_simp [hnpos.ne', hn1]

/-! ### 3. Excess collision vs. multiplicative energy at `r = 1` -/

theorem r1_excess_collision_from_energy (n : ℕ) (S_rest_sq S_rest : ℤ)
    (hsum : S_rest = (n : ℤ) * ((n : ℤ) - 1)) :
    let E_mul : ℤ := (n : ℤ) ^ 2 + S_rest_sq
    let C_ab : ℤ := S_rest_sq - S_rest
    C_ab = E_mul - 2 * (n : ℤ) ^ 2 + (n : ℤ) := by
  dsimp only
  linarith

/-! ### 4. Quotient shift `t = 1` identity -/

theorem quotient_shift_one_identity {R : Type*} [CommRing R] (a b c d : R) :
    (c - b) * (d - a) - 1 * (c - a) * (d - b) = (b - a) * (c - d) := by
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleySidonRatios
