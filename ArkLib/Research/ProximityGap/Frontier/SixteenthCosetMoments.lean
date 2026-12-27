/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Four coset moments at sixteenth rate (`sixteenth-coset-moments.md`)

Standalone Mathlib-only formalization of the algebraic, degree-counting, parity, norm-threshold,
and class-count lemmas in `docs/research/proximity-gap/sixteenth-coset-moments.md`:

1. **`sixteenth_classes_needed`:** exact BLS12-381 sixteenth-rate parameter and class-count checks
   (`t = 34 * h = 71303168`, `n - t = 1002438656`, `512 * cap_rat1 = cap_rat2`, and
   `1 + B_BLS / cap = 8032, 16, 78871`).
2. **`rotation_invariance_degree_bound`:** if `X ^ s ∣ J`, `U.natDegree + V.natDegree ≤ a₀ + s`,
   and `J ≠ 0 → J.natDegree + a₀ + 1 ≤ U.natDegree + V.natDegree`, then `J = 0`.
3. **`quotient_power_sum_reach`:** with `a₀ = 2 * h + ℓ - s - q`, `q ≤ ℓ`, and
   `1 ≤ s ≤ 2 * h + ℓ - q`, any `d_h ≤ 2 * h - ℓ - q` satisfies `d_h + 2 * ℓ ≤ a₀ + s`, and
   `h ≤ a₀ ∨ h ≤ s - 1`.
4. **`orbit_sub_min_const`:** if `f - g` takes the same value at every point of a finite nonempty
   orbit `O`, then `f x - min_O f = g x - min_O g` for all `x ∈ O`.
5. **`sixteenth_norm_thresholds`:** exact checks `249 ^ 32 < P_BLS` (forcing `E ≥ 250`) and
   `512 ^ 16 < P_BLS` (forcing `d_j = d_{j+32}` for the square test).
6. **`energy_even_of_sum_even`, `fold_norm_le_1024`, `fold_norm_le_512`:** parity
   `E = ∑ (u_j - u_{j+64})^2 ≡ ∑ u_j (mod 2)` and squared-norm caps `1024` and `512`.
7. **`diag_weights_sum_eq` & `laurent_pair_even_step`:** exact generating-function identities
   `a + 2b + 2c = ∑_{k=0}^4 C(4, k)^2 z^(2k)` (where `a = (1+4z^2+z^4)^2`, `b = (2z+2z^3)^2`,
   `c = z^4`) and
   `P(Y) * P(-Y) = (a^2 - 2b^2 + 2c^2) + (2ac - b^2)(Y^2 + Y^{-2}) + c^2(Y^4 + Y^{-4})`.

Note: Standalone structural and algebraic lemmas. They do not formalize the exact moment
polynomial verifier `scripts/probes/fourth_order_lists/sixteenth_coset_moments.py`, the complex
character-averaging / Hölder inequality, the cyclotomic norm divisibility theorem, or
`RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.SixteenthCosetMoments

open Finset Polynomial
open scoped BigOperators

/-- BLS12-381 scalar field modulus. -/
def blsPrime : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

/-- Exact BLS12-381 sixteenth-rate class-count thresholds (`8032`, `16`, `78871`). -/
theorem sixteenth_classes_needed :
    let h : ℕ := 2 ^ 21
    let n : ℕ := 2 ^ 30
    let B : ℕ := blsPrime / 2 ^ 128
    let capRat1 : ℕ := 19186635996035279680523938476322227
    let capRat2 : ℕ := 9823557629970063196428256499876980224
    let capPoly : ℕ := 1953784530035374704920294692865370
    34 * h = 71303168 ∧
    n - 34 * h = 1002438656 ∧
    512 * capRat1 = capRat2 ∧
    1 + B / capRat1 = 8032 ∧
    1 + B / capRat2 = 16 ∧
    1 + B / capPoly = 78871 := by
  simp only [blsPrime]
  norm_num

/-- Rotation-invariance degree squeeze: if `X ^ s ∣ J`, `deg U + deg V ≤ a₀ + s`, and any nonzero
`J` satisfies `deg J + a₀ + 1 ≤ deg U + deg V`, then `J = 0`. -/
theorem rotation_invariance_degree_bound {K : Type*} [Field K]
    (J : Polynomial K) (s a₀ dUV : ℕ)
    (hdvd : X ^ s ∣ J)
    (hdle : dUV ≤ a₀ + s)
    (hdeg : J ≠ 0 → J.natDegree + a₀ + 1 ≤ dUV) :
    J = 0 := by
  by_contra hne
  have hs_le : s ≤ J.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hdvd hne
    simpa [Polynomial.natDegree_X_pow] using h
  have := hdeg hne
  omega

/-- Power-sum reach and diameter arithmetic for the rational case (`q ≤ ℓ`, `1 ≤ s ≤ 2h + ℓ - q`):
`d_h ≤ 2h - ℓ - q` implies `d_h + 2ℓ ≤ a₀ + s`, and `h ≤ a₀ ∨ h ≤ s - 1`. -/
theorem quotient_power_sum_reach {h ℓ s q dh : ℕ}
    (hq : q ≤ ℓ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * h + ℓ - q)
    (hdh : dh ≤ 2 * h - ℓ - q) (hℓ : ℓ ≤ 2 * h - q) :
    let a₀ := 2 * h + ℓ - s - q
    dh + 2 * ℓ ≤ a₀ + s ∧
    a₀ + (s - 1) = 2 * h + ℓ - q - 1 ∧
    (h = 0 ∨ h ≤ a₀ ∨ h ≤ s - 1) := by
  intro a₀
  refine ⟨by omega, by omega, ?_⟩
  omega

/-- Orbit gcd-subtraction invariance: if `f x - g x` is constant on a nonempty finite set `O`,
then subtracting each function's minimum on `O` yields identical values on `O`. -/
theorem orbit_sub_min_const {α : Type*} (O : Finset α) (hO : O.Nonempty)
    (f g : α → ℤ) (c : ℤ) (hdiff : ∀ x ∈ O, f x - g x = c) :
    let mf := (O.image f).min' (hO.image f)
    let mg := (O.image g).min' (hO.image g)
    ∀ x ∈ O, f x - mf = g x - mg := by
  intro mf mg x hx
  have hmf_le : mf ≤ mg + c := by
    obtain ⟨y, hyO, hy_eq⟩ := mem_image.mp (min'_mem (O.image g) (hO.image g))
    have hfy : mf ≤ f y := min'_le _ _ (mem_image_of_mem f hyO)
    have hdiffy := hdiff y hyO
    omega
  have hmg_le : mg + c ≤ mf := by
    obtain ⟨y, hyO, hy_eq⟩ := mem_image.mp (min'_mem (O.image f) (hO.image f))
    have hgy : mg ≤ g y := min'_le _ _ (mem_image_of_mem g hyO)
    have hdiffy := hdiff y hyO
    omega
  have hfc : mf = mg + c := by omega
  have hdx := hdiff x hx
  omega

/-- Exact cyclotomic norm thresholds over BLS12-381 (`249 ^ 32 < P_BLS`, `512 ^ 16 < P_BLS`). -/
theorem sixteenth_norm_thresholds :
    249 ^ 32 < blsPrime ∧ 512 ^ 16 < blsPrime := by
  simp only [blsPrime]
  norm_num

/-- Parity of folded energy: `∑_{j<64} (u_j - u_{j+64})^2 ≡ ∑_{j<64} (u_j + u_{j+64}) (mod 2)`. -/
theorem energy_even_of_sum_even (u₁ u₂ : Fin 64 → ℤ)
    (heven : ((∑ j : Fin 64, u₁ j) + ∑ j : Fin 64, u₂ j) % 2 = 0) :
    (∑ j : Fin 64, (u₁ j - u₂ j) ^ 2) % 2 = 0 := by
  have hdiff : (2 : ℤ) ∣ (∑ j : Fin 64, (u₁ j - u₂ j) ^ 2) -
      ((∑ j : Fin 64, u₁ j) + ∑ j : Fin 64, u₂ j) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine dvd_sum fun j _ => ?_
    have hpar : (u₁ j - u₂ j) ^ 2 - (u₁ j + u₂ j) =
        (u₁ j - u₂ j) * (u₁ j - u₂ j - 1) - 2 * u₂ j := by ring
    rw [hpar]
    have hconsec : (2 : ℤ) ∣ (u₁ j - u₂ j) * (u₁ j - u₂ j - 1) := by
      rcases Int.even_or_odd (u₁ j - u₂ j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
      · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
    exact dvd_sub hconsec ⟨u₂ j, by ring⟩
  omega

/-- Folded energy cap for `64` coordinates in `[-4, 4]`: `∑ c_j^2 ≤ 1024`. -/
theorem fold_norm_le_1024 (c : Fin 64 → ℤ) (hc : ∀ j : Fin 64, |c j| ≤ 4) :
    ∑ j : Fin 64, c j ^ 2 ≤ 1024 := by
  have h : ∑ j : Fin 64, c j ^ 2 ≤ ∑ _j : Fin 64, (16 : ℤ) :=
    sum_le_sum fun j _ => by nlinarith [hc j, sq_abs (c j), abs_nonneg (c j)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- Folded energy cap for `32` differences of entries in `[-2, 2]`: `∑ (d₁ - d₂)^2 ≤ 512`. -/
theorem fold_norm_le_512 (d₁ d₂ : Fin 32 → ℤ)
    (h1 : ∀ j : Fin 32, |d₁ j| ≤ 2) (h2 : ∀ j : Fin 32, |d₂ j| ≤ 2) :
    ∑ j : Fin 32, (d₁ j - d₂ j) ^ 2 ≤ 512 := by
  have h : ∑ j : Fin 32, (d₁ j - d₂ j) ^ 2 ≤ ∑ _j : Fin 32, (16 : ℤ) :=
    sum_le_sum fun j _ => by
      have habs : |d₁ j - d₂ j| ≤ 4 := by
        have := abs_sub (d₁ j) (d₂ j); linarith [h1 j, h2 j]
      nlinarith [sq_abs (d₁ j - d₂ j), abs_nonneg (d₁ j - d₂ j)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  omega

/-- Diagonal generating-function weight identity:
`a + 2 * b + 2 * c = ∑_{k=0}^4 C(4, k)^2 * z^(2k)` with
`a = (1 + 4z^2 + z^4)^2`, `b = (2z + 2z^3)^2`, `c = z^4`. -/
theorem diag_weights_sum_eq (z : ℚ) :
    let a := (1 + 4 * z ^ 2 + z ^ 4) ^ 2
    let b := (2 * z + 2 * z ^ 3) ^ 2
    let c := z ^ 4
    a + 2 * b + 2 * c = ∑ k ∈ range 5, (Nat.choose 4 k : ℚ) ^ 2 * z ^ (2 * k) := by
  simp only [sum_range_succ, sum_range_zero, Nat.choose]
  ring

/-- One-step character-averaging Laurent pairing identity `P(Y) * P(-Y)` (`W = Y^2`). -/
theorem laurent_pair_even_step {K : Type*} [Field K] (a b c Y : K) (hY : Y ≠ 0) :
    let P := fun t : K => a + b * (t + t⁻¹) + c * (t ^ 2 + (t ^ 2)⁻¹)
    let W := Y ^ 2
    P Y * P (-Y) =
      (a ^ 2 - 2 * b ^ 2 + 2 * c ^ 2) +
      (2 * a * c - b ^ 2) * (W + W⁻¹) +
      c ^ 2 * (W ^ 2 + (W ^ 2)⁻¹) := by
  field_simp [hY]
  ring

end ProximityGap.SixteenthCosetMoments
