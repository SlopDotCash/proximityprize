/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Top-weight contact in the order-four triangular basis

The arithmetic bound only needs the upper inequalities of a feasible promotion.
The coefficient lemma is independent of the construction of the basis. It
takes the columnwise divisibilities after removal of the invertible matrix
and the weight shifts in the inverse expansion as inputs.
-/

namespace ProximityGap.TopJetContact

/-- Bound the column order in terms of the missing weight z.
The exponents of slots zero through four are b, i, j, a and r. -/
theorem promotion_bound {b i j a r t W z q C δ u v g : ℕ}
    (ht : t = b + i + j + a + r) (hw : W = i + 2*j + 3*a + 4*r + z)
    (hq : q = r + C) (h₁ : δ ≤ 3*u + min u C)
    (h₂ : δ ≤ i + u + 2*v + min v C) (h₃ : δ ≤ i + j + z + g)
    (hz : u + v + g ≤ z) :
    b + δ ≤ t - (W + 2 - q) / 3 + 2*z := by
  have h : 3*δ ≤ 2*i + j + 5*z + C := by
    have hu := min_le_right u C
    have hv := min_le_left v C
    omega
  have h' : 3*(b + δ) + W ≤ 3*t + 6*z + q := by omega
  omega

/-- The common constant for degree ten, weights eight and nine,
and last-slot cap one. -/
theorem ten_bound {W : ℕ} (h₁ : 8 ≤ W) (h₂ : W ≤ 9) :
    10 - (W + 2 - 1) / 3 = 7 := by omega

/-- Forming a top-weight coefficient from shifted columns costs at
most twice its order in the contact estimate. -/
theorem coefficient_dvd {R ι : Type*} [CommRing R] [IsDomain R]
    {T : R} (hT : T ≠ 0) (I : Finset ι) (z L : ι → ℕ) (c f : ι → R)
    (m g : ℕ) (hL : ∀ i ∈ I, L i ≤ m + 2*z i)
    (hc : ∀ i ∈ I, T ^ g ∣ T ^ L i * c i) :
    T ^ ((g - m + 1) / 2) ∣ ∑ i ∈ I, T ^ z i * c i * f i := by
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  have hk : T ^ (g - L i) ∣ c i := by
    by_cases he : L i ≤ g
    · apply (mul_dvd_mul_iff_left (pow_ne_zero (L i) hT)).mp
      rw [← pow_add, Nat.add_sub_of_le he]
      exact hc i hi
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge he)]
  have hs : (g - m + 1) / 2 ≤ z i + (g - L i) := by
    have := hL i hi
    omega
  apply (pow_dvd_pow T hs).trans
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) hk

/-- A compressed band with width l and a nonzero column at deficiency
at most b imposes a restriction on its top weight W. Use all suffixes
with h = 0, or omit the last suffix and give its unused cap to the first. -/
theorem band_bound {ι : Type*} (I : Finset ι) (D a c : ι → ℕ)
    {n l b h W z : ℕ} (hI : I.card = n + 1)
    (hW : W ≤ (∑ i ∈ I, D i) + z + h)
    (ha : ∑ i ∈ I, a i ≤ z) (hb : z ≤ b)
    (hD : ∀ i ∈ I, D i ≤ l + n * a i + c i) :
    W ≤ (n + 1) * (l + b) + h + ∑ i ∈ I, c i := by
  have H : ∑ i ∈ I, D i ≤ ∑ i ∈ I, (l + n * a i + c i) :=
    Finset.sum_le_sum hD
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    hI, ← Finset.mul_sum] at H
  have hz := Nat.mul_le_mul_left n (ha.trans hb)
  rw [Nat.mul_add, Nat.add_mul n 1 b, one_mul]
  omega

#print axioms band_bound
#print axioms promotion_bound
#print axioms ten_bound
#print axioms coefficient_dvd

end ProximityGap.TopJetContact
