/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Characteristic-free algebraic contact, syzygy resultant, and reduced discriminant engine

This module proves unconditional, characteristic-free commutative-algebra lemmas written in
support of a planned first-order hidden-derivative (`d = 1`) attack on the second-prime
half-rate Johnson pivot `e = 314,491,699`.

Honesty boundary: the pivot is open and this module does not address it. No statement here
mentions a Reed–Solomon code, `mcaError`, or a set of bad scalars (item 5 is a plain root count).
`FirstOrderContact` is a locally defined structure packaging two families of polynomial
identities; it is never derived from an actual interpolant, so the "contact" theorems are
consequences of that definition only. `sylvMat` and `reducedDiscMat` are locally defined matrices;
no lemma identifies `sylvMat` with Mathlib's `Polynomial.sylvester` / `Polynomial.resultant`.

1. **Matrix Valuation Potential Theorem (`dvd_det_of_potentials`)**:
   Over any commutative ring `R`, if `X ^ W r c ∣ M r c` for every entry of an `n × n` matrix
   `M` over `R[X]`, and integer potentials `u, v : Fin n → ℤ` satisfy `u r + v c ≤ W r c`,
   then `X ^ S ∣ M.det` for every `S ≤ ∑ r, u r + ∑ c, v c`. (Intended use: the Hungarian /
   Newton-polygon lower bounds of the written argument. No such instance is derived in Lean.)
2. **First-Order Contact Equations (`FirstOrderContact`)**:
   The intended source is a pair `A, B ∈ R[T][U]` whose shifted jet
   `A(T, T(Y₁ + E)) Y₁ + B(T, T(Y₁ + E))` vanishes through `(T, E)`-order `< k` (`k ≥ 1`); that
   this vanishing yields the `E⁰` and `E¹` identities of `FirstOrderContact` is NOT proved here.
   Assuming `FirstOrderContact A B k`, those identities force (in EVERY characteristic, via
   formal `Y₁`-differentiation with zero division):
   - `BiMultGe (k - 1) A` and `BiMultGe (k - 1) B`;
   - **Syzygy bi-multiplicity (`syzygy_biMult_ge_succ`)**: `C := T * B + U * A` has `BiMultGe (k + 1) C`;
   - **`T^{k - d_B} ∣ A_{k-1}` divisibility (`tight_a_coeff_eq_zero_of_ge_degB`)**: if
     `deg_U(B) ≤ d_B` and `k ≥ 1`, then `a_{k-1-s, s} = 0` for every `d_B ≤ s ≤ k - 1` (and
     when `d_B = 0`, `forced_slack_of_degB_zero` proves `BiMultGe k A ∧ BiMultGe k B`);
   - **Complement vanishing on `B` (`tight_b_coeff_eq_zero_of_a_div`)**: `b_{k-1, 0} = 0`, and
     if `T^{t_A} ∣ A_{k-1}` (`∀ s, k - 1 < s + t_A → s ≤ k - 1 → a_{k-1-s, s} = 0`), then
     `b_{k-1-s, s} = 0` for all `s` with `k < s + t_A` and `s ≤ k - 1`.
3. **Exact Syzygy Resultant Matrix Identity (`det_sylvMat_syzygy`)**:
   For ANY `P, Q, B ∈ R[T][U]` with `A = P * Q`, `deg_U(P) ≤ d_P`, `deg_U(Q) ≤ d_Q`,
   `deg_U(B) ≤ d_B`, `d_C ≥ max (d_P + d_Q + 1) d_B`, and `C = T * B + U * A`:
   `det (sylvMat d_P d_C P C) = (P.coeff d_P) ^ (d_C - d_B) * T ^ d_P * det (sylvMat d_P d_B P B)`.
   This holds over ANY commutative ring `R`, with ZERO field, root, or characteristic assumptions.
4. **Exact Reduced `(2 d - 2) × (2 d - 2)` Discriminant Matrix Identity (`det_sylvMat_deriv_eq_lc_mul_reducedDisc`)**:
   For ANY `P ∈ R[X]` of degree `≤ d` (`d ≥ 2`):
   `det (sylvMat d (d - 1) P P.derivative) = P.coeff d * det (reducedDiscMat d hd P)`.
   (Intended use: discriminant valuation bounds with no division by `lc(P)`. No valuation of
   `reducedDiscMat` is computed in this module.)
5. **Linear-Factor Identity-Site Bound (`linear_factor_site_card_le`)**:
   If a linear factor `c(X) Y₀ + g₀(X)` is nonzero on a witnessing polynomial `q(X)` of degree
   `≤ d` agreeing with a received word on `≥ t` sites, then its identity-site set `S_M` has
   cardinality `|S_M| ≤ (n - t) + (d + d_c)`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.PivotHalfDrdosAlgebra

open Finset Polynomial Matrix

noncomputable section

/-! ## Section 1: Matrix valuation potential theorem (Hungarian duality soundness) -/

section MatrixValuation

variable {R : Type*} [CommRing R]

/-- If `X ^ W r c ∣ M r c` for every entry of an `n × n` polynomial matrix `M` over `R[X]`
and integer potentials `u, v : Fin n → ℤ` satisfy `u r + v c ≤ W r c`, then
`X ^ S ∣ M.det` for every natural `S ≤ ∑ r, u r + ∑ c, v c`. -/
theorem dvd_det_of_potentials {n : ℕ} (M : Matrix (Fin n) (Fin n) R[X])
    (W : Fin n → Fin n → ℕ) (u v : Fin n → ℤ) (S : ℕ)
    (hM : ∀ r c, (Polynomial.X : R[X]) ^ W r c ∣ M r c)
    (huv : ∀ r c, u r + v c ≤ (W r c : ℤ))
    (hS : (S : ℤ) ≤ ∑ r : Fin n, u r + ∑ c : Fin n, v c) :
    (Polynomial.X : R[X]) ^ S ∣ M.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have hsum : S ≤ ∑ i : Fin n, W (σ i) i := by
    have h1 : ∑ i : Fin n, (u (σ i) + v i) ≤ ∑ i : Fin n, (W (σ i) i : ℤ) :=
      Finset.sum_le_sum fun i _ => huv (σ i) i
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ u] at h1
    have h2 : (S : ℤ) ≤ ∑ i : Fin n, (W (σ i) i : ℤ) := hS.trans h1
    exact_mod_cast h2
  have hprod : (Polynomial.X : R[X]) ^ (∑ i : Fin n, W (σ i) i) ∣ ∏ i : Fin n, M (σ i) i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hM (σ i) i
  have hdiv : (Polynomial.X : R[X]) ^ S ∣ ∏ i : Fin n, M (σ i) i :=
    (pow_dvd_pow Polynomial.X hsum).trans hprod
  exact hdiv.trans ⟨((Equiv.Perm.sign σ : ℤ) : R[X]), by
    rw [Units.smul_def, zsmul_eq_mul, mul_comm]⟩

/-- Convenience corollary with `S = (∑ r, u r + ∑ c, v c).toNat`. -/
theorem dvd_det_of_potentials_toNat {n : ℕ} (M : Matrix (Fin n) (Fin n) R[X])
    (W : Fin n → Fin n → ℕ) (u v : Fin n → ℤ)
    (hM : ∀ r c, (Polynomial.X : R[X]) ^ W r c ∣ M r c)
    (huv : ∀ r c, u r + v c ≤ (W r c : ℤ))
    (hnn : 0 ≤ ∑ r : Fin n, u r + ∑ c : Fin n, v c) :
    (Polynomial.X : R[X]) ^ (∑ r : Fin n, u r + ∑ c : Fin n, v c).toNat ∣ M.det := by
  apply dvd_det_of_potentials M W u v _ hM huv
  omega

end MatrixValuation

/-! ## Section 2: Exact first-order local contact equations and `T^{k - d_B} ∣ A_{k-1}` -/

section LocalContact

variable {R : Type*} [CommRing R]

/-- Coefficient of `T^r U^s` in `P ∈ R[T][U]`, where the outer indeterminate is `U`
and the inner indeterminate is `T`. -/
def biCoeff (P : R[X][X]) (r s : ℕ) : R :=
  (P.coeff s).coeff r

/-- `P ∈ R[T][U]` has `(T, U)`-bidegree multiplicity at least `m`: every monomial
`T^r U^s` with `r + s < m` has zero coefficient. -/
def BiMultGe (m : ℕ) (P : R[X][X]) : Prop :=
  ∀ r s, r + s < m → biCoeff P r s = 0

/-- The homogeneous degree-`h` part of `P ∈ R[T][U]` evaluated at `(T = 1, U = Y₁)`
as a univariate polynomial in `R[Y₁]`: `∑ s ∈ range (h + 1), a_{h - s, s} Y₁^s`. -/
def homSlice (P : R[X][X]) (h : ℕ) : R[X] :=
  ∑ s ∈ range (h + 1), Polynomial.C (biCoeff P (h - s) s) * Polynomial.X ^ s

theorem homSlice_coeff (P : R[X][X]) (h s : ℕ) :
    (homSlice P h).coeff s = if s ≤ h then biCoeff P (h - s) s else 0 := by
  unfold homSlice
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hs : s ≤ h
  · rw [ite_eq_left hs, Finset.sum_eq_single s]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbh : b ≤ h := by have := Finset.mem_range.mp hb; omega
    have hne : s ≠ b := by omega
    simp [hne]

theorem homSlice_eq_zero_iff (P : R[X][X]) (h : ℕ) :
    homSlice P h = 0 ↔ ∀ r s, r + s = h → biCoeff P r s = 0 := by
  constructor
  · intro h0 r s hrs
    have hc := congrArg (fun p : R[X] => p.coeff s) h0
    rw [homSlice_coeff, Polynomial.coeff_zero, ite_eq_left (by omega)] at hc
    simpa [show h - s = r by omega] using hc
  · intro hall
    ext s
    rw [homSlice_coeff, Polynomial.coeff_zero]
    split_ifs with hs
    · exact hall (h - s) s (by omega)
    · rfl

theorem biMultGe_iff_homSlice (m : ℕ) (P : R[X][X]) :
    BiMultGe m P ↔ ∀ h < m, homSlice P h = 0 := by
  constructor
  · intro hP h hm
    rw [homSlice_eq_zero_iff]
    intro r s hrs
    exact hP r s (by omega)
  · intro hall r s hrs
    exact (homSlice_eq_zero_iff P (r + s)).mp (hall (r + s) hrs) r s rfl

/-- First-order `(T, E)`-contact of order `k` for `f = A(T, U) Y₁ + B(T, U)` under the
first-order jet substitution `U = T * (Y₁ + E)`:
- For every `h < k`, the `T^h E^0` coefficient `A_h(Y₁) * Y₁ + B_h(Y₁)` vanishes in `R[Y₁]`.
- For every `h + 1 < k`, the `T^h E^1` coefficient `A_h'(Y₁) * Y₁ + B_h'(Y₁)` vanishes in `R[Y₁]`. -/
structure FirstOrderContact (A B : R[X][X]) (k : ℕ) : Prop where
  slice0 : ∀ h < k, homSlice A h * Polynomial.X + homSlice B h = 0
  slice1 : ∀ h, h + 1 < k →
    (homSlice A h).derivative * Polynomial.X + (homSlice B h).derivative = 0

/-- **Char-free vanishing of every degree `h < k - 1`**: differentiating the `E^0` identity
`A_h * Y₁ + B_h = 0` and subtracting the `E^1` identity `A_h' * Y₁ + B_h' = 0` yields
`A_h = 0` and `B_h = 0` with ZERO division and ZERO characteristic restriction! -/
theorem homSlice_eq_zero_of_contact {A B : R[X][X]} {k : ℕ}
    (hc : FirstOrderContact A B k) {h : ℕ} (hh : h + 1 < k) :
    homSlice A h = 0 ∧ homSlice B h = 0 := by
  have h0 := hc.slice0 h (by omega)
  have h1 := hc.slice1 h hh
  have hd : (homSlice A h * Polynomial.X + homSlice B h).derivative = 0 := by
    rw [h0, Polynomial.derivative_zero]
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one] at hd
  have hA : homSlice A h = 0 := by
    calc homSlice A h
        = ((homSlice A h).derivative * Polynomial.X + homSlice A h + (homSlice B h).derivative) -
          ((homSlice A h).derivative * Polynomial.X + (homSlice B h).derivative) := by ring
      _ = 0 - 0 := by rw [hd, h1]
      _ = 0 := sub_self 0
  have hB : homSlice B h = 0 := by
    rw [hA, zero_mul, zero_add] at h0
    exact h0
  exact ⟨hA, hB⟩

/-- First-order contact of order `k` forces `BiMultGe (k - 1) A` and `BiMultGe (k - 1) B`. -/
theorem biMult_of_contact {A B : R[X][X]} {k : ℕ} (hc : FirstOrderContact A B k) :
    BiMultGe (k - 1) A ∧ BiMultGe (k - 1) B := by
  rw [biMultGe_iff_homSlice, biMultGe_iff_homSlice]
  refine ⟨fun h hh => (homSlice_eq_zero_of_contact hc (by omega)).1,
          fun h hh => (homSlice_eq_zero_of_contact hc (by omega)).2⟩

/-- At `k = 1`, contact forces both `a_{0,0} = 0` and `b_{0,0} = 0`, i.e., `BiMultGe 1` for both. -/
theorem biMult_one_of_contact {A B : R[X][X]} (hc : FirstOrderContact A B 1) :
    BiMultGe 1 A ∧ BiMultGe 1 B := by
  have h0 := hc.slice0 0 (by omega)
  have hb0 : biCoeff B 0 0 = 0 := by
    have c0 := congrArg (fun p : R[X] => p.coeff 0) h0
    simp [homSlice_coeff] at c0
    exact c0
  have ha0 : biCoeff A 0 0 = 0 := by
    have c1 := congrArg (fun p : R[X] => p.coeff 1) h0
    simp [homSlice_coeff] at c1
    exact c1
  constructor
  · intro r s hrs
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr; subst hs; exact ha0
  · intro r s hrs
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr; subst hs; exact hb0

/-- Coefficient identity at the tight homogeneous slice `h = k - 1`:
`b_{k - 1, 0} = 0`, `a_{0, k - 1} = 0`, and for `0 ≤ s ≤ k - 2`,
`a_{k - 1 - s, s} + b_{k - 2 - s, s + 1} = 0`. -/
theorem tight_slice_coeffs {A B : R[X][X]} {k : ℕ} (hk : 1 ≤ k)
    (hc : FirstOrderContact A B k) :
    biCoeff B (k - 1) 0 = 0 ∧
    biCoeff A 0 (k - 1) = 0 ∧
    (∀ s, s + 1 ≤ k - 1 → biCoeff A (k - 1 - s) s + biCoeff B (k - 1 - (s + 1)) (s + 1) = 0) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h0 := hc.slice0 k' (Nat.lt_succ_self k')
  simp only [Nat.succ_sub_one]
  refine ⟨?_, ?_, ?_⟩
  · have c0 := congrArg (fun p : R[X] => p.coeff 0) h0
    simp [homSlice_coeff] at c0
    exact c0
  · have ck := congrArg (fun p : R[X] => p.coeff (k' + 1)) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X,
        homSlice_coeff, homSlice_coeff, ite_eq_left le_rfl, ite_eq_right (by omega), add_zero] at ck
    simpa [Nat.sub_self] using ck
  · intro s hs
    have cs := congrArg (fun p : R[X] => p.coeff (s + 1)) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X,
        homSlice_coeff, homSlice_coeff, ite_eq_left (by omega), ite_eq_left hs] at cs
    exact cs

/-- **The `T^{k - d_B} ∣ A_{k-1}` Divisibility Theorem (Char-free!)**:
If `B` has `U`-degree `≤ d_B` (`∀ s > d_B, B.coeff s = 0`) and `(A, B)` has first-order
contact of order `k ≥ 1`, then EVERY coefficient `a_{k - 1 - s, s}` with `d_B ≤ s ≤ k - 1`
vanishes identically! -/
theorem tight_a_coeff_eq_zero_of_ge_degB {A B : R[X][X]} {k dB : ℕ} (hk : 1 ≤ k)
    (hc : FirstOrderContact A B k) (hBdeg : ∀ s, dB < s → B.coeff s = 0) :
    ∀ s, dB ≤ s → s ≤ k - 1 → biCoeff A (k - 1 - s) s = 0 := by
  intro s hs1 hs2
  obtain ⟨_, haTop, hpair⟩ := tight_slice_coeffs hk hc
  by_cases htop : s = k - 1
  · subst htop
    simpa [Nat.sub_self] using haTop
  · have hsum := hpair s (by omega)
    have hb0 : biCoeff B (k - 1 - (s + 1)) (s + 1) = 0 := by
      unfold biCoeff
      rw [hBdeg (s + 1) (by omega), Polynomial.coeff_zero]
    rw [hb0, add_zero] at hsum
    exact hsum

/-- **Forced Slack Theorem when `deg_U(B) = 0`**:
If `deg_U(B) = 0` and `(A, B)` has first-order contact of order `k ≥ 1`, then
`BiMultGe k A` AND `BiMultGe k B` (no tight node can exist!). -/
theorem forced_slack_of_degB_zero {A B : R[X][X]} {k : ℕ} (hk : 1 ≤ k)
    (hc : FirstOrderContact A B k) (hBdeg : ∀ s, 0 < s → B.coeff s = 0) :
    BiMultGe k A ∧ BiMultGe k B := by
  obtain ⟨hA, hB⟩ := biMult_of_contact hc
  obtain ⟨hb0, _, _⟩ := tight_slice_coeffs hk hc
  have hAtight := tight_a_coeff_eq_zero_of_ge_degB hk hc hBdeg
  constructor
  · intro r s hrs
    by_cases hlt : r + s < k - 1
    · exact hA r s hlt
    · have h1 := hAtight s (Nat.zero_le s) (by omega)
      simpa [show k - 1 - s = r by omega] using h1
  · intro r s hrs
    by_cases hlt : r + s < k - 1
    · exact hB r s hlt
    · cases s with
      | zero => simpa [show r = k - 1 by omega] using hb0
      | succ s' =>
        unfold biCoeff
        rw [hBdeg (s' + 1) (Nat.succ_pos s'), Polynomial.coeff_zero]

/-- **Complement vanishing on `B` from `T^{t_A} ∣ A_{k-1}`**:
If `a_{k - 1 - s, s} = 0` for all `s ≤ k - 1` with `k - 1 < s + t_A`, then
`b_{k - 1, 0} = 0` AND `b_{k - 1 - s, s} = 0` for every `s ≤ k - 1` with `k < s + t_A`. -/
theorem tight_b_coeff_eq_zero_of_a_div {A B : R[X][X]} {k tA : ℕ} (hk : 1 ≤ k)
    (hc : FirstOrderContact A B k)
    (hAdiv : ∀ s, k - 1 < s + tA → s ≤ k - 1 → biCoeff A (k - 1 - s) s = 0) :
    biCoeff B (k - 1) 0 = 0 ∧
    ∀ s, k < s + tA → s ≤ k - 1 → biCoeff B (k - 1 - s) s = 0 := by
  obtain ⟨hb0, _, hpair⟩ := tight_slice_coeffs hk hc
  refine ⟨hb0, fun s hs1 hs2 => ?_⟩
  cases s with
  | zero => exact hb0
  | succ s' =>
    have hsum := hpair s' (by omega)
    have ha0 : biCoeff A (k - 1 - s') s' = 0 := hAdiv s' (by omega) (by omega)
    rw [ha0, zero_add] at hsum
    exact hsum

/-- **The Syzygy Bi-Multiplicity Theorem (Universal for EVERY `k ≥ 1`, tight OR slack!)**:
For `C(T, U) := T * B(T, U) + U * A(T, U)` (in `R[T][U]`, i.e., `C Polynomial.X * B + Polynomial.X * A`),
first-order contact of order `k ≥ 1` unconditionally forces `BiMultGe (k + 1) C`! -/
theorem syzygy_biMult_ge_succ {A B : R[X][X]} {k : ℕ} (hk : 1 ≤ k)
    (hc : FirstOrderContact A B k) :
    BiMultGe (k + 1) (Polynomial.C Polynomial.X * B + Polynomial.X * A) := by
  obtain ⟨hA, hB⟩ := biMult_of_contact hc
  obtain ⟨hb0, haTop, hpair⟩ := tight_slice_coeffs hk hc
  intro r s hrs
  unfold biCoeff
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_add]
  cases s with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_zero, add_zero]
    cases r with
    | zero => exact Polynomial.coeff_X_mul_zero _
    | succ r' =>
      rw [Polynomial.coeff_X_mul]
      by_cases hlt : r' < k - 1
      · exact hB r' 0 (by omega)
      · have : r' = k - 1 := by omega
        subst this; exact hb0
  | succ s' =>
    rw [Polynomial.coeff_X_mul]
    cases r with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_add]
      by_cases hlt : s' < k - 1
      · exact hA 0 s' (by omega)
      · have : s' = k - 1 := by omega
        subst this; exact haTop
    | succ r' =>
      rw [Polynomial.coeff_X_mul]
      by_cases hlt : r' + (s' + 1) < k - 1
      · have h1 : biCoeff B r' (s' + 1) = 0 := hB r' (s' + 1) hlt
        have h2 : biCoeff A (r' + 1) s' = 0 := hA (r' + 1) s' (by omega)
        change biCoeff B r' (s' + 1) + biCoeff A (r' + 1) s' = 0
        rw [h1, h2, add_zero]
      · have hsum := hpair s' (by omega)
        change biCoeff B r' (s' + 1) + biCoeff A (r' + 1) s' = 0
        have hr1 : k - 1 - s' = r' + 1 := by omega
        have hr2 : k - 1 - (s' + 1) = r' := by omega
        rw [hr1, hr2] at hsum
        rw [add_comm]
        exact hsum

/-- Convert `BiMultGe m P` into `T`-divisibility of each `U^s` coefficient `P.coeff s`:
`X ^ (m - s) ∣ P.coeff s` for every `s`. -/
theorem pow_dvd_coeff_of_biMultGe {m : ℕ} {P : R[X][X]} (hP : BiMultGe m P) (s : ℕ) :
    (Polynomial.X : R[X]) ^ (m - s) ∣ P.coeff s := by
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  exact hP r s (by omega)

/-- Convert `BiMultGe m P` plus top-slice divisibility (`biCoeff P (m - s) s = 0` for
`m < s + tP` and `s ≤ m`) into exact `T`-divisibility of `P.coeff s`. -/
theorem pow_dvd_coeff_of_biMultGe_div {m tP : ℕ} {P : R[X][X]}
    (hP : BiMultGe m P)
    (hdiv : ∀ s, m < s + tP → s ≤ m → biCoeff P (m - s) s = 0) (s : ℕ) :
    (Polynomial.X : R[X]) ^ (if m < s + tP ∧ s ≤ m then m + 1 - s else m - s) ∣ P.coeff s := by
  rw [Polynomial.X_pow_dvd_iff]
  intro r hr
  split_ifs at hr with hs
  · by_cases hlt : r + s < m
    · exact hP r s hlt
    · have : r = m - s := by omega
      subst this
      exact hdiv s hs.1 hs.2
  · exact hP r s (by omega)

end LocalContact

/-! ## Section 3: Exact Sylvester, Syzygy Resultant, and Reduced Discriminant identities -/

section SylvesterIdentities

variable {S : Type*} [CommRing S]

/-- Formal `(dA + dB) × (dA + dB)` Sylvester matrix of `(A, B)` over any commutative ring `S`:
- Columns `0 .. dA - 1` hold `U^c * B(U)`,
- Columns `dA .. dA + dB - 1` hold `U^c' * A(U)`. -/
def sylvMat (dA dB : ℕ) (A B : S[X]) : Matrix (Fin (dA + dB)) (Fin (dA + dB)) S :=
  Matrix.of fun r c =>
    if c.val < dA then
      if c.val ≤ r.val then B.coeff (r.val - c.val) else 0
    else
      let c' := c.val - dA
      if c' ≤ r.val then A.coeff (r.val - c') else 0

/-- Cofactor expansion along the last row `Fin.last n` when every entry of the last row
except the bottom-right corner vanishes. -/
private theorem det_eq_last_mul_submatrix {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) S)
    (hrow : ∀ c : Fin (n + 1), c ≠ Fin.last n → M (Fin.last n) c = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : S) ^ ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : M.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        M.submatrix Fin.castSucc Fin.castSucc := by
      ext r c
      simp [Fin.succAbove_last]
    rw [hsign, one_mul, hsub]
  · intro c _ hne
    rw [hrow c hne, mul_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Increasing the formal degree `dB` by `1` when `B` has degree `≤ dB` and `A` has degree `≤ dA`
multiplies `det (sylvMat dA dB A B)` by `A.coeff dA`. -/
theorem det_sylvMat_succ_right (dA dB : ℕ) (A B : S[X])
    (hA : ∀ j, dA < j → A.coeff j = 0) (hB : ∀ j, dB < j → B.coeff j = 0) :
    (sylvMat dA (dB + 1) A B).det = A.coeff dA * (sylvMat dA dB A B).det := by
  let M := sylvMat dA (dB + 1) A B
  have hrow : ∀ c : Fin (dA + dB + 1), c ≠ Fin.last (dA + dB) → M (Fin.last (dA + dB)) c = 0 := by
    intro c hne
    have hclt : c.val < dA + dB := by
      have hle := c.isLt
      have hne' : c.val ≠ dA + dB := fun h => hne (Fin.ext h)
      omega
    simp only [M, sylvMat, Matrix.of_apply, Fin.val_last]
    split_ifs with h1 h2 h3
    · exact hB _ (by omega)
    · rfl
    · exact hA _ (by omega)
    · rfl
  have hdet := det_eq_last_mul_submatrix M hrow
  have hlast : M (Fin.last (dA + dB)) (Fin.last (dA + dB)) = A.coeff dA := by
    simp [M, sylvMat, Fin.last]
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = sylvMat dA dB A B := by
    ext r c
    simp only [Matrix.submatrix_apply, M, sylvMat, Matrix.of_apply, Fin.val_castSucc]
  simpa [M, hlast, hsub] using hdet

/-- Padding `B` from formal degree `dB` to any `dC ≥ dB` multiplies `det (sylvMat dA dB A B)`
by `(A.coeff dA) ^ (dC - dB)`. -/
theorem det_sylvMat_pad_right (dA dB dC : ℕ) (hdBC : dB ≤ dC) (A B : S[X])
    (hA : ∀ j, dA < j → A.coeff j = 0) (hB : ∀ j, dB < j → B.coeff j = 0) :
    (sylvMat dA dC A B).det = (A.coeff dA) ^ (dC - dB) * (sylvMat dA dB A B).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdBC
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show dB + (k + 1) = (dB + k) + 1 by omega]
    rw [det_sylvMat_succ_right dA (dB + k) A B hA (fun j hj => hB j (by omega))]
    rw [ih (by omega)]
    have hsub1 : dB + k + 1 - dB = (dB + k - dB) + 1 := by omega
    rw [hsub1, pow_succ]
    ring

/-- Scaling `B` by a constant `a : S` scales the first `dA` columns of `sylvMat dA dB A B`,
multiplying its determinant by `a ^ dA`. -/
theorem det_sylvMat_C_mul_right (dA dB : ℕ) (A B : S[X]) (a : S) :
    (sylvMat dA dB A (Polynomial.C a * B)).det = a ^ dA * (sylvMat dA dB A B).det := by
  let w : Fin (dA + dB) → S := fun c => if c.val < dA then a else 1
  have hcol : sylvMat dA dB A (Polynomial.C a * B) =
      (sylvMat dA dB A B) * Matrix.diagonal w := by
    ext r c
    simp only [Matrix.mul_diagonal, sylvMat, Matrix.of_apply, w]
    split_ifs with h1 h2
    · rw [Polynomial.coeff_C_mul, mul_comm]
    · simp
    · simp
    · simp
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : ∏ c : Fin (dA + dB), w c = a ^ dA := by
    dsimp only [w]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : (Finset.univ.filter fun c : Fin (dA + dB) => c.val < dA).card = dA := by
      have hbij : (Finset.univ.filter fun c : Fin (dA + dB) => c.val < dA) =
          Finset.univ.image (Fin.castAdd dB) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hc
          exact ⟨⟨c.val, hc⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact x.isLt
      rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective dA dB),
          Finset.card_univ, Fintype.card_fin]
    rw [hcard]
  rw [hprod, mul_comm]

/-- Adding `Q * A` to `B` leaves `det (sylvMat dA dC A B)` UNCHANGED whenever `Q` has degree
`≤ dQ` with `dA + dQ ≤ dC` (over ANY commutative ring `S`!). -/
theorem det_sylvMat_add_mul_left (dA dC dQ : ℕ) (hd : dA + dQ ≤ dC) (A B Q : S[X])
    (hQ : ∀ j, dQ < j → Q.coeff j = 0) :
    (sylvMat dA dC A (B + Q * A)).det = (sylvMat dA dC A B).det := by
  let U : Matrix (Fin (dA + dC)) (Fin (dA + dC)) S :=
    Matrix.of fun i j =>
      if i = j then 1
      else if j.val < dA ∧ dA ≤ i.val ∧ j.val ≤ i.val - dA then
        Q.coeff ((i.val - dA) - j.val)
      else 0
  have hU_tri : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp only [U, Matrix.of_apply, ite_eq_right hne]
    rw [ite_eq_right]
    intro ⟨hj, hi, _⟩
    omega
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  have hmul : sylvMat dA dC A (B + Q * A) = (sylvMat dA dC A B) * U := by
    ext r j
    rw [Matrix.mul_apply]
    by_cases hj : j.val < dA
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hself : sylvMat dA dC A B r j * U j j = sylvMat dA dC A B r j := by
        simp [U]
      rw [hself]
      let emb : Fin (dQ + 1) ↪ Fin (dA + dC) :=
        ⟨fun k => ⟨dA + j.val + k.val, by have := k.isLt; omega⟩,
         fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hemb (k : Fin (dQ + 1)) : (emb k).val = dA + j.val + k.val := rfl
      have hsub : (Finset.univ.map emb) ⊆ Finset.univ.erase j := by
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hv : (emb k).val = j.val := congrArg Fin.val heq
        rw [hemb] at hv
        omega
      have hzero_out : ∀ i ∈ Finset.univ.erase j, i ∉ Finset.univ.map emb →
          sylvMat dA dC A B r i * U i j = 0 := by
        intro i hi hnot
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [U, Matrix.of_apply, ite_eq_right hne]
        split_ifs with hcond
        · have hkgt : dQ < (i.val - dA) - j.val := by
            by_contra hle
            apply hnot
            refine Finset.mem_map.mpr ⟨⟨(i.val - dA) - j.val, by omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            rw [hemb]
            dsimp
            omega
          rw [hQ _ hkgt, mul_zero]
        · rw [mul_zero]
      rw [← Finset.sum_subset hsub hzero_out, Finset.sum_map]
      have hterm : ∀ k : Fin (dQ + 1),
          sylvMat dA dC A B r (emb k) * U (emb k) j =
          (if j.val + k.val ≤ r.val then A.coeff (r.val - (j.val + k.val)) else 0) * Q.coeff k.val := by
        intro k
        have hkval := hemb k
        have hne : emb k ≠ j := fun h => by
          have hv : (emb k).val = j.val := congrArg Fin.val h
          omega
        have h1 : ¬ (emb k).val < dA := by omega
        have h2 : (emb k).val - dA = j.val + k.val := by omega
        have h3 : j.val + k.val - j.val = k.val := by omega
        have hcond : j.val < dA ∧ dA ≤ (emb k).val ∧ j.val ≤ j.val + k.val := by omega
        simp only [sylvMat, U, Matrix.of_apply, ite_eq_right h1, ite_eq_right hne, h2,
          ite_eq_left hcond, h3]
      simp_rw [hterm]
      simp only [sylvMat, Matrix.of_apply, ite_eq_left hj]
      by_cases hjr : j.val ≤ r.val
      · rw [ite_eq_left hjr, ite_eq_left hjr, Polynomial.coeff_add]
        congr 1
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun k m => Q.coeff k * A.coeff m)]
        rw [Fin.sum_univ_eq_sum_range
          (fun k => (if j.val + k ≤ r.val then A.coeff (r.val - (j.val + k)) else 0) * Q.coeff k)]
        let M := max (r.val - j.val) dQ + 1
        have hL : ∑ k ∈ range (r.val - j.val + 1), Q.coeff k * A.coeff (r.val - j.val - k) =
            ∑ k ∈ range M, if k ≤ r.val - j.val then Q.coeff k * A.coeff (r.val - j.val - k) else 0 := by
          rw [← Finset.sum_subset (Finset.range_mono (show r.val - j.val + 1 ≤ M by omega))]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hle : k ≤ r.val - j.val := by have := Finset.mem_range.mp hk; omega
            rw [ite_eq_left hle]
          · intro k _ hnot
            have hgt : ¬ k ≤ r.val - j.val := fun h => hnot (Finset.mem_range.mpr (by omega))
            rw [ite_eq_right hgt]
        have hR : ∑ k ∈ range (dQ + 1),
            (if j.val + k ≤ r.val then A.coeff (r.val - (j.val + k)) else 0) * Q.coeff k =
            ∑ k ∈ range M, if k ≤ r.val - j.val then Q.coeff k * A.coeff (r.val - j.val - k) else 0 := by
          rw [← Finset.sum_subset (Finset.range_mono (show dQ + 1 ≤ M by omega))]
          · refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hkj : k ≤ r.val - j.val
            · rw [ite_eq_left (by omega), ite_eq_left hkj, mul_comm,
                  show r.val - (j.val + k) = r.val - j.val - k by omega]
            · rw [ite_eq_right (by omega), ite_eq_right hkj, zero_mul]
          · intro k _ hnot
            have hkgt : dQ < k := by
              have : ¬ k < dQ + 1 := fun h => hnot (Finset.mem_range.mpr h)
              omega
            split_ifs <;> simp [hQ k hkgt]
        rw [hL, hR]
      · rw [ite_eq_right hjr, ite_eq_right hjr, zero_add]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [ite_eq_right (by omega), zero_mul]
    · rw [Finset.sum_eq_single j]
      · simp [U, sylvMat, hj]
      · intro i _ hne
        have : U i j = 0 := by simp [U, hne, hj]
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
  rw [hmul, Matrix.det_mul, hU_det, mul_one]

/-- **The Exact Syzygy Resultant Matrix Identity (Char-free over ANY commutative ring `R`!)**:
For `P, Q, B ∈ R[T][U]` with `A = P * Q`, `deg_U(P) ≤ dP`, `deg_U(Q) ≤ dQ`, `deg_U(B) ≤ dB`,
`dC ≥ max (dP + dQ + 1) dB`, and `C = T * B + U * A`:
`det (sylvMat dP dC P C) = (P.coeff dP) ^ (dC - dB) * T ^ dP * det (sylvMat dP dB P B)`! -/
theorem det_sylvMat_syzygy {R : Type*} [CommRing R]
    (dP dQ dB dC : ℕ) (hdC1 : dP + dQ + 1 ≤ dC) (hdC2 : dB ≤ dC)
    (P Q B : R[X][X])
    (hP : ∀ j, dP < j → P.coeff j = 0)
    (hQ : ∀ j, dQ < j → Q.coeff j = 0)
    (hB : ∀ j, dB < j → B.coeff j = 0) :
    (sylvMat dP dC P (Polynomial.C Polynomial.X * B + Polynomial.X * (P * Q))).det =
      (P.coeff dP) ^ (dC - dB) * Polynomial.X ^ dP * (sylvMat dP dB P B).det := by
  have hrew : Polynomial.C Polynomial.X * B + Polynomial.X * (P * Q) =
      Polynomial.C Polynomial.X * B + (Polynomial.X * Q) * P := by ring
  have hXQ : ∀ j, dQ + 1 < j → (Polynomial.X * Q).coeff j = 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      rw [Polynomial.coeff_X_mul]
      exact hQ j' (by omega)
  have hTB : ∀ j, dB < j → (Polynomial.C Polynomial.X * B).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_C_mul, hB j hj, mul_zero]
  rw [hrew]
  rw [det_sylvMat_add_mul_left dP dC (dQ + 1) (by omega) P (Polynomial.C Polynomial.X * B)
        (Polynomial.X * Q) hXQ]
  rw [det_sylvMat_pad_right dP dB dC hdC2 P (Polynomial.C Polynomial.X * B) hP hTB]
  rw [det_sylvMat_C_mul_right dP dB P B Polynomial.X]
  ring

/-- The `(2 d - 2) × (2 d - 2)` reduced discriminant matrix `M_disc(P)` for `d ≥ 2`:
obtained from `sylvMat d (d - 1) P P.derivative` by replacing column `d - 1` (`U^{d-1} P'`) with
`U^{d-1} P' - d * U^{d-2} P` and deleting the last row and last column (whose unique nonzero
entry is `P.coeff d`). `det_sylvMat_deriv_eq_lc_mul_reducedDisc` shows that `P.coeff d` times its
determinant is `det (sylvMat d (d - 1) P P.derivative)`, with no division by `lc(P)`. The
identification of this determinant with `± Disc_U(P)` is intended but not formalized. -/
def reducedDiscMat (d : ℕ) (_hd : 2 ≤ d) (P : S[X]) :
    Matrix (Fin (2 * d - 2)) (Fin (2 * d - 2)) S :=
  Matrix.of fun r c =>
    if c.val < d - 1 then
      if c.val ≤ r.val then P.derivative.coeff (r.val - c.val) else 0
    else if c.val = d - 1 then
      if d - 2 ≤ r.val then
        (((r.val - (d - 2) : ℕ) : S) - (d : S)) * P.coeff (r.val - (d - 2))
      else 0
    else
      let c' := c.val - d
      if c' ≤ r.val then P.coeff (r.val - c') else 0

/-- **Exact Reduced Discriminant Matrix Identity (Char-free over ANY commutative ring `S`!)**:
For ANY `P ∈ S[X]` of degree `≤ d` (`d ≥ 2`):
`det (sylvMat d (d - 1) P P.derivative) = P.coeff d * det (reducedDiscMat d hd P)`! -/
theorem det_sylvMat_deriv_eq_lc_mul_reducedDisc (d : ℕ) (hd : 2 ≤ d) (P : S[X])
    (hP : ∀ j, d < j → P.coeff j = 0) :
    (sylvMat d (d - 1) P P.derivative).det = P.coeff d * (reducedDiscMat d hd P).det := by
  have hdim : d + (d - 1) = (2 * d - 2) + 1 := by omega
  let e : Fin (d + (d - 1)) ≃ Fin ((2 * d - 2) + 1) := finCongr hdim
  let M : Matrix (Fin ((2 * d - 2) + 1)) (Fin ((2 * d - 2) + 1)) S :=
    (sylvMat d (d - 1) P P.derivative).submatrix e.symm e.symm
  have hMdet : (sylvMat d (d - 1) P P.derivative).det = M.det :=
    (Matrix.det_reindex_self e (sylvMat d (d - 1) P P.derivative)).symm
  let c0 : Fin ((2 * d - 2) + 1) := ⟨d - 1, by omega⟩
  let cLast : Fin ((2 * d - 2) + 1) := Fin.last (2 * d - 2)
  have hne_c : c0 ≠ cLast := by
    intro h; have := congrArg Fin.val h; dsimp [c0, cLast, Fin.last] at this; omega
  let M' : Matrix (Fin ((2 * d - 2) + 1)) (Fin ((2 * d - 2) + 1)) S :=
    M.updateCol c0 (fun r => M r c0 + (-(d : S)) • M r cLast)
  have hdet_eq : M.det = M'.det :=
    (Matrix.det_updateCol_add_smul_self M hne_c (-(d : S))).symm
  have hrow : ∀ c : Fin ((2 * d - 2) + 1), c ≠ cLast → M' cLast c = 0 := by
    intro c hne
    by_cases hc : c = c0
    · subst hc
      simp only [M', Matrix.updateCol_self, M, Matrix.submatrix_apply, sylvMat,
        Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, c0, cLast,
        Fin.val_last, smul_eq_mul]
      have h1 : d - 1 < d := by omega
      have h2 : d - 1 ≤ 2 * d - 2 := by omega
      have h3 : ¬ 2 * d - 2 < d := by omega
      have h4 : 2 * d - 2 - d ≤ 2 * d - 2 := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, Polynomial.coeff_derivative]
      have hidx1 : 2 * d - 2 - (d - 1) + 1 = d := by omega
      have hidx2 : 2 * d - 2 - (2 * d - 2 - d) = d := by omega
      have hcast1 : ((2 * d - 2 - (d - 1) : ℕ) : S) + 1 = (d : S) := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : S)) hidx1
      rw [hidx1, hidx2, ← hcast1]
      ring
    · simp only [M', Matrix.updateCol_ne hc, M, Matrix.submatrix_apply, sylvMat,
        Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, cLast, Fin.val_last]
      have hclt : c.val < 2 * d - 2 := by
        have := c.isLt
        have hne' : c.val ≠ 2 * d - 2 := fun h => hne (Fin.ext h)
        omega
      have hcne : c.val ≠ d - 1 := fun h => hc (Fin.ext h)
      split_ifs with h1 h2 h3
      · rw [Polynomial.coeff_derivative, hP _ (by omega), zero_mul]
      · rfl
      · exact hP _ (by omega)
      · rfl
  have hlast : M' cLast cLast = P.coeff d := by
    simp only [M', Matrix.updateCol_ne hne_c.symm, M, Matrix.submatrix_apply, sylvMat,
      Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, cLast, Fin.val_last]
    have h1 : ¬ 2 * d - 2 < d := by omega
    have h2 : 2 * d - 2 - d ≤ 2 * d - 2 := by omega
    have h3 : 2 * d - 2 - (2 * d - 2 - d) = d := by omega
    simp [h1, h2, h3]
  have hsub : M'.submatrix Fin.castSucc Fin.castSucc = reducedDiscMat d hd P := by
    ext r c
    simp only [Matrix.submatrix_apply, reducedDiscMat, Matrix.of_apply]
    by_cases hc1 : c.val < d - 1
    · have hne' : c.castSucc ≠ c0 := fun h => by
        have := congrArg Fin.val h; simp [c0] at this; omega
      simp only [M', Matrix.updateCol_ne hne', M, Matrix.submatrix_apply, sylvMat,
        Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
        ite_eq_left hc1, ite_eq_left (by omega : c.val < d)]
    · by_cases hc2 : c.val = d - 1
      · have heq' : c.castSucc = c0 := Fin.ext (by simp [c0, hc2])
        simp only [M', heq', Matrix.updateCol_self, M, Matrix.submatrix_apply, sylvMat,
          Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
          c0, cLast, Fin.val_last, ite_eq_right hc1, ite_eq_left hc2, smul_eq_mul]
        have h1 : d - 1 < d := by omega
        have h2 : ¬ 2 * d - 2 < d := by omega
        have h3 : 2 * d - 2 - d = d - 2 := by omega
        rw [ite_eq_left h1, ite_eq_right h2, h3]
        by_cases hr1 : d - 2 ≤ r.val
        · rw [ite_eq_left hr1, ite_eq_left hr1]
          by_cases hr2 : d - 1 ≤ r.val
          · rw [ite_eq_left hr2, Polynomial.coeff_derivative]
            have heq_idx : r.val - (d - 1) + 1 = r.val - (d - 2) := by omega
            have hcast2 : ((r.val - (d - 1) : ℕ) : S) + 1 = ((r.val - (d - 2) : ℕ) : S) := by
              simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : S)) heq_idx
            rw [heq_idx, ← hcast2]
            ring
          · rw [ite_eq_right hr2]
            have hr_eq : r.val - (d - 2) = 0 := by omega
            rw [hr_eq]
            simp
        · rw [ite_eq_right hr1, ite_eq_right hr1, ite_eq_right (by omega)]
          simp
      · have hne' : c.castSucc ≠ c0 := fun h => by
          have := congrArg Fin.val h; simp [c0] at this; omega
        have hcgt : ¬ c.val < d := by omega
        simp only [M', Matrix.updateCol_ne hne', M, Matrix.submatrix_apply, sylvMat,
          Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc,
          ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hcgt]
  rw [hMdet, hdet_eq, det_eq_last_mul_submatrix M' hrow, hlast, hsub]

end SylvesterIdentities

/-! ## Section 4: Linear-factor identity-site bound -/

section LinearFactorSites

/-- If a linear-in-`Y₀` factor `c(X) Y₀ + g₀(X)` (with `deg c ≤ d_c`, `deg g₀ ≤ d + d_c`)
is nonzero when evaluated on a witnessing codeword `q(X)` (`deg q ≤ d`, agreeing with
`u₀ + z u₁` on `A` of size `≥ t`), then its identity-site set `S_M` (sites where
`c(x) (u₀(x) + z u₁(x)) + g₀(x) = 0`) has cardinality at most `(n - t) + (d + d_c)`. -/
theorem linear_factor_site_card_le {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (dom : I ↪ F) (u₀ u₁ : I → F) (z : F) (q c g₀ : F[X])
    (S_M A : Finset I) {t d dc : ℕ}
    (hPne : c * q + g₀ ≠ 0)
    (hqdeg : q.natDegree ≤ d) (hcdeg : c.natDegree ≤ dc) (hgdeg : g₀.natDegree ≤ d + dc)
    (ht : t ≤ A.card)
    (hA : ∀ x ∈ A, q.eval (dom x) = u₀ x + z * u₁ x)
    (hSM : ∀ x ∈ S_M, c.eval (dom x) * (u₀ x + z * u₁ x) + g₀.eval (dom x) = 0) :
    S_M.card ≤ (Fintype.card I - t) + (d + dc) := by
  classical
  let P : F[X] := c * q + g₀
  have hPdeg : P.natDegree ≤ d + dc := by
    calc P.natDegree ≤ max (c * q).natDegree g₀.natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ d + dc := max_le ((Polynomial.natDegree_mul_le).trans (by omega)) hgdeg
  have hroot : ∀ x ∈ S_M ∩ A, dom x ∈ P.roots := by
    intro x hx
    obtain ⟨hxM, hxA⟩ := Finset.mem_inter.mp hx
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hA x hxA]
    exact hSM x hxM
  have hinter : (S_M ∩ A).card ≤ d + dc := by
    have hsub : ((S_M ∩ A).image dom).val ⊆ P.roots := by
      intro y hy
      rw [Finset.mem_val] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hroot x hx
    have hcard_img : (S_M ∩ A).card = ((S_M ∩ A).image dom).card :=
      (Finset.card_image_of_injective _ dom.injective).symm
    calc (S_M ∩ A).card = ((S_M ∩ A).image dom).card := hcard_img
      _ ≤ P.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ d + dc := hPdeg
  have hsdiff : (S_M \ A).card ≤ Fintype.card I - t := by
    have hsub : S_M \ A ⊆ Finset.univ \ A := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
    have hcard : (Finset.univ \ A).card = Fintype.card I - A.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    calc (S_M \ A).card ≤ (Finset.univ \ A).card := Finset.card_le_card hsub
      _ = Fintype.card I - A.card := hcard
      _ ≤ Fintype.card I - t := Nat.sub_le_sub_left ht _
  have hpart : S_M.card = (S_M \ A).card + (S_M ∩ A).card := (Finset.card_sdiff_add_card_inter S_M A).symm
  omega

end LinearFactorSites

end

#print axioms dvd_det_of_potentials
#print axioms homSlice_eq_zero_of_contact
#print axioms tight_a_coeff_eq_zero_of_ge_degB
#print axioms forced_slack_of_degB_zero
#print axioms tight_b_coeff_eq_zero_of_a_div
#print axioms syzygy_biMult_ge_succ
#print axioms det_sylvMat_syzygy
#print axioms det_sylvMat_deriv_eq_lc_mul_reducedDisc
#print axioms linear_factor_site_card_le

end ArkLib.ProximityGap.Frontier.PivotHalfDrdosAlgebra
