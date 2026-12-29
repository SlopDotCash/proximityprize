/-
Copyright (c) 2026 Jarett Dunn (@staccoverflow). All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
Authors: Jarett Dunn (@staccoverflow)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1InTreeBridgeGen

/-!
# Theorem Q: Punctured quotient rigidity on `μ_s \ {1}` at rate `1/2`, all `s = 2^ν ≥ 64`

Authors: Jarett Dunn (@staccoverflow)

Proves **Theorem Q** of `docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md`
(Section 3.5), generalized unconditionally to **every** power of two `s = 2^ν ≥ 64` (`ν ≥ 6`),
with **zero** kernel DP tables, in both characteristic `0` and every prime characteristic
`p > 12^(s/2)`:

Let `D = μ_s \ {1}` (`|D| = s - 1`), `m = s / 2`, `e = s / 2 - 2`, and
`R(s) = max_{r < s} cnt s ((range s).erase 0) e r` (the maximal product-class size on `D`).
For the Reed-Solomon code `RS[F, D, m]` at agreement `m + 1` (radius `e`):

1. Every list has size `≤ R(s)`.
2. Some received word attains size `R(s)`.
3. Every non-product-class centre has strictly smaller list size:
   * `1000 * |L| ≤ 901 * R(s)` for all `s = 2^ν ≥ 64` (`ν ≥ 6`),
   * `1000 * |L| ≤ 711 * R(s)` for all `s = 2^ν ≥ 128` (`ν ≥ 7`),
   * `1000 * |L| ≤ 609 * R(s)` for all `s = 2^ν ≥ 256` (`ν ≥ 8`).
4. Attainment `|L| = R(s)` forces the centre to be a product-class centre.

Key reduction: multiplying every codeword `p` of `RS[D, m]` by `(X - 1)` embeds it injectively
into `RS[μ_s, m + 1]` at agreement `(m + 1) + 1` with `1 ∉ err`, reusing the field-independent
core `_S16L29R1Core` verbatim together with `IL_3` from `_S16L29R1Rate12Pow2` /
`_S16L29FpTransferGen`.

In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge theorems are proved directly on
`domQ hζ : Fin (s - 1) ↪ F` enumerating `μ_s \ {1}`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP

/-! ## 1. Sharp character bounds on `Z/s \ {0}`, `Z/s \ {0, a}`, `Z/s \ {0, a, b}` -/

private theorem choose_pow_le_choose_mul_q : ∀ (d N u : ℕ), N.choose u ^ d ≤ (d * N).choose (d * u)
  | 0, _, _ => by simp
  | d + 1, N, u => by
      have ih := choose_pow_le_choose_mul_q d N u
      have hv : (d * N).choose (d * u) * N.choose u ≤ (d * N + N).choose (d * u + u) := by
        rw [Nat.add_choose_eq]
        exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => (d * N).choose ij.1 * N.choose ij.2)
          (a := (d * u, u)) (fun _ _ => Nat.zero_le _) (Finset.mem_antidiagonal.mpr rfl)
      calc N.choose u ^ (d + 1) = N.choose u ^ d * N.choose u := by rw [pow_succ]
        _ ≤ (d * N).choose (d * u) * N.choose u := Nat.mul_le_mul_right _ ih
        _ ≤ (d * N + N).choose (d * u + u) := hv
        _ = ((d + 1) * N).choose ((d + 1) * u) := by
            rw [Nat.succ_mul, Nat.succ_mul]

private theorem alt_sum_choose_q : ∀ (N m : ℕ), 1 ≤ N → m < N →
    ∑ u ∈ range (m + 1), (-1 : ℤ) ^ u * (N.choose u : ℤ)
      = (-1 : ℤ) ^ m * ((N - 1).choose m : ℤ)
  | N, 0, _, _ => by simp
  | N, m + 1, hN, hm => by
      rw [Finset.sum_range_succ, alt_sum_choose_q N m hN (by omega)]
      have hpas : N.choose (m + 1) = (N - 1).choose m + (N - 1).choose (m + 1) := by
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        simp [Nat.choose_succ_succ]
      rw [hpas]
      push_cast
      rw [pow_succ]
      ring

private theorem norm_esum_erase_zero_le_mid {ω : ℂ} {ν t j : ℕ}
    (hω : IsPrimitiveRoot ω (2 ^ ν)) (ht : t < 2 ^ ν) (hj0 : 0 < j) (hj : j < 2 ^ ν) :
    ‖esum ((range (2 ^ ν)).erase 0) t (ω ^ j)‖
      ≤ Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) := by
  obtain ⟨d, hd0, hev, hdvd, -, hη⟩ := order_facts hω hj0 hj
  set n := 2 ^ ν with hndef
  set N := n / d with hNdef
  have hdN : d * N = n := Nat.mul_div_cancel' hdvd
  have hN1 : 1 ≤ N := by
    have hn_pos : 0 < n := by positivity
    exact Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hd0
  have hd2 : 2 ≤ d := by
    obtain ⟨c, hc⟩ := hev
    omega
  have hcard : ((range n).erase 0).card = n - 1 := by
    rw [card_erase_of_mem (mem_range.mpr (by positivity)), card_range]
  have hl : n - 1 - t < d * N := by rw [hdN]; omega
  set l := n - 1 - t with hldef
  have hprod_eq : ∏ a ∈ (range n).erase 0, (X + C ((ω ^ j) ^ a))
      = (X ^ d - 1 : ℂ[X]) ^ N /ₘ (X + 1) := by
    have hfull := prod_X_add_C_range_mul hd0 hev hη N
    rw [hdN] at hfull
    have hsplit : ∏ a ∈ range n, (X + C ((ω ^ j) ^ a))
        = (X + 1) * ∏ a ∈ (range n).erase 0, (X + C ((ω ^ j) ^ a)) := by
      have h0 : 0 ∈ range n := mem_range.mpr (by positivity)
      rw [← mul_prod_erase _ _ h0]; simp
    have hmon : (X + 1 : ℂ[X]).Monic := by
      rw [show (X + 1 : ℂ[X]) = X - C (-1) by simp]; exact monic_X_sub_C (-1)
    rw [hsplit] at hfull
    exact (mul_divByMonic_cancel_left _ hmon).symm.trans (congrArg (· /ₘ (X + 1)) hfull)
  rw [esum_eq_coeff _ _ (by rw [hcard]; omega), hcard, hprod_eq]
  -- Evaluate coeff l of P /ₘ (X + 1) using P = (X + 1) * Q directly (no general mod assumption)
  have hP_eval : ((X ^ d - 1 : ℂ[X]) ^ N).eval (-1) = 0 := by
    rw [eval_pow, eval_sub, eval_pow, eval_X, eval_one, hev.neg_one_pow, sub_self,
      zero_pow (by omega : N ≠ 0)]
  set Q := (X ^ d - 1 : ℂ[X]) ^ N /ₘ (X + 1) with hQdef
  have hQ_mul : (X + 1) * Q = (X ^ d - 1 : ℂ[X]) ^ N := by
    have hrem : (X ^ d - 1 : ℂ[X]) ^ N %ₘ (X + 1) = 0 := by
      rw [show (X + 1 : ℂ[X]) = X - C (-1) by simp, modByMonic_X_sub_C_eq_C_eval, hP_eval, map_zero]
    have hdiv := modByMonic_add_div ((X ^ d - 1 : ℂ[X]) ^ N) (X + 1)
    rw [hrem, zero_add] at hdiv
    exact hdiv
  have hQ_coeff : ∀ k, Q.coeff k = ∑ r ∈ range (k + 1), (-1 : ℂ) ^ (k - r) * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r := by
    intro k
    induction k with
    | zero =>
        rw [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul]
        have := congrArg (fun p : ℂ[X] => p.coeff 0) hQ_mul
        rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add] at this
        exact this
    | succ k ih =>
        have hc := congrArg (fun p : ℂ[X] => p.coeff (k + 1)) hQ_mul
        rw [add_mul, one_mul, coeff_add, coeff_X_mul] at hc
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
        have hsh : ∑ r ∈ range (k + 1), (-1 : ℂ) ^ (k + 1 - r) * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r
            = -(∑ r ∈ range (k + 1), (-1 : ℂ) ^ (k - r) * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          have : k + 1 - r = (k - r) + 1 := by have := mem_range.mp hr; omega
          rw [this, pow_succ]; ring
        rw [hsh, ← ih]
        linear_combination hc
  rw [hQ_coeff l]
  have hsum : ∑ r ∈ range (l + 1), (-1 : ℂ) ^ (l - r) * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r
      = (-1 : ℂ) ^ l * (-1 : ℂ) ^ N * ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ) := by
    have hsplit_p : ∀ r ∈ range (l + 1),
        (-1 : ℂ) ^ (l - r) * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r
        = (-1 : ℂ) ^ l * ((-1 : ℂ) ^ r * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r) := by
      intro r hr
      have hrl : r ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [← mul_assoc]
      congr 1
      have h1 : (-1 : ℂ) ^ l = (-1 : ℂ) ^ (l - r) * (-1 : ℂ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrl]
      rw [h1, mul_assoc, ← pow_add, show r + r = 2 * r by omega, pow_mul]; norm_num
    rw [Finset.sum_congr rfl hsplit_p, ← Finset.mul_sum, mul_assoc]
    congr 1
    have hrewrite : ∀ r ∈ range (l + 1),
        (-1 : ℂ) ^ r * ((X ^ d - 1 : ℂ[X]) ^ N).coeff r
        = if d ∣ r then (-1 : ℂ) ^ (N - r / d) * (N.choose (r / d) : ℂ) else 0 := by
      intro r hr
      rw [coeff_X_pow_sub_one_pow]
      by_cases hdv : d ∣ r
      · rw [ite_eq_left hdv]
        obtain ⟨u, rfl⟩ := hdv
        rw [Nat.mul_div_cancel_left _ hd0]
        have hu_le : u ≤ N := by
          have : d * u < d * N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hr)) hl
          exact (Nat.lt_of_mul_lt_mul_left this).le
        have hsing : ∑ k ∈ range (N + 1),
            (if d * u = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0)
            = (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro k _ hne; simp [(Nat.mul_left_cancel_iff hd0).not.mpr hne.symm]
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
        rw [hsing, pow_mul, hev.neg_one_pow, one_pow, one_mul]
      · rw [ite_eq_right hdv]
        have hzero : ∑ k ∈ range (N + 1),
            (if r = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by split_ifs with h; exact absurd ⟨k, h⟩ hdv; rfl
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
    have hbij : ∑ r ∈ (range (l + 1)).filter (fun r => d ∣ r),
          (-1 : ℂ) ^ (N - r / d) * (N.choose (r / d) : ℂ)
        = ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
      refine Finset.sum_nbij (fun r => r / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        have hrl : r ≤ l := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hr).1)
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hrl))
      · intro r1 hr1 r2 hr2 heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (mem_filter.mp hr1).2, heq,
          Nat.mul_div_cancel' (mem_filter.mp hr2).2]
      · intro u hu
        have hul : u ≤ l / d := Nat.lt_succ_iff.mp (mem_range.mp hu)
        refine ⟨d * u, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d u⟩,
          Nat.mul_div_cancel_left u hd0⟩
        have : d * u ≤ l := (Nat.mul_le_mul_left d hul).trans (Nat.mul_div_le l d)
        omega
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hul : u ≤ l / d := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have huN : u ≤ N := (hul.trans ((Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm]; exact hl)).le)
    rw [← mul_assoc]; congr 1
    have h1 : (-1 : ℂ) ^ N = (-1 : ℂ) ^ (N - u) * (-1 : ℂ) ^ u := by
      rw [← pow_add, Nat.sub_add_cancel huN]
    rw [h1, mul_assoc, ← mul_pow]; norm_num
  rw [hsum]
  have halt : ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ)
      = (-1 : ℂ) ^ (l / d) * ((N - 1).choose (l / d) : ℂ) := by
    have h := congrArg (fun z : ℤ => (z : ℂ))
      (alt_sum_choose_q N (l / d) hN1 ((Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm]; exact hl)))
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
  rw [halt]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have h1 : (N - 1).choose (l / d) ≤ N.choose (l / d) := Nat.choose_le_choose _ (by omega)
  have h2 : N.choose (l / d) ^ 2 ≤ n.choose (2 ^ (ν - 1)) := by
    have hpow : N.choose (l / d) ^ 2 ≤ N.choose (l / d) ^ d :=
      Nat.pow_le_pow_right (Nat.choose_pos (by
        exact ((Nat.div_lt_iff_lt_mul hd0).mpr (by rw [mul_comm]; exact hl)).le)) hd2
    have hvm : N.choose (l / d) ^ d ≤ n.choose (d * (l / d)) := by
      have := choose_pow_le_choose_mul_q d N (l / d); rwa [hdN] at this
    have hmid : n.choose (d * (l / d)) ≤ n.choose (n / 2) := Nat.choose_le_middle _ _
    have hnh : n / 2 = 2 ^ (ν - 1) := by
      have hν1 : 1 ≤ ν := by
        have : 2 ≤ 2 ^ ν := by rw [← hndef]; linarith [Nat.mul_le_mul_right N hd2]
        by_contra h0; push Not at h0; interval_cases ν; norm_num at this
      have hpow : 2 ^ ν = 2 ^ (ν - 1) * 2 := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ]
      rw [hndef, hpow, Nat.mul_div_cancel _ (by norm_num)]
    rw [← hnh]
    exact hpow.trans (hvm.trans hmid)
  have h3 : ((N - 1).choose (l / d) : ℝ) ^ 2 ≤ (n.choose (2 ^ (ν - 1)) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left h1 2).trans h2
  have h4 := Real.sqrt_le_sqrt h3
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h4

private theorem esum_erase_step (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (t : ℕ) (η : ℂ) :
    esum A (t + 1) η = esum (A.erase a) (t + 1) η + η ^ a * esum (A.erase a) t η := by
  simp only [esum]
  have hpart := (Finset.sum_filter_add_sum_filter_not (A.powersetCard (t + 1)) (fun S => a ∈ S)
    (fun S => ∏ x ∈ S, η ^ x)).symm
  rw [hpart, add_comm]
  congr 1
  · congr 1
    ext S
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨hS, hc⟩, haS⟩
      exact ⟨subset_erase.mpr ⟨hS, haS⟩, hc⟩
    · rintro ⟨hS, hc⟩
      exact ⟨⟨hS.trans (erase_subset a A), hc⟩, fun haS => (notMem_erase a A) (hS haS)⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun S => S.erase a) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      refine ⟨?_, ?_⟩
      · exact (erase_subset_erase a hS.1.1)
      · rw [card_erase_of_mem hS.2, hS.1.2]; omega
    · intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      have ha1 := (mem_filter.mp hS1).2
      have ha2 := (mem_filter.mp hS2).2
      rw [← insert_erase ha1, heq, insert_erase ha2]
    · intro T hT
      rw [mem_coe, mem_powersetCard] at hT
      have haT : a ∉ T := fun h => (notMem_erase a A) (hT.1 h)
      refine ⟨insert a T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self a T⟩,
        erase_insert haT⟩
      · exact insert_subset ha (hT.1.trans (erase_subset a A))
      · rw [card_insert_of_notMem haT, hT.2]
    · intro S hS
      exact (mul_prod_erase S (fun x => η ^ x) (mem_filter.mp hS).2).symm

private theorem norm_esum_erase_le {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) {η : ℂ} (hη : ‖η‖ = 1)
    {M : ℕ} {B : ℝ} (hB1 : 1 ≤ B) (hA : ∀ t ≤ M, ‖esum A t η‖ ≤ B) :
    ∀ t ≤ M, ‖esum (A.erase a) t η‖ ≤ ((t + 1 : ℕ) : ℝ) * B := by
  intro t ht
  induction t with
  | zero =>
      simp only [esum, powersetCard_zero, sum_singleton, prod_empty, norm_one,
        Nat.zero_add, Nat.cast_one, one_mul]
      exact hB1
  | succ k ih =>
      have hstep := esum_erase_step A a ha k η
      have heq : esum (A.erase a) (k + 1) η = esum A (k + 1) η - η ^ a * esum (A.erase a) k η := by
        linear_combination -hstep
      rw [heq]
      have htr := norm_sub_le (esum A (k + 1) η) (η ^ a * esum (A.erase a) k η)
      have hpow : ‖η ^ a‖ = 1 := by rw [norm_pow, hη, one_pow]
      rw [norm_mul, hpow, one_mul] at htr
      have hk := ih (by omega)
      have hAk := hA (k + 1) ht
      push_cast at hk ⊢
      linarith

private theorem norm_esum_erase_mono {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) {η : ℂ} (hη : ‖η‖ = 1)
    {M : ℕ} {B : ℝ} (hB1 : 1 ≤ B) (hA : ∀ t ≤ M, ‖esum A t η‖ ≤ ((t + 1 : ℕ) : ℝ) * B) :
    ∀ t ≤ M, ‖esum (A.erase a) t η‖ ≤ (((t + 1) * (t + 1) : ℕ) : ℝ) * B := by
  intro t ht
  induction t with
  | zero =>
      simp only [esum, powersetCard_zero, sum_singleton, prod_empty, norm_one,
        Nat.zero_add, mul_one, Nat.cast_one, one_mul]
      exact hB1
  | succ k ih =>
      have hstep := esum_erase_step A a ha k η
      have heq : esum (A.erase a) (k + 1) η = esum A (k + 1) η - η ^ a * esum (A.erase a) k η := by
        linear_combination -hstep
      rw [heq]
      have htr := norm_sub_le (esum A (k + 1) η) (η ^ a * esum (A.erase a) k η)
      have hpow : ‖η ^ a‖ = 1 := by rw [norm_pow, hη, one_pow]
      rw [norm_mul, hpow, one_mul] at htr
      have hk := ih (by omega)
      have hAk := hA (k + 1) ht
      have hB0 : 0 ≤ B := by linarith
      push_cast at hk hAk ⊢
      nlinarith

private theorem cnt_erase_two_le_sharp {ν a t r : ℕ}
    (ha : a ∈ (range (2 ^ ν)).erase 0) (ht : t < 2 ^ ν) (hr : r < 2 ^ ν) :
    ((2 ^ ν * cnt (2 ^ ν) (((range (2 ^ ν)).erase 0).erase a) t r : ℕ) : ℝ)
      ≤ ((2 ^ ν - 2).choose t : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)
          * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) := by
  set n := 2 ^ ν
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n (by positivity)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  set A := ((range n).erase 0).erase a
  have hcard : A.card = n - 2 := by
    have h0 : 0 ∈ range n := mem_range.mpr (by positivity)
    rw [card_erase_of_mem ha, card_erase_of_mem h0, card_range]; omega
  have horth := orth hω (by positivity) A t r hr
  have hre : ((n * cnt n A t r : ℕ) : ℝ)
      ≤ ∑ j ∈ range n, ‖(ω ^ j) ^ (n - r) * esum A t (ω ^ j)‖ := by
    have h1 := Complex.abs_re_le_norm ((n * cnt n A t r : ℕ) : ℂ)
    rw [Complex.natCast_re, abs_of_nonneg (Nat.cast_nonneg _), horth] at h1
    exact h1.trans (norm_sum_le _ _)
  have h0 : 0 ∈ range n := mem_range.mpr (by positivity)
  rw [← add_sum_erase _ _ h0] at hre
  have hterm0 : ‖(ω ^ 0) ^ (n - r) * esum A t (ω ^ 0)‖ = ((n - 2).choose t : ℝ) := by
    simp [esum, hcard]
  have hB1 : 1 ≤ Real.sqrt (n.choose (2 ^ (ν - 1)) : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (n.choose (2 ^ (ν - 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by
        have hν1 : 1 ≤ ν ∨ ν = 0 := by omega
        rcases hν1 with h | h
        · have : 2 ^ (ν - 1) ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact this
        · subst h; norm_num)
    simpa using Real.sqrt_le_sqrt hc1
  have hterm_j : ∀ j ∈ (range n).erase 0,
      ‖(ω ^ j) ^ (n - r) * esum A t (ω ^ j)‖
        ≤ ((t + 1 : ℕ) : ℝ) * Real.sqrt (n.choose (2 ^ (ν - 1)) : ℝ) := by
    intro j hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (ne_of_mem_erase hj)
    have hjn : j < n := mem_range.mp (mem_of_mem_erase hj)
    have hη_norm : ‖ω ^ j‖ = 1 := by
      rw [norm_pow, show ω = Complex.exp (↑(2 * Real.pi / (n : ℝ)) * Complex.I) by
        dsimp only [ω]; congr 1; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [norm_mul, norm_pow, hη_norm, one_pow, one_mul]
    exact norm_esum_erase_le ha hη_norm hB1
      (fun u hu => norm_esum_erase_zero_le_mid hω (lt_of_le_of_lt hu ht) hj0 hjn) t le_rfl
  have hsum_j := Finset.sum_le_sum hterm_j
  rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem h0, card_range] at hsum_j
  rw [hterm0] at hre
  linarith

private theorem cnt_erase_three_le_sharp {ν a b t r : ℕ}
    (ha : a ∈ (range (2 ^ ν)).erase 0) (hb : b ∈ (range (2 ^ ν)).erase 0) (hab : a ≠ b)
    (ht : t < 2 ^ ν) (hr : r < 2 ^ ν) :
    ((2 ^ ν * cnt (2 ^ ν) ((((range (2 ^ ν)).erase 0).erase a).erase b) t r : ℕ) : ℝ)
      ≤ ((2 ^ ν - 3).choose t : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * (((t + 1) * (t + 1) : ℕ) : ℝ)
          * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) := by
  set n := 2 ^ ν
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) n :=
    Complex.isPrimitiveRoot_exp n (by positivity)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hba : b ∈ ((range n).erase 0).erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  set A := (((range n).erase 0).erase a).erase b
  have hcard : A.card = n - 3 := by
    have h0 : 0 ∈ range n := mem_range.mpr (by positivity)
    rw [card_erase_of_mem hba, card_erase_of_mem ha, card_erase_of_mem h0, card_range]; omega
  have horth := orth hω (by positivity) A t r hr
  have hre : ((n * cnt n A t r : ℕ) : ℝ)
      ≤ ∑ j ∈ range n, ‖(ω ^ j) ^ (n - r) * esum A t (ω ^ j)‖ := by
    have h1 := Complex.abs_re_le_norm ((n * cnt n A t r : ℕ) : ℂ)
    rw [Complex.natCast_re, abs_of_nonneg (Nat.cast_nonneg _), horth] at h1
    exact h1.trans (norm_sum_le _ _)
  have h0 : 0 ∈ range n := mem_range.mpr (by positivity)
  rw [← add_sum_erase _ _ h0] at hre
  have hterm0 : ‖(ω ^ 0) ^ (n - r) * esum A t (ω ^ 0)‖ = ((n - 3).choose t : ℝ) := by
    simp [esum, hcard]
  have hB1 : 1 ≤ Real.sqrt (n.choose (2 ^ (ν - 1)) : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (n.choose (2 ^ (ν - 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using Real.sqrt_le_sqrt hc1
  have hterm_j : ∀ j ∈ (range n).erase 0,
      ‖(ω ^ j) ^ (n - r) * esum A t (ω ^ j)‖
        ≤ (((t + 1) * (t + 1) : ℕ) : ℝ) * Real.sqrt (n.choose (2 ^ (ν - 1)) : ℝ) := by
    intro j hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (ne_of_mem_erase hj)
    have hjn : j < n := mem_range.mp (mem_of_mem_erase hj)
    have hη_norm : ‖ω ^ j‖ = 1 := by
      rw [norm_pow, show ω = Complex.exp (↑(2 * Real.pi / (n : ℝ)) * Complex.I) by
        dsimp only [ω]; congr 1; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [norm_mul, norm_pow, hη_norm, one_pow, one_mul]
    exact norm_esum_erase_mono hba hη_norm hB1
      (fun u hu => norm_esum_erase_le ha hη_norm hB1
        (fun w hw => norm_esum_erase_zero_le_mid hω (lt_of_le_of_lt (hw.trans hu) ht) hj0 hjn) u le_rfl)
      t le_rfl
  have hsum_j := Finset.sum_le_sum hterm_j
  rw [Finset.sum_const, nsmul_eq_mul, card_erase_of_mem h0, card_range] at hsum_j
  rw [hterm0] at hre
  linarith

/-! ## 2. Product-class counts on `D = μ_s \ {1}` and `r1_core_avoid` -/

/-- Maximal product-class size `R(s)` on `μ_s \ {1}` at rate `1/2` (`e = s/2 - 2`). -/
def R_Q (s : ℕ) : ℕ :=
  (range s).sup (fun r => cnt s ((range s).erase 0) (s / 2 - 2) r)

theorem cnt_le_R_Q {s r : ℕ} (hr : r < s) :
    cnt s ((range s).erase 0) (s / 2 - 2) r ≤ R_Q s :=
  Finset.le_sup (f := fun r => cnt s ((range s).erase 0) (s / 2 - 2) r) (mem_range.mpr hr)

theorem exists_argmax_R_Q {s : ℕ} (hs : 0 < s) :
    ∃ r < s, cnt s ((range s).erase 0) (s / 2 - 2) r = R_Q s := by
  have hne : (range s).Nonempty := ⟨0, mem_range.mpr hs⟩
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup (range s) hne
    (fun r => cnt s ((range s).erase 0) (s / 2 - 2) r)
  exact ⟨r, mem_range.mp hr, heq.symm⟩

theorem choose_le_mul_R_Q {s : ℕ} (hs : 0 < s) :
    (s - 1).choose (s / 2 - 2) ≤ s * R_Q s := by
  set A := (range s).erase 0
  set e := s / 2 - 2
  have hcard : A.card = s - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hs), card_range]
  have hsum : ∑ r ∈ range s, cnt s A e r = (s - 1).choose e := by
    simp only [cnt]
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (A.powersetCard e) (range s)
      (fun S => S.sum id % s)
    rw [Finset.filter_true_of_mem (fun S _ => mem_range.mpr (Nat.mod_lt _ hs)),
      card_powersetCard, hcard] at h1
    exact h1
  calc (s - 1).choose e = ∑ r ∈ range s, cnt s A e r := hsum.symm
    _ ≤ ∑ _r ∈ range s, R_Q s := Finset.sum_le_sum (fun r hr => cnt_le_R_Q (mem_range.mp hr))
    _ = s * R_Q s := by rw [sum_const, card_range, smul_eq_mul]

section FieldSide

variable {F : Type*} [Field F] [DecidableEq F]

/-- Map a subset of `range s` to a subset of `μ_s` via `a ↦ ζ^a`. -/
private theorem image_pow_subset_muSet {ζ : F} {s : ℕ} (A : Finset ℕ) (hA : ∀ a ∈ A, a < s) :
    A.image (fun a => ζ ^ a) ⊆ muSet ζ s := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a, mem_range.mpr (hA a ha), rfl⟩

private theorem card_avoid_prod_class_le {ζ : F} {s e : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hs : 0 < s) (A : Finset ℕ) (hA : ∀ a ∈ A, a < s) (B : ℕ)
    (hB : ∀ r < s, cnt s A e r ≤ B) (c : F) :
    (((A.image (fun a => ζ ^ a)).powersetCard e).filter (fun T => ∏ z ∈ T, z = c)).card ≤ B := by
  set S := A.image (fun a => ζ ^ a)
  set fam := (S.powersetCard e).filter (fun T => ∏ z ∈ T, z = c)
  by_cases hemp : fam = ∅
  · simp [hemp]
  obtain ⟨T0, hT0⟩ := nonempty_iff_ne_empty.mpr hemp
  have hlog : ∀ x ∈ S, ∃ a ∈ A, ζ ^ a = x := fun x hx => mem_image.mp hx
  have hinj_pow : ∀ a1 ∈ A, ∀ a2 ∈ A, ζ ^ a1 = ζ ^ a2 → a1 = a2 :=
    fun a1 h1 a2 h2 heq => hζ.pow_inj (hA a1 h1) (hA a2 h2) heq
  have hto_idx : ∀ T ⊆ S, ∃ I ⊆ A, I.card = T.card ∧ I.image (fun a => ζ ^ a) = T := by
    intro T hTS
    set I := A.filter (fun a => ζ ^ a ∈ T)
    refine ⟨I, filter_subset _ _, ?_, ?_⟩
    · have himg : I.image (fun a => ζ ^ a) = T := by
        ext x; simp only [mem_image, I, mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx; obtain ⟨a, ha, rfl⟩ := hlog x (hTS hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
      rw [← himg, card_image_of_injOn (fun a1 h1 a2 h2 heq =>
        hinj_pow a1 (filter_subset _ _ h1) a2 (filter_subset _ _ h2) heq)]
    · ext x; simp only [mem_image, I, mem_filter]
      constructor
      · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hx; obtain ⟨a, ha, rfl⟩ := hlog x (hTS hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
  have hT0m := mem_filter.mp hT0
  obtain ⟨I0, hI0A, -, hI0img⟩ := hto_idx T0 (mem_powersetCard.mp hT0m.1).1
  set r0 := I0.sum id % s
  have hr0 : r0 < s := Nat.mod_lt _ hs
  have hζr0 : ζ ^ r0 = c := by
    have hprod : ∏ z ∈ T0, z = ζ ^ (I0.sum id) := by
      rw [← hI0img, prod_image (fun a1 h1 a2 h2 heq => hinj_pow a1 (hI0A h1) a2 (hI0A h2) heq),
        prod_pow_eq_pow_sum]; rfl
    have hmod : ζ ^ (I0.sum id) = ζ ^ (I0.sum id % s) := by
      conv_lhs => rw [← Nat.div_add_mod (I0.sum id) s]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [← hmod, ← hprod, hT0m.2]
  have hle : fam.card ≤ cnt s A e r0 := by
    apply card_le_card_of_injOn (fun T => A.filter (fun a => ζ ^ a ∈ T))
    · intro T hT
      rw [mem_coe] at hT ⊢
      have hTm := mem_filter.mp hT
      have hTp := mem_powersetCard.mp hTm.1
      set I := A.filter (fun a => ζ ^ a ∈ T)
      have himg : I.image (fun a => ζ ^ a) = T := by
        ext x; simp only [mem_image, I, mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx; obtain ⟨a, ha, rfl⟩ := hlog x (hTp.1 hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
      have hIcard : I.card = e := by
        rw [← hTp.2, ← himg, card_image_of_injOn (fun a1 h1 a2 h2 heq =>
          hinj_pow a1 (filter_subset _ _ h1) a2 (filter_subset _ _ h2) heq)]
      have hprod : ζ ^ (I.sum id % s) = ζ ^ r0 := by
        have h1 : ∏ z ∈ T, z = ζ ^ (I.sum id) := by
          rw [← himg, prod_image (fun a1 h1 a2 h2 heq =>
            hinj_pow a1 (filter_subset _ _ h1) a2 (filter_subset _ _ h2) heq),
            prod_pow_eq_pow_sum]; rfl
        have hmod : ζ ^ (I.sum id) = ζ ^ (I.sum id % s) := by
          conv_lhs => rw [← Nat.div_add_mod (I.sum id) s]
          rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        rw [← hmod, ← h1, hTm.2, hζr0]
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, hIcard⟩,
        hζ.pow_inj (Nat.mod_lt _ hs) hr0 hprod⟩
    · intro T1 hT1 T2 hT2 heq
      dsimp only at heq
      rw [mem_coe] at hT1 hT2
      have h1 : (A.filter (fun a => ζ ^ a ∈ T1)).image (fun a => ζ ^ a) = T1 := by
        ext x; simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx
          obtain ⟨a, ha, rfl⟩ := hlog x ((mem_powersetCard.mp (mem_filter.mp hT1).1).1 hx)
          exact ⟨a, ⟨ha, hx⟩, rfl⟩
      have h2 : (A.filter (fun a => ζ ^ a ∈ T2)).image (fun a => ζ ^ a) = T2 := by
        ext x; simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hx
          obtain ⟨a, ha, rfl⟩ := hlog x ((mem_powersetCard.mp (mem_filter.mp hT2).1).1 hx)
          exact ⟨a, ⟨ha, hx⟩, rfl⟩
      rw [← h1, ← h2, heq]
  exact hle.trans (hB r0 hr0)

private theorem image_erase_zero_eq {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s) :
    ((range s).erase 0).image (fun a => ζ ^ a) = (muSet ζ s).erase 1 := by
  ext x
  simp only [mem_image, mem_erase, mem_range, muSet]
  constructor
  · rintro ⟨a, ⟨ha0, has⟩, rfl⟩
    refine ⟨fun h1 => ha0 ?_, a, has, rfl⟩
    exact hζ.pow_inj has hs (by simpa using h1)
  · rintro ⟨hx1, a, has, rfl⟩
    exact ⟨a, ⟨fun h0 => hx1 (by simp [h0]), has⟩, rfl⟩

private theorem card_avoid_class_le_RQ {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s)
    (he : Even (s / 2 - 2)) (z0 : F) :
    ((((muSet ζ s).erase 1).powersetCard (s / 2 - 2)).filter
      (fun T => (loc T).eval 0 = z0)).card ≤ R_Q s := by
  rw [← image_erase_zero_eq hζ hs]
  refine (le_of_eq ?_).trans (card_avoid_prod_class_le hζ hs ((range s).erase 0)
    (fun a ha => mem_range.mp (mem_of_mem_erase ha)) (R_Q s) (fun r hr => cnt_le_R_Q hr) z0)
  congr 1; ext T
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨hT, hz⟩
    rw [eval_loc_zero, hT.2, he.neg_one_pow, one_mul] at hz
    exact ⟨hT, hz⟩
  · rintro ⟨hT, hz⟩
    exact ⟨hT, by rw [eval_loc_zero, hT.2, he.neg_one_pow, one_mul, hz]⟩

private theorem card_avoid_anchor1_le {ζ : F} {s e : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s)
    (_he1 : 1 ≤ e) (B1 : ℕ)
    (hB1 : ∀ a ∈ (range s).erase 0, ∀ r < s, cnt s (((range s).erase 0).erase a) (e - 1) r ≤ B1)
    {y0 : F} (hy0 : y0 ∈ (muSet ζ s).erase 1) (z0 : F) :
    ((((muSet ζ s).erase 1).powersetCard e).filter
      (fun T => y0 ∈ T ∧ (loc T).eval 0 = z0)).card ≤ B1 := by
  rw [← image_erase_zero_eq hζ hs] at hy0
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy0
  have hζa : ζ ^ a ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  set D := (muSet ζ s).erase 1
  set D1 := (((range s).erase 0).erase a).image (fun b => ζ ^ b)
  have hD1 : D1 = D.erase (ζ ^ a) := by
    rw [show D = (muSet ζ s).erase 1 from rfl, ← image_erase_zero_eq hζ hs]
    ext x; simp only [D1, mem_image, mem_erase]
    constructor
    · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
      exact ⟨fun heq => hba (hζ.pow_inj (mem_range.mp hb.2)
        (mem_range.mp (mem_of_mem_erase ha)) heq), b, hb, rfl⟩
    · rintro ⟨hx, b, hb, rfl⟩
      exact ⟨b, ⟨fun hba => hx (by rw [hba]), hb⟩, rfl⟩
  have hinj : ((((muSet ζ s).erase 1).powersetCard e).filter
      (fun T => ζ ^ a ∈ T ∧ (loc T).eval 0 = z0)).card
      ≤ ((D1.powersetCard (e - 1)).filter
        (fun T' => ∏ z ∈ T', z = (-1 : F) ^ e * z0 / ζ ^ a)).card := by
    apply card_le_card_of_injOn (fun T => T.erase (ζ ^ a))
    · intro T hT
      rw [mem_coe] at hT ⊢
      obtain ⟨hTp, hya, hz⟩ := mem_filter.mp hT
      have hTe := mem_powersetCard.mp hTp
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hD1]; exact erase_subset_erase _ hTe.1
      · rw [card_erase_of_mem hya, hTe.2]
      · have hmul : ζ ^ a * ∏ z ∈ T.erase (ζ ^ a), z = ∏ z ∈ T, z :=
          mul_prod_erase T (fun z => z) hya
        rw [eval_loc_zero, hTe.2] at hz
        have hpr : ∏ z ∈ T, z = (-1 : F) ^ e * z0 := by
          have : (-1 : F) ^ e * ((-1 : F) ^ e * ∏ z ∈ T, z) = (-1 : F) ^ e * z0 := by
            rw [hz]
          rw [← mul_assoc, ← mul_pow] at this; simpa using this
        rw [← hpr, ← hmul, mul_div_cancel_left₀ _ hζa]
    · intro T1 hT1 T2 hT2 heq
      dsimp only at heq
      rw [mem_coe] at hT1 hT2
      rw [← insert_erase (mem_filter.mp hT1).2.1, heq, insert_erase (mem_filter.mp hT2).2.1]
  exact hinj.trans (card_avoid_prod_class_le hζ hs (((range s).erase 0).erase a)
    (fun b hb => mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hb))) B1 (hB1 a ha) _)

private theorem card_avoid_anchor2_le {ζ : F} {s e : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s)
    (he2 : 2 ≤ e) (B2 : ℕ)
    (hB2 : ∀ a ∈ (range s).erase 0, ∀ b ∈ (range s).erase 0, a ≠ b → ∀ r < s,
      cnt s ((((range s).erase 0).erase a).erase b) (e - 2) r ≤ B2)
    {y0 y1 : F} (hy0 : y0 ∈ (muSet ζ s).erase 1) (hy1 : y1 ∈ (muSet ζ s).erase 1)
    (hne : y0 ≠ y1) (z0 : F) :
    ((((muSet ζ s).erase 1).powersetCard e).filter
      (fun T => y0 ∈ T ∧ y1 ∈ T ∧ (loc T).eval 0 = z0)).card ≤ B2 := by
  rw [← image_erase_zero_eq hζ hs] at hy0 hy1
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy0
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy1
  have hab : a ≠ b := fun h => hne (by rw [h])
  have hζa : ζ ^ a ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  have hζb : ζ ^ b ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  set D := (muSet ζ s).erase 1
  set D2 := ((((range s).erase 0).erase a).erase b).image (fun c => ζ ^ c)
  have hD2 : D2 = (D.erase (ζ ^ a)).erase (ζ ^ b) := by
    rw [show D = (muSet ζ s).erase 1 from rfl, ← image_erase_zero_eq hζ hs]
    ext x; simp only [D2, mem_image, mem_erase]
    constructor
    · rintro ⟨c, ⟨hcb, hca, hc⟩, rfl⟩
      have hcs := mem_range.mp hc.2
      refine ⟨fun h1 => hcb (hζ.pow_inj hcs (mem_range.mp (mem_of_mem_erase hb)) h1),
        fun h2 => hca (hζ.pow_inj hcs (mem_range.mp (mem_of_mem_erase ha)) h2), c, hc, rfl⟩
    · rintro ⟨h1, h2, c, hc, rfl⟩
      exact ⟨c, ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), hc⟩, rfl⟩
  have hinj : ((D.powersetCard e).filter
      (fun T => ζ ^ a ∈ T ∧ ζ ^ b ∈ T ∧ (loc T).eval 0 = z0)).card
      ≤ ((D2.powersetCard (e - 2)).filter
        (fun T' => ∏ z ∈ T', z = (-1 : F) ^ e * z0 / (ζ ^ a * ζ ^ b))).card := by
    apply card_le_card_of_injOn (fun T => (T.erase (ζ ^ a)).erase (ζ ^ b))
    · intro T hT
      rw [mem_coe] at hT ⊢
      obtain ⟨hTp, hya, hyb, hz⟩ := mem_filter.mp hT
      have hTe := mem_powersetCard.mp hTp
      have hyba : ζ ^ b ∈ T.erase (ζ ^ a) := mem_erase.mpr ⟨hne.symm, hyb⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [hD2]; exact erase_subset_erase _ (erase_subset_erase _ hTe.1)
      · rw [card_erase_of_mem hyba, card_erase_of_mem hya, hTe.2]; omega
      · have h1 := mul_prod_erase T (fun z => z) hya
        have h2 := mul_prod_erase (T.erase (ζ ^ a)) (fun z => z) hyba
        rw [eval_loc_zero, hTe.2] at hz
        have hpr : ∏ z ∈ T, z = (-1 : F) ^ e * z0 := by
          have : (-1 : F) ^ e * ((-1 : F) ^ e * ∏ z ∈ T, z) = (-1 : F) ^ e * z0 := by rw [hz]
          rw [← mul_assoc, ← mul_pow] at this; simpa using this
        rw [← hpr, ← h1, ← h2, ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero hζa hζb)]
    · intro T1 hT1 T2 hT2 heq
      dsimp only at heq
      rw [mem_coe] at hT1 hT2
      have h1a := (mem_filter.mp hT1).2.1
      have h1b : ζ ^ b ∈ T1.erase (ζ ^ a) := mem_erase.mpr ⟨hne.symm, (mem_filter.mp hT1).2.2.1⟩
      have h2a := (mem_filter.mp hT2).2.1
      have h2b : ζ ^ b ∈ T2.erase (ζ ^ a) := mem_erase.mpr ⟨hne.symm, (mem_filter.mp hT2).2.2.1⟩
      rw [← insert_erase h1a, ← insert_erase h1b, heq, insert_erase h2b, insert_erase h2a]
  exact hinj.trans (card_avoid_prod_class_le hζ hs ((((range s).erase 0).erase a).erase b)
    (fun c hc => mem_range.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc))))
    B2 (hB2 a ha b hb hab) _)

/-- Short-member packing bound on any evaluation domain `D` of size `d`. -/
private theorem short_bound_sub {D : Finset F} {d m : ℕ} (hd : D.card = d)
    (u : F → F) (LS : Finset F[X])
    (hLS : ∀ p ∈ LS, p.degree < m ∧ m + 2 ≤ (agr D u p).card) :
    LS.card * (m + 2).choose m ≤ d.choose m := by
  set Q := LS.sigma (fun p => (agr D u p).powersetCard m)
  have h1 : LS.card * (m + 2).choose m ≤ Q.card := by
    calc LS.card * (m + 2).choose m = ∑ _p ∈ LS, (m + 2).choose m := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ LS, ((agr D u p).powersetCard m).card := by
          apply sum_le_sum; intro p hp; rw [card_powersetCard]
          exact Nat.choose_le_choose m (hLS p hp).2
      _ = Q.card := (card_sigma _ _).symm
  have h2 : Q.card ≤ (D.powersetCard m).card := by
    apply card_le_card_of_injOn (fun a => a.2)
    · intro a ha
      rw [mem_coe] at ha ⊢
      simp only [Q, mem_sigma, mem_powersetCard] at ha ⊢
      exact ⟨ha.2.1.trans (filter_subset _ _), ha.2.2⟩
    · intro a ha b hb hab
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard] at ha hb
      obtain ⟨p, K⟩ := a
      obtain ⟨p', K'⟩ := b
      simp only at hab ha hb
      subst hab
      have : p = p' := by
        apply eq_of_degree_sub_lt_of_eval_finset_eq K
        · calc (p - p').degree ≤ max p.degree p'.degree := degree_sub_le _ _
            _ < m := max_lt (hLS p ha.1).1 (hLS p' hb.1).1
            _ = K.card := by rw [ha.2.2]
        · intro x hx
          have hx1 := (mem_filter.mp (ha.2.1 hx)).2
          have hx2 := (mem_filter.mp (hb.2.1 hx)).2
          rw [hx1, hx2]
      subst this; rfl
  rw [card_powersetCard, hd] at h2
  exact h1.trans h2

/-- Double-count restricted to error sets inside `D ⊆ G`. -/
private theorem double_count_sub {G D : Finset F} {s k' : ℕ} (hD : Dom G s) (hDG : D ⊆ G)
    (hk' : 1 ≤ k') (hkn : k' + 3 ≤ s) (u' : F → F) (c3 : ℕ)
    (hIL : ILBound G (synd G u') c3) (LE : Finset F[X])
    (hLE : ∀ p ∈ LE, IsMem G u' k' p ∧ (err G u' p).card = s - k' - 1 ∧ err G u' p ⊆ D) :
    ∑ p ∈ LE, (good (err G u' p) (mu (err G u' p) (wt u' p))).card
      ≤ 2 * c3 * D.card.choose (s - k' - 1 - 2) := by
  classical
  set e := s - k' - 1 with he
  set Φ := synd G u'
  set Q := LE.sigma (fun p => good (err G u' p) (mu (err G u' p) (wt u' p)))
  set W := ((D.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R))).sigma
    (fun R => G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0))
  have hR : ∀ p ∈ LE, Repr Φ e (err G u' p) (wt u' p) :=
    fun p hp => repr_err hD hk' (by omega) u' (hLE p hp).1.1
  have hc : ∀ p ∈ LE, ∀ x ∈ err G u' p, wt u' p x ≠ 0 := by
    intro p _ x hx
    simp only [err, mem_filter] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) (fun h => hD.zero_not_mem (h ▸ hx.1))
  have hQW : Q.card ≤ W.card := by
    apply card_le_card_of_injOn
      (fun a => (⟨((err G u' a.1).erase a.2.1).erase a.2.2, a.2⟩ : Σ _ : Finset F, F × F))
    · intro a ha
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe] at ha
      obtain ⟨hp, hq⟩ := ha
      simp only [good, mem_filter, mem_offDiag] at hq
      obtain ⟨⟨hx, hy, hxy⟩, hmu, hanti⟩ := hq
      set T := err G u' a.1
      have hTD : T ⊆ D := (hLE a.1 hp).2.2
      have hTG : T ⊆ G := hTD.trans hDG
      have hTc : T.card = e := (hLE a.1 hp).2.1
      simp only [W, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_powersetCard,
        mem_offDiag]
      have hyx : a.2.2 ∈ T.erase a.2.1 := mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      refine ⟨⟨⟨fun z hz => hTD (mem_of_mem_erase (mem_of_mem_erase hz)), ?_⟩,
        isOther_of_good hTc (hR _ hp) (hc _ hp) hx hy hxy hmu hanti⟩,
        ⟨hTG hx, hTG hy, hxy⟩, ?_⟩
      · rw [card_erase_of_mem hyx, card_erase_of_mem hx, hTc]; omega
      · have hloc : loc T
            = loc ((T.erase a.2.1).erase a.2.2) * ((X - C a.2.1) * (X - C a.2.2)) := by
          rw [loc_erase hx, loc_erase hyx]; ring
        rw [← hloc]
        exact repr_loc hTc (hR _ hp)
    · intro a ha b hb hab
      simp only [Q, coe_sigma, Set.mem_sigma_iff, mem_coe] at ha hb
      obtain ⟨p, q⟩ := a
      obtain ⟨p', q'⟩ := b
      simp only [Sigma.mk.injEq] at hab
      obtain ⟨hRR, hqq⟩ := hab
      have hqq' : q = q' := eq_of_heq hqq
      subst hqq'
      simp only [good, mem_filter, mem_offDiag] at ha hb
      have hT : err G u' p = err G u' p' := by
        rw [← insert_erase ha.2.1.1,
          ← insert_erase (mem_erase.mpr ⟨Ne.symm ha.2.1.2.2, ha.2.1.2.1⟩),
          ← insert_erase hb.2.1.1, ← insert_erase (mem_erase.mpr ⟨Ne.symm hb.2.1.2.2, hb.2.1.2.1⟩),
          hRR]
      rw [eq_of_err_eq (hLE p ha.1).1 (hLE p' hb.1).1 hT]
  have hW : W.card ≤ 2 * c3 * D.card.choose (e - 2) := by
    rw [card_sigma]
    have hfib : ∀ R ∈ (D.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R)),
        (G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0)).card
          ≤ 2 * c3 := by
      intro R hR
      set Fp := G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0)
      set Sp := Fp.image (fun q => ({q.1, q.2} : Finset F))
      have hSp : Sp.card ≤ c3 := by
        apply hIL (loc R) (mem_filter.mp hR).2
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        simp only [Fp, mem_filter, mem_offDiag] at hq
        exact ⟨q.1, q.2, hq.1.2.2, rfl, hq.1.1, hq.1.2.1, hq.2⟩
      have h21 : Fp.card ≤ 2 * Sp.card := by
        have hsub : Fp ⊆ Sp.biUnion (fun t => t.offDiag) := by
          intro q hq
          refine mem_biUnion.mpr ⟨{q.1, q.2}, mem_image_of_mem _ hq, ?_⟩
          simp only [mem_offDiag, mem_insert, mem_singleton, true_or, or_true, true_and]
          exact (mem_offDiag.mp (mem_filter.mp hq).1).2.2
        calc Fp.card ≤ (Sp.biUnion (fun t => t.offDiag)).card := card_le_card hsub
          _ ≤ ∑ t ∈ Sp, t.offDiag.card := card_biUnion_le
          _ ≤ ∑ _t ∈ Sp, 2 := by
              apply sum_le_sum; intro t ht
              obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
              have hne : q.1 ≠ q.2 := (mem_offDiag.mp (mem_filter.mp hq).1).2.2
              rw [Finset.offDiag_card, card_pair hne]
          _ = 2 * Sp.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    calc ∑ R ∈ (D.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R)),
          (G.offDiag.filter (fun q => Φ (loc R * ((X - C q.1) * (X - C q.2))) = 0)).card
        ≤ ∑ _R ∈ (D.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R)), 2 * c3 :=
          sum_le_sum hfib
      _ = ((D.powersetCard (e - 2)).filter (fun R => IsOther Φ (loc R))).card * (2 * c3) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (D.powersetCard (e - 2)).card * (2 * c3) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = 2 * c3 * D.card.choose (e - 2) := by rw [card_powersetCard, mul_comm]
  rw [← card_sigma]
  exact hQW.trans hW

/-- Punctured-domain lift of `r1_core`: for `D = μ_s \ {1}`, `RS[D, m]` at agreement `m + 1`
(`e = s/2 - 2`) maps via `p ↦ p * (X - 1)` into `RS[μ_s, m + 1]` with `err ⊆ D`, preserving
every exact class count on `D` and returning two distinct anchors when `j ≥ 2`. -/
theorem r1_core_punctured {ζ : F} {s m : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hm : 1 ≤ m) (hms : m + 4 ≤ s) (u : F → F) (c3 : ℕ)
    (hIL : ∀ u' : F → F, ILBound (muSet ζ s) (synd (muSet ζ s) u') c3)
    (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u m p) :
    let G := muSet ζ s
    let D := G.erase 1
    let e := s - m - 2
    let u' : F → F := fun x => if x = 1 then 0 else u x * (x - 1)
    (L.card * (m + 2).choose m ≤ (s - 1).choose m) ∨
    (HasRep (synd G u') e ∅ ∧ ∃ z0 : F,
      L.card ≤ ((D.powersetCard e).filter (fun T => (loc T).eval 0 = z0)).card) ∨
    (¬ HasRep (synd G u') e ∅ ∧ ∃ j : ℕ, ∃ z0 : F, ∃ Fc M S : ℕ,
      1 ≤ j ∧ j + 1 ≤ e ∧ L.card ≤ Fc + M + S ∧
      S * (m + 2).choose m ≤ (s - 1).choose m ∧
      ((j = 1 ∧ ∃ y0 ∈ D,
          Fc ≤ ((D.powersetCard e).filter (fun T => y0 ∈ T ∧ (loc T).eval 0 = z0)).card) ∨
       (2 ≤ j ∧ ∃ y0 ∈ D, ∃ y1 ∈ D, y0 ≠ y1 ∧
          Fc ≤ ((D.powersetCard e).filter
            (fun T => y0 ∈ T ∧ y1 ∈ T ∧ (loc T).eval 0 = z0)).card)) ∧
      Fc * (2 * (j * (e - j) - j))
        + M * (e * (e - 1 - min j (e - j)))
        ≤ 2 * c3 * (s - 1).choose (e - 2)) := by
  classical
  set G := muSet ζ s with hGdef
  set D := G.erase 1 with hDdef
  set k' := m + 1 with hk'def
  set e := s - m - 2 with hedef
  have he_eq : s - k' - 1 = e := by omega
  set u' : F → F := fun x => if x = 1 then 0 else u x * (x - 1) with hu'def
  have hs : 0 < s := by omega
  have hDdom := dom_muSet hζ hs
  have h1G : (1 : F) ∈ G := mem_image.mpr ⟨0, mem_range.mpr hs, by simp⟩
  have hDcard : D.card = s - 1 := by rw [hDdef, card_erase_of_mem h1G, hDdom.card_eq]
  have hDG : D ⊆ G := erase_subset 1 G
  -- Embed `L` into `L' = L.image (· * (X - 1))`
  set emb : F[X] → F[X] := fun p => p * (X - 1)
  have hemb_inj : Function.Injective emb := fun p q h =>
    mul_right_cancel₀ (X_sub_C_ne_zero (1 : F)) (by simpa [emb] using h)
  have hmem' : ∀ p ∈ L, IsMem G u' k' (emb p) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · have hpd : p.degree < m := (hL p hp).1
      calc (p * (X - 1)).degree ≤ p.degree + (X - 1 : F[X]).degree := degree_mul_le _ _
        _ = p.degree + 1 := by
            rw [show (X - 1 : F[X]) = X - C 1 by simp, degree_X_sub_C]
        _ < (m : WithBot ℕ) + 1 := by
            have := hpd
            by_cases hz : p = 0
            · simp [hz]
            · rw [degree_eq_natDegree hz] at this ⊢
              exact_mod_cast (show p.natDegree + 1 < m + 1 by exact_mod_cast (by
                have : p.natDegree < m := WithBot.coe_lt_coe.mp this; omega))
        _ = (k' : WithBot ℕ) := by norm_cast
    · have hsub : insert (1 : F) (agr D u p) ⊆ agr G u' (emb p) := by
        intro x hx
        simp only [mem_insert, agr, mem_filter] at hx ⊢
        rcases hx with rfl | ⟨hxD, hpx⟩
        · exact ⟨h1G, by simp [emb, hu'def]⟩
        · have hxG := hDG hxD
          have hx1 : x ≠ 1 := ne_of_mem_erase hxD
          refine ⟨hxG, ?_⟩
          simp only [emb, eval_mul, eval_sub, eval_X, eval_one, hu'def, ite_eq_right hx1, hpx]
      have h1not : (1 : F) ∉ agr D u p := fun h => notMem_erase 1 G (mem_filter.mp h).1
      have := card_le_card hsub
      rw [card_insert_of_notMem h1not] at this
      have hp2 := (hL p hp).2
      omega
  have herr_eq : ∀ p : F[X], err G u' (emb p) = err D u p := by
    intro p; ext x
    simp only [err, mem_filter, hDdef, mem_erase]
    constructor
    · rintro ⟨hxG, hne⟩
      have hx1 : x ≠ 1 := fun h => hne (by simp [h, emb, hu'def])
      refine ⟨⟨hx1, hxG⟩, fun heq => hne ?_⟩
      simp [emb, hu'def, ite_eq_right hx1, heq]
    · rintro ⟨⟨hx1, hxG⟩, hne⟩
      refine ⟨hxG, fun heq => hne ?_⟩
      simp only [emb, eval_mul, eval_sub, eval_X, eval_one, hu'def, ite_eq_right hx1] at heq
      exact mul_right_cancel₀ (sub_ne_zero.mpr hx1) heq
  set L' := L.image emb
  have hL'card : L'.card = L.card := card_image_of_injective L hemb_inj
  have hL'mem : ∀ q ∈ L', IsMem G u' k' q ∧ err G u' q ⊆ D := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact ⟨hmem' p hp, by rw [herr_eq]; exact err_subset D u p⟩
  set Φ := synd G u'
  have hcard_err : ∀ q ∈ L', (err G u' q).card ≤ e := by
    intro q hq
    have h1 := card_agr_add_card_err G u' q
    have h2 := (hL'mem q hq).1.2
    rw [hDdom.card_eq] at h1; omega
  have hR : ∀ q ∈ L', Repr Φ e (err G u' q) (wt u' q) :=
    fun q hq => by
      have := repr_err hDdom (by omega) (by omega) u' (hL'mem q hq).1.1
      rwa [he_eq] at this
  have hc : ∀ q ∈ L', ∀ x ∈ err G u' q, wt u' q x ≠ 0 := by
    intro q _ x hx
    simp only [err, mem_filter] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx.2)) (fun h => hDdom.zero_not_mem (h ▸ hx.1))
  have h0 : ∀ q : F[X], (0 : F) ∉ err G u' q := fun q h => hDdom.zero_not_mem (err_subset G u' q h)
  set LE := L.filter (fun p => (err D u p).card = e)
  set LS := L.filter (fun p => ¬ (err D u p).card = e)
  have hLsplit : LE.card + LS.card = L.card := card_filter_add_card_filter_not _
  have hLS : LS.card * (m + 2).choose m ≤ (s - 1).choose m := by
    apply short_bound_sub hDcard u LS
    intro p hp
    rw [mem_filter] at hp
    refine ⟨(hL p hp.1).1, ?_⟩
    have h1 := card_agr_add_card_err D u p
    have h2 := hcard_err (emb p) (mem_image_of_mem emb hp.1)
    rw [herr_eq] at h2
    rw [hDcard] at h1
    have := hp.2; omega
  set LE' := LE.image emb
  have hLE'card : LE'.card = LE.card := card_image_of_injective LE hemb_inj
  have hLE'mem : ∀ q ∈ LE', q ∈ L' ∧ (err G u' q).card = e ∧ err G u' q ⊆ D := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hm' := mem_filter.mp hp
    exact ⟨mem_image_of_mem emb hm'.1, by rw [herr_eq]; exact hm'.2,
      by rw [herr_eq]; exact err_subset D u p⟩
  have hinj : Set.InjOn (fun q => err G u' q) (LE' : Set F[X]) := by
    intro q hq q' hq' h
    rw [mem_coe] at hq hq'
    exact eq_of_err_eq (hL'mem q (hLE'mem q hq).1).1 (hL'mem q' (hLE'mem q' hq').1).1 h
  by_cases hLE0 : LE' = ∅
  · left
    have : LE.card = 0 := by rw [← hLE'card, hLE0, card_empty]
    rw [this, zero_add] at hLsplit
    rw [← hLsplit]; exact hLS
  obtain ⟨q0, hq0⟩ := nonempty_iff_ne_empty.mpr hLE0
  have hT0 : (err G u' q0).card = e := (hLE'mem q0 hq0).2.1
  have hT0D : err G u' q0 ⊆ D := (hLE'mem q0 hq0).2.2
  have hex : ∃ j, ∃ J : Finset F, J ⊆ D ∧ J.card = j ∧ HasRep Φ e J :=
    ⟨e, err G u' q0, hT0D, hT0, 0, 0, wt u' q0, fun f hf => by
      rw [hR q0 (hLE'mem q0 hq0).1 f hf]; simp⟩
  set j := Nat.find hex
  obtain ⟨J, hJD, hJc, α, β, γ, hJ⟩ := Nat.find_spec hex
  have hmin : ∀ J' : Finset F, J' ⊆ D → HasRep Φ e J' → j ≤ J'.card :=
    fun J' h1 h2 => Nat.find_min' hex ⟨J', h1, rfl, h2⟩
  have hγ : ∀ y ∈ J, γ y ≠ 0 := by
    intro y hy hγy
    have h1 := hmin (J.erase y) ((erase_subset y J).trans hJD) (hasRep_erase hJ hy hγy)
    rw [card_erase_of_mem hy] at h1
    have : 0 < J.card := card_pos.mpr ⟨y, hy⟩
    omega
  have hJ0 : (0 : F) ∉ J := fun h => hDdom.zero_not_mem (hDG (hJD h))
  have hlevE : ∀ q ∈ LE', ∀ v : F,
      ((err G u' q).filter (fun x => mu (err G u' q) (wt u' q) x = v)).card + j ≤ e := by
    intro q hq v
    have hTc := (hLE'mem q hq).2.1
    have hrep := hasRep_of_levelSet hTc (h0 q) (hR q (hLE'mem q hq).1)
      ((err G u' q).filter (fun x => mu (err G u' q) (wt u' q) x = v)) v
      (fun x hx => (mem_filter.mp hx).2)
    have h1 := hmin _ (sdiff_subset.trans (hLE'mem q hq).2.2) hrep
    rw [card_sdiff_of_subset (filter_subset _ _), hTc] at h1
    have := card_le_card (filter_subset (fun x => mu (err G u' q) (wt u' q) x = v) (err G u' q))
    rw [hTc] at this; omega
  have he2 : 2 ≤ e := by omega
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ err G u' q0 := card_pos.mp (by omega)
  have hje : j + 1 ≤ e := by
    have h1 := hlevE q0 hq0 (mu (err G u' q0) (wt u' q0) x0)
    have h2 : 1 ≤ ((err G u' q0).filter
        (fun x => mu (err G u' q0) (wt u' q0) x = mu (err G u' q0) (wt u' q0) x0)).card :=
      card_pos.mpr ⟨x0, mem_filter.mpr ⟨hx0, rfl⟩⟩
    omega
  by_cases hj0 : j = 0
  · right; left
    have hJe : J = ∅ := card_eq_zero.mp (by omega)
    subst hJe
    refine ⟨⟨α, β, γ, hJ⟩, -β / α, ?_⟩
    have hfull : ∀ q ∈ LE', α ≠ 0 ∧ (loc (err G u' q)).eval 0 = -β / α ∧
        ∀ x ∈ err G u' q, mu (err G u' q) (wt u' q) x = β := by
      intro q hq
      obtain ⟨hb, -, hα, hz⟩ := full_structure (hLE'mem q hq).2.1 (h0 q)
        (hc q (hLE'mem q hq).1) (hR q (hLE'mem q hq).1) hJ
        (fun y hy => absurd hy (notMem_empty y)) (empty_subset _) (by rw [card_empty]; omega)
      exact ⟨hα, hz, fun x hx => hb x hx (notMem_empty x)⟩
    have hβ : β ≠ 0 := by
      rw [← (hfull q0 hq0).2.2 x0 hx0]
      exact mu_ne_zero (h0 q0) (hc q0 (hLE'mem q0 hq0).1) hx0
    have hLS0 : LS = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
      set q := emb p
      have hqL' : q ∈ L' := mem_image_of_mem emb (mem_filter.mp hp).1
      set T := err G u' q
      have hTe : T.card < e := by
        have hle := hcard_err q hqL'
        have hne' : T.card ≠ e := by
          change (err G u' (emb p)).card ≠ e
          rw [herr_eq]; exact (mem_filter.mp hp).2
        exact lt_of_le_of_ne hle hne'
      set f : F[X] := loc T * X ^ (e - T.card) with hf
      have hfdeg : f.natDegree = e := by
        rw [hf, (loc_monic T).natDegree_mul (monic_X_pow _), natDegree_loc, natDegree_X_pow]; omega
      have h1 : Φ f = 0 := by
        rw [hR q hqL' f hfdeg.le]
        exact sum_eq_zero fun x hx => by
          have hxT : x ∈ T := hx
          simp [hf, eval_mul, eval_loc_eq_zero hxT]
      have h2 : Φ f = β := by
        rw [hJ f hfdeg.le]; simp only [sum_empty, add_zero]
        have hf0 : f.eval 0 = 0 := by simp [hf, eval_mul, zero_pow (show e - T.card ≠ 0 by omega)]
        have hfc : f.coeff e = 1 := by
          have hmon : f.Monic := (loc_monic T).mul (monic_X_pow _)
          have := hmon.coeff_natDegree; rwa [hfdeg] at this
        rw [hf0, hfc, mul_zero, zero_add, mul_one]
      exact hβ (h2.symm.trans h1)
    have hL_eq : L.card = LE'.card := by
      rw [hLE'card, ← hLsplit, hLS0, card_empty, add_zero]
    rw [hL_eq]
    apply card_le_card_of_injOn (fun q => err G u' q)
    · intro q hq; rw [mem_coe] at hq ⊢
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(hLE'mem q hq).2.2, (hLE'mem q hq).2.1⟩,
        (hfull q hq).2.1⟩
    · exact hinj
  · right; right
    have hj1 : 1 ≤ j := by omega
    have hnr : ¬ HasRep Φ e ∅ := by
      intro hr
      have := hmin ∅ (empty_subset _) hr
      rw [card_empty] at this; omega
    set Full := LE'.filter (fun q => J ⊆ err G u' q)
    set NF := LE'.filter (fun q => ¬ J ⊆ err G u' q)
    have hsplit : Full.card + NF.card = LE'.card := card_filter_add_card_filter_not _
    have hLle : L.card ≤ Full.card + NF.card + LS.card := by
      rw [hsplit, hLE'card, hLsplit]
    have hα_ne : ∀ q ∈ Full, α ≠ 0 ∧ (loc (err G u' q)).eval 0 = -β / α := by
      intro q hq
      have hm' := mem_filter.mp hq
      obtain ⟨-, -, hα, hz⟩ := full_structure (hLE'mem q hm'.1).2.1 (h0 q)
        (hc q (hLE'mem q hm'.1).1) (hR q (hLE'mem q hm'.1).1) hJ hγ hm'.2 (by omega)
      exact ⟨hα, hz⟩
    have hdc_raw := double_count_sub hDdom hDG (by omega) (by omega) u' c3 (hIL u') LE'
      (fun q hq => ⟨(hL'mem q (hLE'mem q hq).1).1, (hLE'mem q hq).2.1, (hLE'mem q hq).2.2⟩)
    rw [hDcard, he_eq] at hdc_raw
    have hsum_full : Full.card * (2 * (j * (e - j) - j))
        ≤ ∑ q ∈ Full, (good (err G u' q) (mu (err G u' q) (wt u' q))).card := by
      calc Full.card * (2 * (j * (e - j) - j))
          = ∑ _q ∈ Full, 2 * (j * (e - j) - j) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := by
            apply sum_le_sum; intro q hq
            have hm' := mem_filter.mp hq
            obtain ⟨hbulk, hJne, -, -⟩ := full_structure (hLE'mem q hm'.1).2.1 (h0 q)
              (hc q (hLE'mem q hm'.1).1) (hR q (hLE'mem q hm'.1).1) hJ hγ hm'.2 (by omega)
            have hbound := card_good_full (err G u' q) J (mu (err G u' q) (wt u' q)) β hm'.2 hbulk hJne
            rwa [(hLE'mem q hm'.1).2.1, hJc] at hbound
    have hsum_nf : NF.card * (e * (e - 1 - min j (e - j)))
        ≤ ∑ q ∈ NF, (good (err G u' q) (mu (err G u' q) (wt u' q))).card := by
      calc NF.card * (e * (e - 1 - min j (e - j)))
          = ∑ _q ∈ NF, e * (e - 1 - min j (e - j)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := by
            apply sum_le_sum; intro q hq
            have hm' := mem_filter.mp hq
            have hcard_q := (hLE'mem q hm'.1).2.1
            have := card_good_nonfull (err G u' q) (mu (err G u' q) (wt u' q)) (min j (e - j))
              (le_min hj1 (by omega)) (by rw [hcard_q]; omega) (fun v => by
                have h1 := nonfull_levelSet_le hcard_q (hR q (hLE'mem q hm'.1).1) hJ hγ hJ0
                  hm'.2 v
                have h2 := hlevE q hm'.1 v
                rw [hJc] at h1
                exact le_min h1 (by omega))
            rwa [hcard_q] at this
    have hdc : Full.card * (2 * (j * (e - j) - j)) + NF.card * (e * (e - 1 - min j (e - j)))
        ≤ 2 * c3 * (s - 1).choose (e - 2) := by
      have hpart := (sum_filter_add_sum_filter_not LE' (fun q => J ⊆ err G u' q)
        (fun q => (good (err G u' q) (mu (err G u' q) (wt u' q))).card)).symm
      rw [hpart] at hdc_raw
      linarith [hsum_full, hsum_nf]
    refine ⟨hnr, j, -β / α, Full.card, NF.card, LS.card, hj1, hje, hLle, hLS, ?_, hdc⟩
    by_cases hj1eq : j = 1
    · left
      obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < J.card)
      refine ⟨hj1eq, y0, hJD hy0, ?_⟩
      apply card_le_card_of_injOn (fun q => err G u' q)
      · intro q hq; rw [mem_coe] at hq ⊢
        have hm' := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(hLE'mem q hm'.1).2.2, (hLE'mem q hm'.1).2.1⟩,
          hm'.2 hy0, (hα_ne q hq).2⟩
      · exact hinj.mono (filter_subset _ _)
    · right
      have hj2 : 2 ≤ j := by omega
      obtain ⟨y0, hy0, y1, hy1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      refine ⟨hj2, y0, hJD hy0, y1, hJD hy1, hne, ?_⟩
      apply card_le_card_of_injOn (fun q => err G u' q)
      · intro q hq; rw [mem_coe] at hq ⊢
        have hm' := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(hLE'mem q hm'.1).2.2, (hLE'mem q hm'.1).2.1⟩,
          hm'.2 hy0, hm'.2 hy1, (hα_ne q hq).2⟩
      · exact hinj.mono (filter_subset _ _)

/-- Attainment of `R(s)` on `D = μ_s \ {1}` by a product-class centre. -/
theorem attained_punctured {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 4 ≤ s)
    (hs_ev : Even s) (he : Even (s / 2 - 2)) (r : ℕ) (hr : r < s) :
    ∃ u : F → F, ∃ L : Finset F[X],
      (∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u (s / 2) p) ∧
      L.card = cnt s ((range s).erase 0) (s / 2 - 2) r := by
  classical
  set G := muSet ζ s
  set D := G.erase 1
  set m := s / 2
  set k' := m + 1
  set e := s / 2 - 2
  have hs0 : 0 < s := by omega
  have hDdom := dom_muSet hζ hs0
  have h1G : (1 : F) ∈ G := mem_image.mpr ⟨0, mem_range.mpr hs0, by simp⟩
  have hDcard : D.card = s - 1 := by rw [card_erase_of_mem h1G, hDdom.card_eq]
  have hz0 : ζ ^ r ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  have hZG : (loc G).eval 0 ≠ 0 := eval_loc_ne_zero hDdom.zero_not_mem
  set β : F := ζ ^ r / (loc G).eval 0
  set u_full : F → F := fun x => x ^ (s - 1) + β * x ^ k'
  set u : F → F := fun x => (u_full x - u_full 1) / (x - 1)
  set fam := (D.powersetCard e).filter (fun T => (loc T).eval 0 = ζ ^ r)
  have hfam_eq : fam.card = cnt s ((range s).erase 0) e r := by
    have hD_eq : D = ((range s).erase 0).image (fun a => ζ ^ a) := (image_erase_zero_eq hζ hs0).symm
    apply le_antisymm
    · have hsub : fam = (((range s).erase 0).image (fun a => ζ ^ a) |>.powersetCard e).filter
          (fun T => ∏ z ∈ T, z = ζ ^ r) := by
        rw [← hD_eq]; ext T; simp only [fam, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨hT, hz⟩; rw [eval_loc_zero, hT.2, he.neg_one_pow, one_mul] at hz; exact ⟨hT, hz⟩
        · rintro ⟨hT, hz⟩; exact ⟨hT, by rw [eval_loc_zero, hT.2, he.neg_one_pow, one_mul, hz]⟩
      rw [hsub]
      apply card_le_card_of_injOn (fun T => ((range s).erase 0).filter (fun a => ζ ^ a ∈ T))
      · intro T hT
        rw [mem_coe] at hT ⊢
        have hTm := mem_filter.mp hT
        have hTp := mem_powersetCard.mp hTm.1
        set I := ((range s).erase 0).filter (fun a => ζ ^ a ∈ T)
        have hinj_a : ∀ a1 ∈ (range s).erase 0, ∀ a2 ∈ (range s).erase 0, ζ ^ a1 = ζ ^ a2 → a1 = a2 :=
          fun a1 h1 a2 h2 heq => hζ.pow_inj (mem_range.mp (mem_of_mem_erase h1))
            (mem_range.mp (mem_of_mem_erase h2)) heq
        have himg : I.image (fun a => ζ ^ a) = T := by
          ext x; simp only [mem_image, I, mem_filter]
          constructor
          · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp (hTp.1 hx); exact ⟨a, ⟨ha, hx⟩, rfl⟩
        have hIcard : I.card = e := by
          rw [← hTp.2, ← himg, card_image_of_injOn (fun a1 h1 a2 h2 heq =>
            hinj_a a1 (filter_subset _ _ h1) a2 (filter_subset _ _ h2) heq)]
        have hprod : ζ ^ (I.sum id % s) = ζ ^ r := by
          have h1 : ∏ z ∈ T, z = ζ ^ (I.sum id) := by
            rw [← himg, prod_image (fun a1 h1 a2 h2 heq =>
              hinj_a a1 (filter_subset _ _ h1) a2 (filter_subset _ _ h2) heq),
              prod_pow_eq_pow_sum]; rfl
          have hmod : ζ ^ (I.sum id) = ζ ^ (I.sum id % s) := by
            conv_lhs => rw [← Nat.div_add_mod (I.sum id) s]
            rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          rw [← hmod, ← h1, hTm.2]
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, hIcard⟩,
          hζ.pow_inj (Nat.mod_lt _ hs0) hr hprod⟩
      · intro T1 hT1 T2 hT2 heq
        dsimp only at heq
        rw [mem_coe] at hT1 hT2
        have h1 : (((range s).erase 0).filter (fun a => ζ ^ a ∈ T1)).image (fun a => ζ ^ a) = T1 := by
          ext x; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hx
            obtain ⟨a, ha, rfl⟩ := mem_image.mp ((mem_powersetCard.mp (mem_filter.mp hT1).1).1 hx)
            exact ⟨a, ⟨ha, hx⟩, rfl⟩
        have h2 : (((range s).erase 0).filter (fun a => ζ ^ a ∈ T2)).image (fun a => ζ ^ a) = T2 := by
          ext x; simp only [mem_image, mem_filter]
          constructor
          · rintro ⟨a, ⟨_, hx⟩, rfl⟩; exact hx
          · intro hx
            obtain ⟨a, ha, rfl⟩ := mem_image.mp ((mem_powersetCard.mp (mem_filter.mp hT2).1).1 hx)
            exact ⟨a, ⟨ha, hx⟩, rfl⟩
        rw [← h1, ← h2, heq]
    · apply card_le_card_of_injOn (fun I => I.image (fun a => ζ ^ a))
      · intro I hI
        rw [mem_coe] at hI ⊢
        obtain ⟨hIp, hIs⟩ := mem_filter.mp hI
        have hIsub := (mem_powersetCard.mp hIp).1
        have hIcard := (mem_powersetCard.mp hIp).2
        have hinj : Set.InjOn (fun a => ζ ^ a) (I : Set ℕ) := fun a1 h1 a2 h2 heq =>
          hζ.pow_inj (mem_range.mp (mem_of_mem_erase (hIsub h1)))
            (mem_range.mp (mem_of_mem_erase (hIsub h2))) heq
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by rw [hD_eq]; exact image_subset_image hIsub, ?_⟩, ?_⟩
        · rw [card_image_of_injOn hinj, hIcard]
        · rw [eval_loc_zero, card_image_of_injOn hinj, hIcard, he.neg_one_pow, one_mul,
            prod_image hinj, prod_pow_eq_pow_sum]
          change ζ ^ I.sum id = ζ ^ r
          conv_lhs => rw [← Nat.div_add_mod (I.sum id) s]
          rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hIs]
      · intro I1 h1 I2 h2 heq
        dsimp only at heq
        rw [mem_coe] at h1 h2
        have hs1 := (mem_powersetCard.mp (mem_filter.mp h1).1).1
        have hs2 := (mem_powersetCard.mp (mem_filter.mp h2).1).1
        ext a; constructor
        · intro ha
          have : ζ ^ a ∈ I2.image (fun b => ζ ^ b) := heq ▸ mem_image_of_mem _ ha
          obtain ⟨b, hb, hba⟩ := mem_image.mp this
          rwa [hζ.pow_inj (mem_range.mp (mem_of_mem_erase (hs1 ha)))
            (mem_range.mp (mem_of_mem_erase (hs2 hb))) hba.symm]
        · intro ha
          have : ζ ^ a ∈ I1.image (fun b => ζ ^ b) := heq.symm ▸ mem_image_of_mem _ ha
          obtain ⟨b, hb, hba⟩ := mem_image.mp this
          rwa [hζ.pow_inj (mem_range.mp (mem_of_mem_erase (hs2 ha)))
            (mem_range.mp (mem_of_mem_erase (hs1 hb))) hba.symm]
  -- Construct polynomial `p_T(X) = (1 + β * X^(k'+1) - β * loc (G \ T) - u_full 1 * X) / (X * (X - 1))`
  set qpoly : Finset F → F[X] := fun T => 1 + C β * X ^ (k' + 1) - C β * loc (G \ T)
  set pfull : Finset F → F[X] := fun T => qpoly T /ₘ X
  have hpfull_mem : ∀ T ∈ fam, (pfull T).degree < k' ∧ ∀ x ∈ G \ T, (pfull T).eval x = u_full x := by
    intro T hT
    have hTpair := mem_filter.mp hT
    have hTD : T ⊆ D := (mem_powersetCard.mp hTpair.1).1
    have hTc : T.card = e := (mem_powersetCard.mp hTpair.1).2
    have hTz : (loc T).eval 0 = ζ ^ r := hTpair.2
    have hTG : T ⊆ G := hTD.trans (erase_subset 1 G)
    have hScard : (G \ T).card = k' + 1 := by
      obtain ⟨t, ht⟩ := hs_ev
      rw [card_sdiff_of_subset hTG, hDdom.card_eq, hTc]; omega
    have hq0 : (qpoly T).coeff 0 = 0 := by
      have hsplit : loc G = loc (G \ T) * loc T := by simp only [loc]; rw [prod_sdiff hTG]
      have hS0 : (loc (G \ T)).eval 0 * ζ ^ r = (loc G).eval 0 := by rw [hsplit, eval_mul, hTz]
      have hS00 : (loc (G \ T)).eval 0 ≠ 0 :=
        eval_loc_ne_zero (fun h => hDdom.zero_not_mem (mem_sdiff.mp h).1)
      rw [coeff_zero_eq_eval_zero]
      simp only [qpoly, eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X,
        zero_pow (show k' + 1 ≠ 0 by omega), mul_zero, add_zero]
      have hS0' : β * (loc (G \ T)).eval 0 = 1 := by
        simp only [β]; rw [← hS0]; field_simp [hZG, hz0, hS00]
      linear_combination -hS0'
    have hqdeg : (qpoly T).natDegree < k' + 1 := by
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => ?_)) (Nat.lt_succ_self _)
      simp only [qpoly, coeff_sub, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
      have hmon := loc_monic (G \ T)
      have hdS := natDegree_loc (G \ T)
      rw [hScard] at hdS
      by_cases hdeq : d = k' + 1
      · subst hdeq
        have hc1 : (loc (G \ T)).coeff (k' + 1) = 1 := by
          have := hmon.coeff_natDegree; rwa [hdS] at this
        simp [hc1]
      · have hc0 : (loc (G \ T)).coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc0, show d ≠ 0 by omega, hdeq]
    have hmul : X * pfull T = qpoly T := by
      have hrem : qpoly T %ₘ X = 0 := by
        rw [show (X : F[X]) = X - C 0 by simp, modByMonic_X_sub_C_eq_C_eval,
          ← coeff_zero_eq_eval_zero, hq0, map_zero]
      have hdiv := modByMonic_add_div (qpoly T) X
      rw [hrem, zero_add] at hdiv; exact hdiv
    refine ⟨?_, ?_⟩
    · have hnd : (pfull T).natDegree < k' := by
        by_cases hz : pfull T = 0
        · simp [hz]; omega
        · have := congrArg Polynomial.natDegree hmul
          rw [natDegree_X_mul hz] at this; omega
      exact (degree_lt_iff_coeff_zero _ _).mpr (fun d hd => coeff_eq_zero_of_natDegree_lt (by omega))
    · intro x hx
      have hxG := (mem_sdiff.mp hx).1
      have hxs : x ^ s = 1 := pow_eq_one_of_mem_muSet hζ hxG
      have hx0 : x ≠ 0 := fun h => hDdom.zero_not_mem (h ▸ hxG)
      have hev := congrArg (fun p : F[X] => p.eval x) hmul
      simp only [eval_mul, eval_X, qpoly, eval_sub, eval_add, eval_one, eval_C, eval_pow,
        eval_loc_eq_zero hx, mul_zero, sub_zero] at hev
      have h1 : x * u_full x = 1 + β * x ^ (k' + 1) := by
        simp only [u_full]
        calc x * (x ^ (s - 1) + β * x ^ k') = x ^ s + β * x ^ (k' + 1) := by
              rw [mul_add, ← pow_succ', show s - 1 + 1 = s by omega]; ring
          _ = 1 + β * x ^ (k' + 1) := by rw [hxs]
      exact mul_left_cancel₀ hx0 (hev.trans h1.symm)
  set psub : Finset F → F[X] := fun T => (pfull T - C (u_full 1)) /ₘ (X - 1)
  have hpsub_mem : ∀ T ∈ fam, IsMem D u m (psub T) ∧ err D u (psub T) = T := by
    intro T hT
    have hTpair := mem_filter.mp hT
    have hTD : T ⊆ D := (mem_powersetCard.mp hTpair.1).1
    have hTc : T.card = e := (mem_powersetCard.mp hTpair.1).2
    have ⟨hdeg_f, hev_f⟩ := hpfull_mem T hT
    have h1in : (1 : F) ∈ G \ T := mem_sdiff.mpr ⟨h1G, fun h => notMem_erase 1 G (hTD h)⟩
    have hroot : (pfull T - C (u_full 1)).eval 1 = 0 := by
      simp [hev_f 1 h1in]
    have hmon1 : (X - 1 : F[X]).Monic := by
      rw [show (X - 1 : F[X]) = X - C 1 by simp]; exact monic_X_sub_C 1
    have hmul1 : (X - 1) * psub T = pfull T - C (u_full 1) := by
      have hrem : (pfull T - C (u_full 1)) %ₘ (X - 1) = 0 := by
        rw [show (X - 1 : F[X]) = X - C 1 by simp, modByMonic_X_sub_C_eq_C_eval, hroot, map_zero]
      have hdiv := modByMonic_add_div (pfull T - C (u_full 1)) (X - 1)
      rw [hrem, zero_add] at hdiv; exact hdiv
    have hdeg_s : (psub T).degree < m := by
      rw [degree_lt_iff_coeff_zero]
      intro d hd
      by_cases hz : psub T = 0
      · simp [hz]
      · have hnd_f : (pfull T - C (u_full 1)).natDegree < k' := by
          have : (pfull T - C (u_full 1)).degree < k' :=
            (degree_sub_le _ _).trans_lt (max_lt hdeg_f (degree_C_le.trans_lt (by norm_cast; omega)))
          by_cases hz' : pfull T - C (u_full 1) = 0
          · simp [hz']; omega
          · exact (natDegree_lt_iff_degree_lt hz').mpr this
        have hnd : (X - 1 : F[X]).natDegree = 1 := by
          rw [show (X - 1 : F[X]) = X - C 1 by simp]; exact natDegree_X_sub_C 1
        have hdm := congrArg Polynomial.natDegree hmul1
        rw [hmon1.natDegree_mul' hz, hnd] at hdm
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hagr_sub : D \ T ⊆ agr D u (psub T) := by
      intro x hx
      have hxD := (mem_sdiff.mp hx).1
      have hxT := (mem_sdiff.mp hx).2
      have hx1 : x ≠ 1 := ne_of_mem_erase hxD
      refine mem_filter.mpr ⟨hxD, ?_⟩
      have hev := congrArg (fun p : F[X] => p.eval x) hmul1
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C] at hev
      rw [hev_f x (mem_sdiff.mpr ⟨(erase_subset 1 G) hxD, hxT⟩)] at hev
      simp only [u]; rw [eq_div_iff (sub_ne_zero.mpr hx1)]; linear_combination hev
    have hcard_agr : m + 1 ≤ (agr D u (psub T)).card := by
      have := card_le_card hagr_sub
      rw [card_sdiff_of_subset hTD, hDcard, hTc] at this; omega
    refine ⟨⟨hdeg_s, hcard_agr⟩, ?_⟩
    -- Exact error set equals `T` because `pfull T - u_full` agrees on `G \ T` and `card ≤ e`
    apply subset_antisymm
    · intro x hx
      by_contra hxT
      have hxa := hagr_sub (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxT⟩)
      exact (mem_filter.mp hx).2 (mem_filter.mp hxa).2
    · intro x hxT
      refine mem_filter.mpr ⟨hTD hxT, ?_⟩
      by_contra heq
      -- If `psub T` also agreed at `x ∈ T`, then `pfull T` matches `u_full` at `x`, forcing `x ∈ G \ T`
      have h1 := congrArg (fun p : F[X] => p.eval x) hmul1
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, heq] at h1
      have hx1 : x ≠ 1 := ne_of_mem_erase (hTD hxT)
      simp only [u] at h1
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hx1)] at h1
      have hfx : (pfull T).eval x = u_full x := by linear_combination -h1
      have hxG : x ∈ G := (erase_subset 1 G) (hTD hxT)
      have hx0 : x ≠ 0 := fun h => hDdom.zero_not_mem (h ▸ hxG)
      have hxs : x ^ s = 1 := pow_eq_one_of_mem_muSet hζ hxG
      have hqev := congrArg (fun p : F[X] => p.eval x)
        (show X * pfull T = qpoly T by
          have hrem : qpoly T %ₘ X = 0 := by
            rw [show (X : F[X]) = X - C 0 by simp, modByMonic_X_sub_C_eq_C_eval]
            have hsplit : loc G = loc (G \ T) * loc T := by
              simp only [loc]; rw [prod_sdiff (hTD.trans (erase_subset 1 G))]
            have hS0 : (loc (G \ T)).eval 0 * ζ ^ r = (loc G).eval 0 := by
              rw [hsplit, eval_mul, (mem_filter.mp hT).2]
            have hS00 : (loc (G \ T)).eval 0 ≠ 0 :=
              eval_loc_ne_zero (fun h => hDdom.zero_not_mem (mem_sdiff.mp h).1)
            have hev0 : (qpoly T).eval 0 = 0 := by
              rw [show qpoly T = 1 + C β * X ^ (k' + 1) - C β * loc (G \ T) from rfl,
                eval_sub, eval_add, eval_one, eval_mul, eval_mul, eval_C, eval_pow, eval_X,
                zero_pow (show k' + 1 ≠ 0 by omega), mul_zero, add_zero]
              have hS0' : β * (loc (G \ T)).eval 0 = 1 := by
                simp only [β]; rw [← hS0]; field_simp [hZG, hz0, hS00]
              linear_combination -hS0'
            rw [hev0, map_zero]
          have hdiv := modByMonic_add_div (qpoly T) X
          rw [hrem, zero_add] at hdiv; exact hdiv)
      simp only [eval_mul, eval_X, hfx, u_full, qpoly, eval_sub, eval_add, eval_one, eval_C,
        eval_pow] at hqev
      have : x * (x ^ (s - 1) + β * x ^ k') = 1 + β * x ^ (k' + 1) := by
        calc x * (x ^ (s - 1) + β * x ^ k') = x ^ s + β * x ^ (k' + 1) := by
              rw [mul_add, ← pow_succ', show s - 1 + 1 = s by omega]; ring
          _ = 1 + β * x ^ (k' + 1) := by rw [hxs]
      have hβ0 : β ≠ 0 := div_ne_zero hz0 hZG
      have hloc0 : (loc (G \ T)).eval x = 0 := by
        have : β * (loc (G \ T)).eval x = 0 := by linear_combination hqev - this
        exact (mul_eq_zero.mp this).resolve_left hβ0
      rw [eval_loc] at hloc0
      obtain ⟨z, hzS, hxz⟩ := prod_eq_zero_iff.mp hloc0
      have hzx : x = z := sub_eq_zero.mp hxz
      exact (mem_sdiff.mp hzS).2 (hzx ▸ hxT)
  refine ⟨u, fam.image psub, ?_, ?_⟩
  · intro p hp; obtain ⟨T, hT, rfl⟩ := mem_image.mp hp; exact (hpsub_mem T hT).1
  · rw [card_image_of_injOn (fun T1 h1 T2 h2 heq => by
      rw [mem_coe] at h1 h2
      rw [← (hpsub_mem T1 h1).2, heq, (hpsub_mem T2 h2).2])]
    exact hfam_eq

end FieldSide

/-! ## 3. Uniform numeric closure for ALL `s = 2^ν ≥ 64` (ratios `0.901 / 0.711 / 0.609`) -/

private def chF (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chF n k * (n - k) / (k + 1)

private theorem chF_eq (n k : ℕ) : chF n k = n.choose k := by
  induction k with
  | zero => simp [chF]
  | succ k ih =>
      rw [chF, ih]
      exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq n k).symm

private theorem choose_sub_two_le {s e : ℕ} (he2 : 2 ≤ e) (hmid : 2 * e ≤ s - 1) :
    (s - 3).choose (e - 2) ≤ (s - 1).choose e := by
  have h1 : (s - 3).choose (e - 2) ≤ (s - 2).choose (e - 1) := by
    have h := Nat.choose_succ_succ (s - 3) (e - 2)
    rw [show (s - 3).succ = s - 2 by omega, show (e - 2).succ = e - 1 by omega] at h
    omega
  have h2 : (s - 2).choose (e - 1) ≤ (s - 1).choose e := by
    have h := Nat.choose_succ_succ (s - 2) (e - 1)
    rw [show (s - 2).succ = s - 1 by omega, show (e - 1).succ = e by omega] at h
    omega
  exact h1.trans h2

private theorem affine_inv_max (A B E t t₁ t₂ : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (ht2 : 0 < t₂) (hle1 : t₂ ≤ t) (hle2 : t ≤ t₁) :
    A * (2 * t - (E - 2)) + B / t ≤
      max (A * (2 * t₁ - (E - 2)) + B / t₁) (A * (2 * t₂ - (E - 2)) + B / t₂) := by
  have htpos : 0 < t := lt_of_lt_of_le ht2 hle1
  have ht1pos : 0 < t₁ := lt_of_lt_of_le htpos hle2
  rcases eq_or_lt_of_le (hle1.trans hle2) with heq | hlt
  · rw [le_antisymm hle2 (heq ▸ hle1)]; exact le_max_left _ _
  · set lam : ℝ := (t - t₂) / (t₁ - t₂)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hlin : t = lam * t₁ + (1 - lam) * t₂ := by dsimp only [lam]; field_simp; ring
    have hinv : 1 / t ≤ lam * (1 / t₁) + (1 - lam) * (1 / t₂) := by
      have hkey : (t₁ - t₂) * (t₁ * t₂) ≤ (t - t₂) * t * t₂ + (t₁ - t) * t * t₁ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle2) (mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hlt.le))]
      have hden : 0 < t * t₁ * t₂ * (t₁ - t₂) := by positivity
      dsimp only [lam]; field_simp; linarith
    have haff : A * (2 * t - (E - 2)) = lam * (A * (2 * t₁ - (E - 2))) + (1 - lam) * (A * (2 * t₂ - (E - 2))) := by
      rw [hlin]; ring
    have hBinv : B / t ≤ lam * (B / t₁) + (1 - lam) * (B / t₂) := by
      have := mul_le_mul_of_nonneg_left hinv hB
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_add, mul_left_comm] using this
    set v1 := A * (2 * t₁ - (E - 2)) + B / t₁
    set v2 := A * (2 * t₂ - (E - 2)) + B / t₂
    calc A * (2 * t - (E - 2)) + B / t
        ≤ lam * v1 + (1 - lam) * v2 := by dsimp only [v1, v2]; linarith
      _ ≤ lam * max v1 v2 + (1 - lam) * max v1 v2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max v1 v2 := by ring

private theorem sq_err_quotient_bound {ν : ℕ} (hν : 6 ≤ ν) :
    ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ)
      * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ)
      ≤ (1 / (if ν = 6 then 2000 else 10000 : ℝ))
        * ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ) := by
  set K : ℕ := if ν = 6 then 2000 else 10000
  have hKpos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; split_ifs <;> norm_num
  have hsq : (((2 ^ ν - 1) * (2 ^ (ν - 1) - 2) * (2 ^ (ν - 1) - 2) * K) ^ 2)
      * (2 ^ ν).choose (2 ^ (ν - 1))
      ≤ (2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) ^ 2 := by
    set s := 2 ^ ν
    set m := 2 ^ (ν - 1)
    have hsm : s = 2 * m := by
      have : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
        conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
      exact this
    have hm32 : 32 ≤ m := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcs : s.choose m ≤ 2 ^ s := by
      have h := Nat.sum_range_choose s
      calc s.choose m ≤ ∑ k ∈ range (s + 1), s.choose k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
        _ = 2 ^ s := h
    have hmid_lo : 2 ^ (s - 3) ≤ s * (s - 3).choose (m - 2) := by
      have h := Nat.sum_range_choose (s - 3)
      have hle : ∑ k ∈ range (s - 2), (s - 3).choose k ≤ s * (s - 3).choose (m - 2) := by
        calc ∑ k ∈ range (s - 2), (s - 3).choose k
            ≤ ∑ _k ∈ range (s - 2), (s - 3).choose ((s - 3) / 2) :=
              Finset.sum_le_sum (fun k _ => Nat.choose_le_middle k (s - 3))
          _ = (s - 2) * (s - 3).choose (m - 2) := by
              rw [sum_const, card_range, smul_eq_mul, show (s - 3) / 2 = m - 2 by omega]
          _ ≤ s * (s - 3).choose (m - 2) := Nat.mul_le_mul_right _ (by omega)
      rw [show s - 3 + 1 = s - 2 by omega] at h
      exact h ▸ hle
    have hrel : (s - 3).choose (m - 2) ≤ 2 * (s - 3).choose (m - 4) := by
      have i1 := Nat.choose_succ_right_eq (s - 3) (m - 3)
      rw [show m - 3 + 1 = m - 2 by omega, show s - 3 - (m - 3) = m by omega] at i1
      have i2 := Nat.choose_succ_right_eq (s - 3) (m - 4)
      rw [show m - 4 + 1 = m - 3 by omega, show s - 3 - (m - 4) = m + 1 by omega] at i2
      have hmul : (m - 2) * (m - 3) * (s - 3).choose (m - 2)
          = m * (m + 1) * (s - 3).choose (m - 4) := by
        calc (m - 2) * (m - 3) * (s - 3).choose (m - 2)
            = (m - 3) * ((s - 3).choose (m - 2) * (m - 2)) := by ring
          _ = (m - 3) * ((s - 3).choose (m - 3) * m) := by rw [← i1]
          _ = m * ((s - 3).choose (m - 3) * (m - 3)) := by ring
          _ = m * ((s - 3).choose (m - 4) * (m + 1)) := by rw [← i2]
          _ = m * (m + 1) * (s - 3).choose (m - 4) := by ring
      have hcmp : m * (m + 1) ≤ 2 * ((m - 2) * (m - 3)) := by
        zify [show 2 ≤ m by omega, show 3 ≤ m by omega]; nlinarith
      exact Nat.le_of_mul_le_mul_left (by
        calc (m - 2) * (m - 3) * (s - 3).choose (m - 2)
            = m * (m + 1) * (s - 3).choose (m - 4) := hmul
          _ ≤ 2 * ((m - 2) * (m - 3)) * (s - 3).choose (m - 4) := Nat.mul_le_mul_right _ hcmp
          _ = (m - 2) * (m - 3) * (2 * (s - 3).choose (m - 4)) := by ring)
        (Nat.mul_pos (by omega) (by omega))
    have hlo : 2 ^ (s - 3) ≤ 2 * s * (s - 3).choose (m - 4) := by
      calc 2 ^ (s - 3) ≤ s * (s - 3).choose (m - 2) := hmid_lo
        _ ≤ s * (2 * (s - 3).choose (m - 4)) := Nat.mul_le_mul_left s hrel
        _ = 2 * s * (s - 3).choose (m - 4) := by ring
    by_cases hν6 : ν = 6
    · subst hν6
      have h64 : (64 : ℕ).choose 32 = chF 64 32 := (chF_eq 64 32).symm
      have h61 : (61 : ℕ).choose 28 = chF 61 28 := (chF_eq 61 28).symm
      change ((64 - 1) * (32 - 2) * (32 - 2) * 2000) ^ 2 * (64 : ℕ).choose 32
        ≤ (61 : ℕ).choose 28 ^ 2
      rw [h64, h61]
      decide
    · have hν7 : 7 ≤ ν := by omega
      have hKeq : K = 10000 := ite_eq_right hν6
      rw [hKeq]
      have hkey : 4 * (s * m ^ 2 * 10000) ^ 2 * s ^ 2 ≤ 2 ^ (s - 6) := by
        have hm_le : m ≤ s := by omega
        have hlhs : 4 * (s * m ^ 2 * 10000) ^ 2 * s ^ 2 ≤ 2 ^ 29 * s ^ 8 := by
          have hc : 4 * 10000 ^ 2 ≤ 2 ^ 29 := by norm_num
          calc 4 * (s * m ^ 2 * 10000) ^ 2 * s ^ 2
              = (4 * 10000 ^ 2) * (s ^ 4 * m ^ 4) := by ring
            _ ≤ 2 ^ 29 * (s ^ 4 * s ^ 4) :=
                Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_le 4))
            _ = 2 ^ 29 * s ^ 8 := by ring
        refine hlhs.trans ?_
        rw [show s = 2 ^ ν by rfl, ← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by norm_num)
        have hlin : ∀ t : ℕ, 7 ≤ t → 29 + 8 * t + 6 ≤ 2 ^ t := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ u hu ih => rw [pow_succ]; omega
        have := hlin ν hν7
        omega
      have hlhs_f : ((s - 1) * (m - 2) * (m - 2) * 10000) ^ 2 * s.choose m
          ≤ (s * m ^ 2 * 10000) ^ 2 * s.choose m := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_left
        have h1 : (s - 1) * (m - 2) * (m - 2) ≤ s * m * m :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le s 1) (Nat.sub_le m 2)) (Nat.sub_le m 2)
        calc (s - 1) * (m - 2) * (m - 2) * 10000 ≤ s * m * m * 10000 := Nat.mul_le_mul_right _ h1
          _ = s * m ^ 2 * 10000 := by ring
      have hlo2 : (2 ^ (s - 3)) ^ 2 ≤ (2 * s * (s - 3).choose (m - 4)) ^ 2 :=
        Nat.pow_le_pow_left hlo 2
      have hpow_eq : 2 ^ (s - 6) * 2 ^ s = (2 ^ (s - 3)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have hchain : (4 * s ^ 2) * ((s * m ^ 2 * 10000) ^ 2 * s.choose m)
          ≤ (4 * s ^ 2) * ((s - 3).choose (m - 4) ^ 2) := by
        calc (4 * s ^ 2) * ((s * m ^ 2 * 10000) ^ 2 * s.choose m)
            = (4 * (s * m ^ 2 * 10000) ^ 2 * s ^ 2) * s.choose m := by ring
          _ ≤ (4 * (s * m ^ 2 * 10000) ^ 2 * s ^ 2) * 2 ^ s :=
              Nat.mul_le_mul_left _ hcs
          _ ≤ 2 ^ (s - 6) * 2 ^ s := Nat.mul_le_mul_right _ hkey
          _ = (2 ^ (s - 3)) ^ 2 := hpow_eq
          _ ≤ (2 * s * (s - 3).choose (m - 4)) ^ 2 := hlo2
          _ = (4 * s ^ 2) * ((s - 3).choose (m - 4) ^ 2) := by ring
      exact hlhs_f.trans (Nat.le_of_mul_le_mul_left hchain (by positivity))
  have h1 := Real.sqrt_le_sqrt
    (show (((2 ^ ν - 1) * (2 ^ (ν - 1) - 2) * (2 ^ (ν - 1) - 2) * K : ℕ) : ℝ) ^ 2
      * ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ)
      ≤ ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ) ^ 2 by exact_mod_cast hsq)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h1
  have hlhs_eq : ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ) * (K : ℝ)
      = (((2 ^ ν - 1) * (2 ^ (ν - 1) - 2) * (2 ^ (ν - 1) - 2) * K : ℕ) : ℝ) := by
    push_cast; ring
  have h1' : ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ)
      * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) * (K : ℝ)
      ≤ ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ) := by
    calc ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ)
            * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) * (K : ℝ)
        = (((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ) * (K : ℝ))
            * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) := by ring
      _ = (((2 ^ ν - 1) * (2 ^ (ν - 1) - 2) * (2 ^ (ν - 1) - 2) * K : ℕ) : ℝ)
            * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ) := by rw [hlhs_eq]
      _ ≤ ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ) := h1
  have hdiv : ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 2 : ℕ) * (2 ^ (ν - 1) - 2) : ℕ) : ℝ)
      * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ)
      ≤ (1 / (K : ℝ)) * ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hKpos]; exact h1'
  simpa only [K, apply_ite (fun x : ℕ => (x : ℝ)), Nat.cast_ofNat] using hdiv

private theorem nq_S_bound {s m e S R : ℕ} (hsm : s = 2 * m) (hm32 : 32 ≤ m) (hedef : e = m - 2)
    (hR : (s - 1).choose e ≤ s * R) (hS : S * (m + 2).choose m ≤ (s - 1).choose m) :
    (S : ℝ) ≤ (4 * (m : ℝ) / (((m : ℝ) + 2) * ((m : ℝ) - 1))) * (R : ℝ) := by
  have hsr : (s : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hsm
  have hmr : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
  have hch : 2 * (m + 2).choose m = (m + 2) * (m + 1) := by
    have h1 := Nat.choose_succ_right_eq (m + 2) m
    rw [show m + 2 - m = 2 by omega] at h1
    have h2 := Nat.choose_succ_right_eq (m + 2) (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, show m + 2 - (m + 1) = 1 by omega,
      Nat.choose_self, mul_one] at h2
    have h3 : (m + 2).choose m * 2 = (m + 2) * (m + 1) := by
      rw [← h1, ← h2, one_mul]
    linarith
  have hbase : S * (m + 2) * (m + 1) ≤ 2 * (s - 1).choose m := by
    calc S * (m + 2) * (m + 1) = 2 * (S * (m + 2).choose m) := by
          rw [show S * (m + 2) * (m + 1) = S * ((m + 2) * (m + 1)) by ring, ← hch]; ring
      _ ≤ 2 * (s - 1).choose m := Nat.mul_le_mul_left 2 hS
  have hR_r : ((s - 1).choose e : ℝ) ≤ 2 * (m : ℝ) * (R : ℝ) := by
    have : (((s - 1).choose e : ℕ) : ℝ) ≤ ((s * R : ℕ) : ℝ) := by exact_mod_cast hR
    push_cast at this; rw [hsr] at this; exact this
  have hi_true : (m - 1) * (s - 1).choose m = (m + 1) * (s - 1).choose e := by
    have i1 := Nat.choose_succ_right_eq (s - 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show s - 1 - (m - 1) = m by omega] at i1
    have i2 := Nat.choose_succ_right_eq (s - 1) e
    rw [show e + 1 = m - 1 by omega, show s - 1 - e = m + 1 by omega] at i2
    have hm_eq : (s - 1).choose m = (s - 1).choose (m - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) i1
    rw [hm_eq]
    calc (m - 1) * (s - 1).choose (m - 1) = (s - 1).choose (m - 1) * (m - 1) := by ring
      _ = (s - 1).choose e * (m + 1) := i2
      _ = (m + 1) * (s - 1).choose e := by ring
  have htr : ((m - 1 : ℕ) : ℝ) * ((s - 1).choose m : ℝ)
      = ((m : ℝ) + 1) * ((s - 1).choose e : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hi_true
    push_cast at this; exact this
  have hm1r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
    linarith
  rw [hm1r] at htr
  have hbr : (S : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ 2 * ((s - 1).choose m : ℝ) := by
    have : ((S * (m + 2) * (m + 1) : ℕ) : ℝ) ≤ ((2 * (s - 1).choose m : ℕ) : ℝ) := by
      exact_mod_cast hbase
    push_cast at this; exact this
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hSr : (S : ℝ) * (((m : ℝ) + 2) * ((m : ℝ) - 1)) ≤ 4 * (m : ℝ) * (R : ℝ) :=
    le_of_mul_le_mul_left (by nlinarith) hm1pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by nlinarith)]
  exact hSr

private theorem nq_C_bound {s m e R : ℕ} (hsm : s = 2 * m) (hm32 : 32 ≤ m) (hedef : e = m - 2)
    (hR : (s - 1).choose e ≤ s * R) :
    6 * ((s - 1).choose (e - 2) : ℝ)
      ≤ (6 * (s : ℝ) / (((m : ℝ) + 3) * ((m : ℝ) + 2))) * (e : ℝ) * ((e : ℝ) - 1) * (R : ℝ) := by
  have hmr : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
  have her : (e : ℝ) = (m : ℝ) - 2 := by
    have : (e : ℝ) + 2 = (m : ℝ) := by exact_mod_cast (by omega : e + 2 = m)
    linarith
  have i1 := Nat.choose_succ_right_eq (s - 1) (e - 1)
  rw [show e - 1 + 1 = e by omega, show s - 1 - (e - 1) = m + 2 by omega] at i1
  have i2 := Nat.choose_succ_right_eq (s - 1) (e - 2)
  rw [show e - 2 + 1 = e - 1 by omega, show s - 1 - (e - 2) = m + 3 by omega] at i2
  have hnat : (m + 2) * (m + 3) * (s - 1).choose (e - 2) = e * (e - 1) * (s - 1).choose e := by
    calc (m + 2) * (m + 3) * (s - 1).choose (e - 2)
        = (m + 2) * ((s - 1).choose (e - 2) * (m + 3)) := by ring
      _ = (m + 2) * ((s - 1).choose (e - 1) * (e - 1)) := by rw [← i2]
      _ = (e - 1) * ((s - 1).choose (e - 1) * (m + 2)) := by ring
      _ = (e - 1) * ((s - 1).choose e * e) := by rw [← i1]
      _ = e * (e - 1) * (s - 1).choose e := by ring
  have hcr : ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((s - 1).choose (e - 2) : ℝ)
      = (e : ℝ) * ((e : ℝ) - 1) * ((s - 1).choose e : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this
    have he1 : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
      have : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by exact_mod_cast (by omega : e - 1 + 1 = e)
      linarith
    rw [he1] at this; linarith
  have hRr : ((s - 1).choose e : ℝ) ≤ (s : ℝ) * (R : ℝ) := by exact_mod_cast hR
  have hden : (0 : ℝ) < ((m : ℝ) + 3) * ((m : ℝ) + 2) := by positivity
  rw [show 6 * (s : ℝ) / (((m : ℝ) + 3) * ((m : ℝ) + 2)) * (e : ℝ) * ((e : ℝ) - 1) * (R : ℝ)
    = 6 * ((e : ℝ) * ((e : ℝ) - 1) * ((s : ℝ) * (R : ℝ))) / (((m : ℝ) + 3) * ((m : ℝ) + 2)) by ring]
  rw [le_div_iff₀ hden]
  have hmulR : (e : ℝ) * ((e : ℝ) - 1) * ((s - 1).choose e : ℝ)
      ≤ (e : ℝ) * ((e : ℝ) - 1) * ((s : ℝ) * (R : ℝ)) :=
    mul_le_mul_of_nonneg_left hRr (by nlinarith)
  linarith

private theorem nq_C1_bound {s e : ℕ} (hs2 : 2 ≤ s) (he1 : 1 ≤ e) (_hes : e ≤ s - 1) :
    ((s - 2).choose (e - 1) : ℝ) ≤ (e : ℝ) / ((s : ℝ) - 1) * ((s - 1).choose e : ℝ) := by
  have hnat : (s - 1) * (s - 2).choose (e - 1) = e * (s - 1).choose e := by
    have := Nat.add_one_mul_choose_eq (s - 2) (e - 1)
    rw [show s - 2 + 1 = s - 1 by omega, show e - 1 + 1 = e by omega] at this
    linarith
  have hc := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hc
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    have : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast (by omega : s - 1 + 1 = s)
    linarith
  have hspos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  rw [hs1] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hspos]; linarith

private theorem nq_C2_bound {s e : ℕ} (hs3 : 3 ≤ s) (he2 : 2 ≤ e) :
    ((s - 3).choose (e - 2) : ℝ)
      ≤ ((e : ℝ) * ((e : ℝ) - 1)) / (((s : ℝ) - 1) * ((s : ℝ) - 2)) * ((s - 1).choose e : ℝ) := by
  have hnat : (s - 1) * (s - 2) * (s - 3).choose (e - 2) = e * (e - 1) * (s - 1).choose e := by
    have i1 := Nat.add_one_mul_choose_eq (s - 2) (e - 1)
    rw [show s - 2 + 1 = s - 1 by omega, show e - 1 + 1 = e by omega] at i1
    have i2 := Nat.add_one_mul_choose_eq (s - 3) (e - 2)
    rw [show s - 3 + 1 = s - 2 by omega, show e - 2 + 1 = e - 1 by omega] at i2
    calc (s - 1) * (s - 2) * (s - 3).choose (e - 2)
        = (s - 1) * ((s - 2) * (s - 3).choose (e - 2)) := by ring
      _ = (s - 1) * ((s - 2).choose (e - 1) * (e - 1)) := by rw [i2]
      _ = (e - 1) * ((s - 1) * (s - 2).choose (e - 1)) := by ring
      _ = (e - 1) * ((s - 1).choose e * e) := by rw [i1]
      _ = e * (e - 1) * (s - 1).choose e := by ring
  have hc := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hc
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    have : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast (by omega : s - 1 + 1 = s)
    linarith
  have hs2 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
    have : ((s - 2 : ℕ) : ℝ) + 2 = (s : ℝ) := by exact_mod_cast (by omega : s - 2 + 2 = s)
    linarith
  have he1 : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
    have : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by exact_mod_cast (by omega : e - 1 + 1 = e)
    linarith
  have hsr3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
  rw [hs1, hs2, he1] at hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by nlinarith)]; linarith

private theorem nq_thr_j1 {m err thr : ℝ} (hcase : m = 32 ∨ m = 64 ∨ m = 128 ∨ 256 ≤ m)
    (herr : (m = 32 → err = 1 / 2000) ∧ (m ≠ 32 → err = 1 / 10000))
    (hthr : (m = 32 → thr = 901 / 1000) ∧ (m = 64 → thr = 711 / 1000) ∧
      (128 ≤ m → thr = 609 / 1000)) :
    ((m - 2) / (2 * m - 1) + err) * (1 - 2 / (m - 2))
      + 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4)
      + 4 * m / ((m + 2) * (m - 1)) ≤ thr := by
  rcases hcase with rfl | rfl | rfl | h256
  · rw [herr.1 rfl, hthr.1 rfl]; norm_num
  · rw [herr.2 (by norm_num), hthr.2.1 rfl]; norm_num
  · rw [herr.2 (by norm_num), hthr.2.2 (by norm_num)]; norm_num
  · rw [herr.2 (by linarith), hthr.2.2 (by linarith)]
    have h1 : (m - 2) / (2 * m - 1) ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1nn : 0 ≤ (m - 2) / (2 * m - 1) + 1 / 10000 := by
      have : 0 ≤ (m - 2) / (2 * m - 1) := div_nonneg (by linarith) (by linarith)
      linarith
    have h2 : 1 - 2 / (m - 2) ≤ (1 : ℝ) := by
      have : 0 ≤ 2 / (m - 2) := div_nonneg (by norm_num) (by linarith)
      linarith
    have h2nn : 0 ≤ 1 - 2 / (m - 2) := by
      have : 2 / (m - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have h12 : ((m - 2) / (2 * m - 1) + 1 / 10000) * (1 - 2 / (m - 2)) ≤ 1 / 2 + 1 / 10000 := by
      calc ((m - 2) / (2 * m - 1) + 1 / 10000) * (1 - 2 / (m - 2))
          ≤ (1 / 2 + 1 / 10000) * 1 := mul_le_mul (by linarith) h2 h2nn (by norm_num)
        _ = 1 / 2 + 1 / 10000 := mul_one _
    have h3 : 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4) ≤ (12 / 256 : ℝ) := by
      have hr : (m - 3) / (m - 4) ≤ 253 / 252 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hrnn : 0 ≤ (m - 3) / (m - 4) := div_nonneg (by linarith) (by linarith)
      have ha : 6 * (2 * m) / ((m + 3) * (m + 2)) ≤ 12 / 259 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      calc 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4)
          = (6 * (2 * m) / ((m + 3) * (m + 2))) * ((m - 3) / (m - 4)) := by ring
        _ ≤ (12 / 259) * (253 / 252) := mul_le_mul ha hr hrnn (by norm_num)
        _ ≤ 12 / 256 := by norm_num
    have h4 : 4 * m / ((m + 2) * (m - 1)) ≤ 4 / 255 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith

private theorem nq_thr_j2 {m err thr : ℝ} (hcase : m = 32 ∨ m = 64 ∨ m = 128 ∨ 256 ≤ m)
    (herr : (m = 32 → err = 1 / 2000) ∧ (m ≠ 32 → err = 1 / 10000))
    (hthr : (m = 32 → thr = 901 / 1000) ∧ (m = 64 → thr = 711 / 1000) ∧
      (128 ≤ m → thr = 609 / 1000)) :
    ((1 / 4 + err : ℝ)
      + 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4)
      + 4 * m / ((m + 2) * (m - 1)) ≤ thr) ∧
    ((2 / (m - 2)) * (1 / 4 + err : ℝ)
      + 2 * (6 * (2 * m) / ((m + 3) * (m + 2))) * (m - 3) / (m - 4)
      + 4 * m / ((m + 2) * (m - 1)) ≤ thr) := by
  have hcase3 : m = 32 ∨ m = 64 ∨ 128 ≤ m := by
    rcases hcase with h | h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; linarith
    · right; right; linarith
  rcases hcase3 with rfl | rfl | hm128
  · rw [herr.1 rfl, hthr.1 rfl]; constructor <;> norm_num
  · rw [herr.2 (by norm_num), hthr.2.1 rfl]; constructor <;> norm_num
  · rw [herr.2 (by linarith), hthr.2.2 hm128]
    have h3 : 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4) ≤ (12 / 128 : ℝ) := by
      have hr : (m - 3) / (m - 4) ≤ 125 / 124 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hrnn : 0 ≤ (m - 3) / (m - 4) := div_nonneg (by linarith) (by linarith)
      have ha : 6 * (2 * m) / ((m + 3) * (m + 2)) ≤ 12 / 131 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      calc 6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4)
          = (6 * (2 * m) / ((m + 3) * (m + 2))) * ((m - 3) / (m - 4)) := by ring
        _ ≤ (12 / 131) * (125 / 124) := mul_le_mul ha hr hrnn (by norm_num)
        _ ≤ 12 / 128 := by norm_num
    have h4 : 4 * m / ((m + 2) * (m - 1)) ≤ 4 / 127 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    have h2e : 2 / (m - 2) ≤ 2 / 126 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    constructor
    · linarith
    · have h3' : 2 * (6 * (2 * m) / ((m + 3) * (m + 2))) * (m - 3) / (m - 4) ≤ 2 * (12 / 128) := by
        rw [show 2 * (6 * (2 * m) / ((m + 3) * (m + 2))) * (m - 3) / (m - 4)
          = 2 * (6 * (2 * m) / ((m + 3) * (m + 2)) * (m - 3) / (m - 4)) by ring]
        linarith
      linarith

private theorem nq_j1_finish {e Fc M S R α β err thr s : ℝ}
    (he30 : 30 ≤ e) (hR0 : 0 ≤ R) (hFc : Fc ≤ (e / (s - 1) + err) * R) (hS : S ≤ β * R)
    (hdc : Fc * (2 * (e - 2)) + M * (e * (e - 2)) ≤ α * e * (e - 1) * R)
    (hsum : (e / (s - 1) + err) * (1 - 2 / e) + α * (e - 1) / (e - 2) + β ≤ thr) :
    Fc + M + S ≤ thr * R := by
  have hfac : (M + Fc * (2 / e)) * (e * (e - 2)) = M * (e * (e - 2)) + Fc * (2 * (e - 2)) := by
    field_simp
  have hrhs : α * (e - 1) / (e - 2) * R * (e * (e - 2)) = α * e * (e - 1) * R := by
    have hne : e - 2 ≠ 0 := by linarith
    field_simp [hne]
  have hpos : 0 < e * (e - 2) := by nlinarith
  have hdiv : M + Fc * (2 / e) ≤ α * (e - 1) / (e - 2) * R := by nlinarith
  have hcoeff_nn : 0 ≤ 1 - 2 / e := by
    have : 2 / e ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  have hFc_mul : Fc * (1 - 2 / e) ≤ (e / (s - 1) + err) * (1 - 2 / e) * R := by
    have := mul_le_mul_of_nonneg_right hFc hcoeff_nn; linarith
  have hsum_R := mul_le_mul_of_nonneg_right hsum hR0
  have hFrw : Fc - Fc * (2 / e) = Fc * (1 - 2 / e) := by ring
  linarith

private theorem nq_j2_finish {e Fc M S R α β err thr t : ℝ}
    (he30 : 30 ≤ e) (hFc0 : 0 ≤ Fc) (hR0 : 0 ≤ R) (hα0 : 0 ≤ α)
    (hFc : Fc ≤ (1 / 4 + err) * R) (hS : S ≤ β * R)
    (hend1 : (1 / 4 + err) + α * (e - 1) / (e - 2) + β ≤ thr)
    (hend2 : (2 / e) * (1 / 4 + err) + 2 * α * (e - 1) / (e - 2) + β ≤ thr)
    (ht_lo : e / 2 - 1 ≤ t) (ht_hi : t ≤ e - 2)
    (hM' : M * (e * t) + Fc * (2 * t * (e - 2 - t)) ≤ (α * (e - 1) * R) * e) :
    Fc + M + S ≤ thr * R := by
  have htpos : 0 < t := by linarith
  have hepos : 0 < e := by linarith
  have hfac : (M + Fc * (2 * (e - 2 - t) / e)) * t * e
      = M * (e * t) + Fc * (2 * t * (e - 2 - t)) := by field_simp
  have hdiv : M + Fc * (2 * (e - 2 - t) / e) ≤ α * (e - 1) * R / t := by
    rw [le_div_iff₀ htpos]; nlinarith
  have hFrw : Fc - Fc * (2 * (e - 2 - t) / e) = (Fc / e) * (2 * t - (e - 4)) := by
    field_simp; ring
  have hFM : Fc + M ≤ (Fc / e) * (2 * t - (e - 4)) + α * (e - 1) * R / t := by linarith
  have hB0 : 0 ≤ α * (e - 1) * R := mul_nonneg (mul_nonneg hα0 (by linarith)) hR0
  have hconv := affine_inv_max (Fc / e) (α * (e - 1) * R) (e - 2) t (e - 2) (e / 2 - 1)
    (div_nonneg hFc0 hepos.le) hB0 (by linarith) ht_lo ht_hi
  have hconv' : (Fc / e) * (2 * t - (e - 4)) + α * (e - 1) * R / t
      ≤ max ((Fc / e) * (2 * (e - 2) - (e - 4)) + α * (e - 1) * R / (e - 2))
            ((Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + α * (e - 1) * R / (e / 2 - 1)) := by
    simpa only [show e - 2 - 2 = e - 4 by ring] using hconv
  have h1 : (Fc / e) * (2 * (e - 2) - (e - 4)) + α * (e - 1) * R / (e - 2) + S ≤ thr * R := by
    have hf1 : (Fc / e) * (2 * (e - 2) - (e - 4)) = Fc := by field_simp; ring
    have hb1 : α * (e - 1) * R / (e - 2) = (α * (e - 1) / (e - 2)) * R := by ring
    rw [hf1, hb1]; nlinarith
  have h2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + α * (e - 1) * R / (e / 2 - 1) + S ≤ thr * R := by
    have hf2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) = (2 / e) * Fc := by field_simp; ring
    have hb2 : α * (e - 1) * R / (e / 2 - 1) = (2 * α * (e - 1) / (e - 2)) * R := by
      have : e - 2 ≠ 0 := by linarith
      field_simp
    rw [hf2, hb2]
    have h2e_nn : 0 ≤ 2 / e := div_nonneg (by norm_num) hepos.le
    have hFc2 : (2 / e) * Fc ≤ (2 / e) * (1 / 4 + err) * R := by
      have := mul_le_mul_of_nonneg_left hFc h2e_nn; linarith
    have hend2R := mul_le_mul_of_nonneg_right hend2 hR0
    linarith
  rcases le_max_iff.mp hconv' with ha | hb <;> linarith

private theorem nq_j2_core {e j Fc M S L R : ℕ} {α β err thr : ℝ}
    (he30 : 30 ≤ e) (hj2 : 2 ≤ j) (hje : j + 1 ≤ e) (hα0 : 0 ≤ α)
    (hLr : (L : ℝ) ≤ (Fc : ℝ) + (M : ℝ) + (S : ℝ))
    (hFc_le : (Fc : ℝ) ≤ (1 / 4 + err) * (R : ℝ))
    (hS_bound : (S : ℝ) ≤ β * (R : ℝ))
    (hend1 : (1 / 4 + err) + α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β ≤ thr)
    (hend2 : (2 / (e : ℝ)) * (1 / 4 + err) + 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β ≤ thr)
    (hdcr : (Fc : ℝ) * (2 * ((j * (e - j) - j : ℕ) : ℝ))
      + (M : ℝ) * ((e : ℝ) * ((e - 1 - min j (e - j) : ℕ) : ℝ))
      ≤ α * (e : ℝ) * ((e : ℝ) - 1) * (R : ℝ)) :
    (L : ℝ) ≤ thr * (R : ℝ) := by
  by_cases hcase : 2 * j ≤ e
  · rw [min_eq_left (by omega)] at hdcr
    have hjt : j * (e - j) - j = j * (e - 1 - j) := by
      calc j * (e - j) - j = j * (e - j) - j * 1 := by rw [mul_one]
        _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
        _ = j * (e - 1 - j) := by congr 1; omega
    rw [hjt] at hdcr
    have htr : ((e - 1 - j : ℕ) : ℝ) = (e : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.cast_mul, htr] at hdcr
    have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    have h2jr : 2 * (j : ℝ) ≤ (e : ℝ) := by exact_mod_cast hcase
    have hle : 2 * ((e : ℝ) - 1 - (j : ℝ)) * ((e : ℝ) - 2 - ((e : ℝ) - 1 - (j : ℝ)))
        ≤ 2 * ((j : ℝ) * ((e : ℝ) - 1 - (j : ℝ))) := by nlinarith only [hjr, h2jr]
    have hM' : (M : ℝ) * ((e : ℝ) * ((e : ℝ) - 1 - (j : ℝ)))
        + (Fc : ℝ) * (2 * ((e : ℝ) - 1 - (j : ℝ)) * ((e : ℝ) - 2 - ((e : ℝ) - 1 - (j : ℝ))))
        ≤ (α * ((e : ℝ) - 1) * (R : ℝ)) * (e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) Fc)
      linarith only [hdcr, this]
    exact hLr.trans (nq_j2_finish (t := (e : ℝ) - 1 - (j : ℝ))
      (by exact_mod_cast he30) (Nat.cast_nonneg Fc) (Nat.cast_nonneg R) hα0
      hFc_le hS_bound hend1 hend2 (by linarith only [h2jr]) (by linarith only [hjr]) hM')
  · rw [min_eq_right (by omega)] at hdcr
    have hjt : j * (e - j) - j = j * (e - j - 1) := by
      calc j * (e - j) - j = j * (e - j) - j * 1 := by rw [mul_one]
        _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
    rw [hjt] at hdcr
    have htr : ((e - 1 - (e - j) : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [show e - 1 - (e - j) = j - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    have hrem : ((e - j - 1 : ℕ) : ℝ) = (e : ℝ) - (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [Nat.cast_mul, htr, hrem] at hdcr
    have h2jr : (e : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (by omega : e < 2 * j)
    have hjer : (j : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hje
    have hle : 2 * ((j : ℝ) - 1) * ((e : ℝ) - 2 - ((j : ℝ) - 1))
        ≤ 2 * ((j : ℝ) * ((e : ℝ) - (j : ℝ) - 1)) := by nlinarith only [h2jr, hjer]
    have hM' : (M : ℝ) * ((e : ℝ) * ((j : ℝ) - 1))
        + (Fc : ℝ) * (2 * ((j : ℝ) - 1) * ((e : ℝ) - 2 - ((j : ℝ) - 1)))
        ≤ (α * ((e : ℝ) - 1) * (R : ℝ)) * (e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) Fc)
      linarith only [hdcr, this]
    exact hLr.trans (nq_j2_finish (t := (j : ℝ) - 1)
      (by exact_mod_cast he30) (Nat.cast_nonneg Fc) (Nat.cast_nonneg R) hα0
      hFc_le hS_bound hend1 hend2 (by linarith only [h2jr]) (by linarith only [hjer]) hM')

private theorem numeric_quotient_gen {ν j Fc M S L R : ℕ}
    (hν : 6 ≤ ν) (hj1 : 1 ≤ j) (hje : j + 1 ≤ 2 ^ (ν - 1) - 2)
    (hR : (2 ^ ν - 1).choose (2 ^ (ν - 1) - 2) ≤ 2 ^ ν * R)
    (hF1 : j = 1 → ((2 ^ ν * Fc : ℕ) : ℝ)
      ≤ ((2 ^ ν - 2).choose (2 ^ (ν - 1) - 3) : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * ((2 ^ (ν - 1) - 2 : ℕ) : ℝ)
          * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ))
    (hF2 : 2 ≤ j → ((2 ^ ν * Fc : ℕ) : ℝ)
      ≤ ((2 ^ ν - 3).choose (2 ^ (ν - 1) - 4) : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * (((2 ^ (ν - 1) - 3) * (2 ^ (ν - 1) - 3) : ℕ) : ℝ)
          * Real.sqrt ((2 ^ ν).choose (2 ^ (ν - 1)) : ℝ))
    (hS : S * (2 ^ (ν - 1) + 2).choose (2 ^ (ν - 1)) ≤ (2 ^ ν - 1).choose (2 ^ (ν - 1)))
    (hdc : Fc * (2 * (j * (2 ^ (ν - 1) - 2 - j) - j))
      + M * ((2 ^ (ν - 1) - 2) * (2 ^ (ν - 1) - 3 - min j (2 ^ (ν - 1) - 2 - j)))
      ≤ 2 * 3 * (2 ^ ν - 1).choose (2 ^ (ν - 1) - 4))
    (hL : L ≤ Fc + M + S) :
    1000 * L ≤ (if ν = 6 then 901 else if ν = 7 then 711 else 609) * R := by
  have hsm : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
    calc 2 ^ ν = 2 ^ ((ν - 1) + 1) := by rw [show (ν - 1) + 1 = ν by omega]
      _ = 2 * 2 ^ (ν - 1) := by rw [pow_succ, mul_comm]
  have hm32 : 32 ≤ 2 ^ (ν - 1) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have herr_step := sq_err_quotient_bound hν
  generalize hs_eq : 2 ^ ν = s at hR hF1 hF2 hS hdc hsm herr_step ⊢
  generalize hm_eq : 2 ^ (ν - 1) = m at hje hR hF1 hF2 hS hdc hsm hm32 herr_step ⊢
  generalize he_eq : m - 2 = e at hje hR hF1 hdc ⊢
  have he30 : 30 ≤ e := by omega
  have hsr : (s : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hsm
  have her : (e : ℝ) = (m : ℝ) - 2 := by
    have : (e : ℝ) + 2 = (m : ℝ) := by exact_mod_cast (by omega : e + 2 = m)
    linarith
  have hmr : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
  have hsposR : (0 : ℝ) < (s : ℝ) := by linarith
  have hS_bound := nq_S_bound hsm hm32 he_eq.symm hR hS
  have hC_bound := nq_C_bound hsm hm32 he_eq.symm hR
  set err : ℝ := 1 / (if ν = 6 then 2000 else 10000 : ℝ)
  have herr_nn : 0 ≤ err := by dsimp only [err]; split_ifs <;> norm_num
  have herr_raw : ((s - 1 : ℕ) : ℝ) * ((e * e : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ)
      ≤ err * ((s - 1).choose e : ℝ) := by
    rw [he_eq, show m - 4 = e - 2 by omega] at herr_step
    have h3 : ((s - 3).choose (e - 2) : ℝ) ≤ ((s - 1).choose e : ℝ) := by
      exact_mod_cast choose_sub_two_le (by omega) (by omega)
    have hmul := mul_le_mul_of_nonneg_left h3 herr_nn
    exact herr_step.trans hmul
  have hRr : ((s - 1).choose e : ℝ) ≤ (s : ℝ) * (R : ℝ) := by exact_mod_cast hR
  have hLr : (L : ℝ) ≤ (Fc : ℝ) + (M : ℝ) + (S : ℝ) := by exact_mod_cast hL
  set α : ℝ := 6 * (s : ℝ) / (((m : ℝ) + 3) * ((m : ℝ) + 2))
  set β : ℝ := 4 * (m : ℝ) / (((m : ℝ) + 2) * ((m : ℝ) - 1))
  set thr : ℝ := (if ν = 6 then 901 else if ν = 7 then 711 else 609 : ℕ) / 1000
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hm_case : (m : ℝ) = 32 ∨ (m : ℝ) = 64 ∨ (m : ℝ) = 128 ∨ 256 ≤ (m : ℝ) := by
    by_cases h6 : ν = 6
    · left; subst h6; norm_num at hm_eq; exact_mod_cast hm_eq.symm
    · by_cases h7 : ν = 7
      · right; left; subst h7; norm_num at hm_eq; exact_mod_cast hm_eq.symm
      · by_cases h8 : ν = 8
        · right; right; left; subst h8; norm_num at hm_eq; exact_mod_cast hm_eq.symm
        · right; right; right
          have : 256 ≤ m := by
            rw [← hm_eq]
            calc 256 = 2 ^ 8 := by norm_num
              _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
  have h6_iff : ν = 6 ↔ (m : ℝ) = 32 := by
    constructor
    · intro h6; subst h6; norm_num at hm_eq; exact_mod_cast hm_eq.symm
    · intro h32
      have hmn : m = 32 := by exact_mod_cast h32
      by_contra hne
      have : 64 ≤ m := by
        rw [← hm_eq]
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have herr_map : ((m : ℝ) = 32 → err = 1 / 2000) ∧ ((m : ℝ) ≠ 32 → err = 1 / 10000) := by
    refine ⟨fun h32 => ?_, fun hne => ?_⟩
    · simp only [err, ite_eq_left (h6_iff.mpr h32)]
    · simp only [err, ite_eq_right (mt h6_iff.mp hne)]
  have hthr_map : ((m : ℝ) = 32 → thr = 901 / 1000) ∧ ((m : ℝ) = 64 → thr = 711 / 1000) ∧
      (128 ≤ (m : ℝ) → thr = 609 / 1000) := by
    refine ⟨fun h32 => ?_, fun h64 => ?_, fun h128 => ?_⟩
    · simp only [thr, ite_eq_left (h6_iff.mpr h32)]; norm_num
    · have hmn : m = 64 := by exact_mod_cast h64
      have h6 : ν ≠ 6 := mt h6_iff.mp (by linarith)
      have h7 : ν = 7 := by
        by_contra hne
        have : 128 ≤ m := by
          rw [← hm_eq]
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ (ν - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp only [thr, ite_eq_right h6, ite_eq_left h7]; norm_num
    · have hmn : 128 ≤ m := by exact_mod_cast h128
      have h6 : ν ≠ 6 := by intro h; subst h; norm_num at hm_eq; omega
      have h7 : ν ≠ 7 := by intro h; subst h; norm_num at hm_eq; omega
      simp only [thr, ite_eq_right h6, ite_eq_right h7]; norm_num
  have hgoal : (L : ℝ) ≤ thr * (R : ℝ) := by
    by_cases hj1eq : j = 1
    · subst hj1eq
      have hC1 := nq_C1_bound (s := s) (e := e) (by omega) (by omega) (by omega)
      have hFc_le : (Fc : ℝ) ≤ ((e : ℝ) / ((s : ℝ) - 1) + err) * (R : ℝ) := by
        have hFraw := hF1 rfl
        rw [show m - 3 = e - 1 by omega] at hFraw
        push_cast at hFraw
        have hle_e : (e : ℝ) ≤ ((e * e : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : e ≤ e * e)
        have hsq0 : 0 ≤ ((s - 1 : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ) := by positivity
        have herr1 : ((s - 1 : ℕ) : ℝ) * (e : ℝ) * Real.sqrt (s.choose m : ℝ)
            ≤ err * ((s - 1).choose e : ℝ) := by
          have := mul_le_mul_of_nonneg_left hle_e hsq0; linarith
        have h1 : (e : ℝ) / ((s : ℝ) - 1) * ((s - 1).choose e : ℝ)
            ≤ (e : ℝ) / ((s : ℝ) - 1) * ((s : ℝ) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hRr (div_nonneg (Nat.cast_nonneg e) (by linarith))
        have h2 : err * ((s - 1).choose e : ℝ) ≤ err * ((s : ℝ) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hRr herr_nn
        have hcomb : (s : ℝ) * (Fc : ℝ) ≤ ((e : ℝ) / ((s : ℝ) - 1) + err) * ((s : ℝ) * (R : ℝ)) := by
          linarith
        exact le_of_mul_le_mul_left (by linarith : (s : ℝ) * (Fc : ℝ) ≤ (s : ℝ) * (((e : ℝ) / ((s : ℝ) - 1) + err) * (R : ℝ))) hsposR
      have hdcr : (Fc : ℝ) * (2 * ((e : ℝ) - 2)) + (M : ℝ) * ((e : ℝ) * ((e : ℝ) - 2))
          ≤ α * (e : ℝ) * ((e : ℝ) - 1) * (R : ℝ) := by
        rw [show m - 3 = e - 1 by omega, show m - 4 = e - 2 by omega,
          show 1 * (e - 1) - 1 = e - 2 by omega,
          show e - 1 - min 1 (e - 1) = e - 2 by omega] at hdc
        have hraw : ((Fc * (2 * (e - 2)) + M * (e * (e - 2)) : ℕ) : ℝ)
            ≤ ((2 * 3 * (s - 1).choose (e - 2) : ℕ) : ℝ) := by exact_mod_cast hdc
        push_cast at hraw
        have he2r : ((e - 2 : ℕ) : ℝ) = (e : ℝ) - 2 := by
          have : ((e - 2 : ℕ) : ℝ) + 2 = (e : ℝ) := by exact_mod_cast (by omega : e - 2 + 2 = e)
          linarith
        rw [he2r] at hraw; linarith
      have hsum_j1 : ((e : ℝ) / ((s : ℝ) - 1) + err) * (1 - 2 / (e : ℝ))
          + α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β ≤ thr := by
        have h := nq_thr_j1 hm_case herr_map hthr_map
        dsimp only [α, β]; rw [hsr, her]
        have hr1 : (m : ℝ) - 2 - 1 = (m : ℝ) - 3 := by ring
        have hr2 : (m : ℝ) - 2 - 2 = (m : ℝ) - 4 := by ring
        rw [hr1, hr2]; exact h
      exact hLr.trans (nq_j1_finish (by exact_mod_cast he30) (Nat.cast_nonneg R)
        hFc_le hS_bound hdcr hsum_j1)
    · have hj2 : 2 ≤ j := by omega
      have hC2 := nq_C2_bound (s := s) (e := e) (by omega) (by omega)
      have hFc_le : (Fc : ℝ) ≤ (1 / 4 + err) * (R : ℝ) := by
        have hFraw := hF2 hj2
        rw [show m - 3 = e - 1 by omega, show m - 4 = e - 2 by omega] at hFraw
        push_cast at hFraw
        have hle_e : (((e - 1) * (e - 1) : ℕ) : ℝ) ≤ ((e * e : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (Nat.sub_le e 1) (Nat.sub_le e 1)
        have hsq0 : 0 ≤ ((s - 1 : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ) := by positivity
        have herr2 : ((s - 1 : ℕ) : ℝ) * (((e - 1) * (e - 1) : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ)
            ≤ err * ((s - 1).choose e : ℝ) := by
          have := mul_le_mul_of_nonneg_left hle_e hsq0; linarith
        have hq_le : ((e : ℝ) * ((e : ℝ) - 1)) / (((s : ℝ) - 1) * ((s : ℝ) - 2)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num), hsr, her]; nlinarith
        have h1 : ((e : ℝ) * ((e : ℝ) - 1)) / (((s : ℝ) - 1) * ((s : ℝ) - 2)) * ((s - 1).choose e : ℝ)
            ≤ (1 / 4 : ℝ) * ((s : ℝ) * (R : ℝ)) := by
          calc ((e : ℝ) * ((e : ℝ) - 1)) / (((s : ℝ) - 1) * ((s : ℝ) - 2)) * ((s - 1).choose e : ℝ)
              ≤ (1 / 4 : ℝ) * ((s - 1).choose e : ℝ) := mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _)
            _ ≤ (1 / 4 : ℝ) * ((s : ℝ) * (R : ℝ)) := mul_le_mul_of_nonneg_left hRr (by norm_num)
        have h2 : err * ((s - 1).choose e : ℝ) ≤ err * ((s : ℝ) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hRr herr_nn
        have hcomb : (s : ℝ) * (Fc : ℝ) ≤ (s : ℝ) * ((1 / 4 + err) * (R : ℝ)) := by
          have hFraw' : (s : ℝ) * (Fc : ℝ) ≤ ((s - 3).choose (e - 2) : ℝ)
              + ((s - 1 : ℕ) : ℝ) * (((e - 1) * (e - 1) : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ) := by
            rw [Nat.cast_mul]; exact hFraw
          calc (s : ℝ) * (Fc : ℝ)
              ≤ ((s - 3).choose (e - 2) : ℝ)
                  + ((s - 1 : ℕ) : ℝ) * (((e - 1) * (e - 1) : ℕ) : ℝ) * Real.sqrt (s.choose m : ℝ) :=
                  hFraw'
            _ ≤ (1 / 4 : ℝ) * ((s : ℝ) * (R : ℝ)) + err * ((s : ℝ) * (R : ℝ)) := by linarith
            _ = (s : ℝ) * ((1 / 4 + err) * (R : ℝ)) := by ring
        exact le_of_mul_le_mul_left hcomb hsposR
      have ⟨hend1, hend2⟩ : ((1 / 4 + err) + α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β ≤ thr) ∧
          ((2 / (e : ℝ)) * (1 / 4 + err) + 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β ≤ thr) := by
        have h := nq_thr_j2 hm_case herr_map hthr_map
        have hr1 : (m : ℝ) - 2 - 1 = (m : ℝ) - 3 := by ring
        have hr2 : (m : ℝ) - 2 - 2 = (m : ℝ) - 4 := by ring
        constructor
        · dsimp only [α, β]; rw [hsr, her, hr1, hr2]; exact h.1
        · dsimp only [α, β]; rw [hsr, her, hr1, hr2]; exact h.2
      rw [show m - 3 = e - 1 by omega, show m - 4 = e - 2 by omega] at hdc
      have hdcr : (Fc : ℝ) * (2 * ((j * (e - j) - j : ℕ) : ℝ))
          + (M : ℝ) * ((e : ℝ) * ((e - 1 - min j (e - j) : ℕ) : ℝ))
          ≤ α * (e : ℝ) * ((e : ℝ) - 1) * (R : ℝ) := by
        have hraw : ((Fc * (2 * (j * (e - j) - j)) + M * (e * (e - 1 - min j (e - j))) : ℕ) : ℝ)
            ≤ ((2 * 3 * (s - 1).choose (e - 2) : ℕ) : ℝ) := Nat.cast_le.mpr hdc
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hraw
        linarith only [hraw, hC_bound]
      exact nq_j2_core he30 hj2 hje hα0 hLr hFc_le hS_bound hend1 hend2 hdcr
  have h1000 : (1000 : ℝ) * (L : ℝ)
      ≤ ((if ν = 6 then 901 else if ν = 7 then 711 else 609 : ℕ) : ℝ) * (R : ℝ) := by
    have hthr_mul : 1000 * thr
        = ((if ν = 6 then 901 else if ν = 7 then 711 else 609 : ℕ) : ℝ) := by
      dsimp only [thr]; ring
    rw [← hthr_mul]; linarith only [hgoal]
  exact_mod_cast h1000

/-! ## 4. Main Theorems: Theorem Q for all `s = 2^ν ≥ 64` -/

section MainQ

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Theorem Q (general form, given `IL₃`):** punctured quotient `D = μ_s \ {1}` rigidity at
rate `1/2`, all `s = 2^ν ≥ 64` (`ν ≥ 6`), with exact ratios `0.901 / 0.711 / 0.609`. -/
theorem theoremQ_of_ilBound {ζ : F} (ν : ℕ) (hν : 6 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν))
    (hIL : ∀ u' : F → F, ILBound (muSet ζ (2 ^ ν)) (synd (muSet ζ (2 ^ ν)) u') 3) :
    let s := 2 ^ ν
    let D := (muSet ζ s).erase 1
    let m := s / 2
    let e := s / 2 - 2
    let R := R_Q s
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) → L.card ≤ R) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) ∧ L.card = R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) →
      ¬ HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅ →
      1000 * L.card ≤ (if ν = 6 then 901 else if ν = 7 then 711 else 609) * R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) →
      L.card = R →
      HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅) := by
  set s := 2 ^ ν
  set m := s / 2
  set e := s / 2 - 2
  set R := R_Q s
  have hm_eq : m = 2 ^ (ν - 1) := by
    calc m = 2 ^ ((ν - 1) + 1) / 2 := by rw [show (ν - 1) + 1 = ν by omega]
      _ = 2 ^ (ν - 1) := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hs64 : 64 ≤ s := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have he_even : Even e := by
    have hm_even : Even m := by
      rw [hm_eq]; exact Nat.even_pow.mpr ⟨even_two, by omega⟩
    obtain ⟨t, ht⟩ := hm_even
    exact ⟨t - 1, by omega⟩
  have h2e_eq : 2 ^ (ν - 1) - 2 = e := by omega
  have hR_lo : (s - 1).choose (2 ^ (ν - 1) - 2) ≤ s * R := by
    rw [← hm_eq]; exact choose_le_mul_R_Q (by omega)
  have hR_pos : 0 < R := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.choose_pos (by omega : 2 ^ (ν - 1) - 2 ≤ s - 1)) hR_lo)
  have hratio_lt : (if ν = 6 then 901 else if ν = 7 then 711 else 609) < 1000 := by
    split_ifs <;> norm_num
  have hsm_eq : s = 2 * m := by
    rw [hm_eq]; change 2 ^ ν = 2 * 2 ^ (ν - 1)
    conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
  have hnonrat : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u m p) →
      ¬ HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅ →
      1000 * L.card ≤ (if ν = 6 then 901 else if ν = 7 then 711 else 609) * R := by
    intro u L hL hnr
    have hcore := r1_core_punctured hζ (m := m) (by omega) (by omega) u 3 hIL L hL
    have he_eq : s - m - 2 = e := by
      calc s - m - 2 = 2 * m - m - 2 := by rw [hsm_eq]
        _ = m - 2 := by rw [two_mul, Nat.add_sub_cancel]
        _ = e := rfl
    dsimp only at hcore
    rw [he_eq] at hcore
    rcases hcore with hS | ⟨hrat, _⟩ | ⟨_, j, z0, Fc, M, S, hj1, hje, hLc, hS, hFcase, hdc⟩
    · refine numeric_quotient_gen (ν := ν) (j := 1) (Fc := 0) (M := 0) (S := L.card) (L := L.card)
        (R := R) hν le_rfl (by rw [h2e_eq]; omega) hR_lo ?_ ?_ ?_ ?_ (by simp)
      · intro _; simp only [mul_zero, Nat.cast_zero]; positivity
      · intro h; omega
      · rw [← hm_eq]; exact hS
      · simp
    · exact absurd hrat hnr
    · refine numeric_quotient_gen (ν := ν) (j := j) (Fc := Fc) (M := M) (S := S) (L := L.card)
        (R := R) hν hj1 (by rw [h2e_eq]; omega) hR_lo ?_ ?_ (by rw [← hm_eq]; exact hS)
        (by rw [← hm_eq]; exact hdc) hLc
      · intro hj1eq
        rcases hFcase with ⟨_, y0, hy0, hFc⟩ | ⟨h2, _⟩
        · set B1r : ℝ := (((s - 2).choose (e - 1) : ℝ)
              + ((s - 1 : ℕ) : ℝ) * (e : ℝ) * Real.sqrt (s.choose m : ℝ)) / (s : ℝ)
          have hB1 := card_avoid_anchor1_le (e := e) hζ (by omega) (by omega) (Nat.floor B1r)
            (fun a ha r hr => by
              refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
              have hcnt := cnt_erase_two_le_sharp (ν := ν) (t := e - 1) ha (by omega) hr
              rw [show e - 1 + 1 = e by omega, ← hm_eq, Nat.cast_mul] at hcnt
              rw [mul_comm]
              simpa only [s, m] using hcnt) hy0 z0
          have hle_fl := hFc.trans hB1
          have hr1 : ((s * Fc : ℕ) : ℝ) ≤ (s : ℝ) * (Nat.floor B1r : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left s hle_fl
          have hfl := Nat.floor_le (by dsimp only [B1r]; positivity : 0 ≤ B1r)
          have hfin : (s : ℝ) * (Nat.floor B1r : ℝ) ≤ ((s - 2).choose (e - 1) : ℝ)
              + ((s - 1 : ℕ) : ℝ) * (e : ℝ) * Real.sqrt (s.choose m : ℝ) := by
            have := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ (s : ℝ))
            dsimp only [B1r] at this
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have := hr1.trans hfin
          rw [show 2 ^ (ν - 1) - 3 = e - 1 by omega, show 2 ^ (ν - 1) - 2 = e by omega,
            ← hm_eq]
          exact this
        · omega
      · intro hj2
        rcases hFcase with ⟨h1, _⟩ | ⟨_, y0, hy0, y1, hy1, hne, hFc⟩
        · omega
        · set B2r : ℝ := (((s - 3).choose (e - 2) : ℝ)
              + ((s - 1 : ℕ) : ℝ) * (((e - 1) * (e - 1) : ℕ) : ℝ)
                * Real.sqrt (s.choose m : ℝ)) / (s : ℝ)
          have hB2 := card_avoid_anchor2_le (e := e) hζ (by omega) (by omega) (Nat.floor B2r)
            (fun a ha b hb hab r hr => by
              refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
              have hcnt := cnt_erase_three_le_sharp (ν := ν) (t := e - 2) ha hb hab (by omega) hr
              rw [show e - 2 + 1 = e - 1 by omega, ← hm_eq, Nat.cast_mul] at hcnt
              rw [mul_comm]
              simpa only [s, m] using hcnt) hy0 hy1 hne z0
          have hle_fl := hFc.trans hB2
          have hr1 : ((s * Fc : ℕ) : ℝ) ≤ (s : ℝ) * (Nat.floor B2r : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left s hle_fl
          have hfl := Nat.floor_le (by dsimp only [B2r]; positivity : 0 ≤ B2r)
          have hfin : (s : ℝ) * (Nat.floor B2r : ℝ) ≤ ((s - 3).choose (e - 2) : ℝ)
              + ((s - 1 : ℕ) : ℝ) * (((e - 1) * (e - 1) : ℕ) : ℝ)
                * Real.sqrt (s.choose m : ℝ) := by
            have := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ (s : ℝ))
            dsimp only [B2r] at this
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          have := hr1.trans hfin
          rw [show 2 ^ (ν - 1) - 4 = e - 2 by omega, show 2 ^ (ν - 1) - 3 = e - 1 by omega,
            ← hm_eq]
          exact this
  have hle : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u m p) →
      L.card ≤ R := by
    intro u L hL
    by_cases hnr : HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅
    · have hcore := r1_core_punctured hζ (m := m) (by omega) (by omega) u 3 hIL L hL
      have he_eq : s - m - 2 = e := by
        calc s - m - 2 = 2 * m - m - 2 := by rw [hsm_eq]
          _ = m - 2 := by rw [two_mul, Nat.add_sub_cancel]
          _ = e := rfl
      dsimp only at hcore
      rw [he_eq] at hcore
      rcases hcore with hS | ⟨_, z0, hz⟩ | ⟨hnr', _⟩
      · have h1000 := numeric_quotient_gen (ν := ν) (j := 1) (Fc := 0) (M := 0) (S := L.card)
          (L := L.card) (R := R) hν le_rfl (by rw [h2e_eq]; omega) hR_lo
          (fun _ => by simp only [mul_zero, Nat.cast_zero]; positivity)
          (fun h => by omega) (by rw [← hm_eq]; exact hS)
          (by simp) (by simp)
        nlinarith
      · exact hz.trans (card_avoid_class_le_RQ hζ (by omega) he_even z0)
      · exact absurd hnr hnr'
    · have h1000 := hnonrat u L hL hnr
      nlinarith
  have hatt : ∃ (u : F → F) (L : Finset F[X]),
      (∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u m p) ∧ L.card = R := by
    obtain ⟨r, hr, hreq⟩ := exists_argmax_R_Q (by omega : 0 < s)
    have hs_ev : Even s := ⟨m, by omega⟩
    obtain ⟨u, L, hL, hcard⟩ := attained_punctured hζ (by omega) hs_ev he_even r hr
    exact ⟨u, L, hL, hcard.trans hreq⟩
  refine ⟨hle, hatt, hnonrat, fun u L hL hReq => ?_⟩
  by_contra hnr
  have h1000 := hnonrat u L hL hnr
  nlinarith

/-- **Theorem Q in characteristic `0`, all `s = 2^ν ≥ 64`.** -/
theorem theoremQ_charZero [CharZero F] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let s := 2 ^ ν
    let D := (muSet ζ s).erase 1
    let m := s / 2
    let e := s / 2 - 2
    let R := R_Q s
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) → L.card ≤ R) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) ∧ L.card = R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) →
      ¬ HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅ →
      1000 * L.card ≤ (if ν = 6 then 901 else if ν = 7 then 711 else 609) * R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem D u m p) →
      L.card = R →
      HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅) :=
  theoremQ_of_ilBound ν hν hζ (fun _ =>
    ilBound_charZero ν (muSet ζ (2 ^ ν)) (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

/-- **Theorem Q in characteristic `p > 12^(s/2)`, all `s = 2^ν ≥ 64`.** -/
theorem theoremQ_of_charP (p : ℕ) [CharP F p] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let s := 2 ^ ν
    let D := (muSet ζ s).erase 1
    let m := s / 2
    let e := s / 2 - 2
    let R := R_Q s
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem D u m q) → L.card ≤ R) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem D u m q) ∧ L.card = R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem D u m q) →
      ¬ HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅ →
      1000 * L.card ≤ (if ν = 6 then 901 else if ν = 7 then 711 else 609) * R) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem D u m q) →
      L.card = R →
      HasRep (synd (muSet ζ s) (fun x => if x = 1 then 0 else u x * (x - 1))) e ∅) := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hcl := classifies_of_charP_gen (m := m) (by omega) p (by simpa using hp) hζ
  exact theoremQ_of_ilBound (m + 1) hν hζ (fun _ =>
    ilBound_of_classifies (by omega) hζ hcl (muSet ζ (2 ^ (m + 1)))
      (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

/-- Punctured evaluation domain `μ_s \ {1}` as `Fin (s - 1) ↪ F` (`i ↦ ζ^(i + 1)`). -/
noncomputable def domQ {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) :
    Fin (s - 1) ↪ F :=
  ⟨fun i => ζ ^ ((i : ℕ) + 1), by
    intro i j h
    dsimp only at h
    have hi : (i : ℕ) + 1 < s := by have := i.2; omega
    have hj : (j : ℕ) + 1 < s := by have := j.2; omega
    exact Fin.ext (Nat.succ.inj (hζ.pow_inj hi hj h))⟩

omit [DecidableEq F] in
private theorem domQ_apply {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) (i : Fin (s - 1)) :
    domQ hζ i = ζ ^ ((i : ℕ) + 1) := rfl

theorem map_domQ {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s) (hs : 0 < s) :
    univ.map (domQ hζ) = (muSet ζ s).erase 1 := by
  rw [← image_erase_zero_eq hζ hs]
  ext x; simp only [mem_map, mem_univ, true_and, mem_image, mem_erase, mem_range, domQ_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨(i : ℕ) + 1, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨a, ⟨ha0, has⟩, rfl⟩; exact ⟨⟨a - 1, by omega⟩, by simp [show a - 1 + 1 = a by omega]⟩

private noncomputable def wordFunQ {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (y : Fin (s - 1) → F) : F → F := by
  classical
  exact fun x => if h : ∃ i, domQ hζ i = x then y h.choose else 0

private theorem wordFunQ_dom {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (y : Fin (s - 1) → F) (i : Fin (s - 1)) :
    wordFunQ hζ y (domQ hζ i) = y i := by
  have h : ∃ j, domQ hζ j = domQ hζ i := ⟨i, rfl⟩
  simp only [wordFunQ, dite_eq_left h]
  rw [(domQ hζ).injective h.choose_spec]

private theorem card_agr_add_hammingDistQ {ζ : F} {s : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hs : 0 < s) (y : Fin (s - 1) → F) (p : F[X]) :
    (agr ((muSet ζ s).erase 1) (wordFunQ hζ y) p).card
      + hammingDist y (ReedSolomon.evalOnPoints (domQ hζ) p) = s - 1 := by
  have h1 : agr ((muSet ζ s).erase 1) (wordFunQ hζ y) p
      = (univ.filter (fun i => p.eval (domQ hζ i) = y i)).map (domQ hζ) := by
    rw [agr, ← map_domQ hζ hs, filter_map]
    congr 1; exact filter_congr (fun i _ => by simp only [Function.comp_apply, wordFunQ_dom])
  have h2 : hammingDist y (ReedSolomon.evalOnPoints (domQ hζ) p)
      = (univ.filter (fun i => ¬ p.eval (domQ hζ i) = y i)).card := by
    simp only [hammingDist]; apply congrArg card
    exact filter_congr (fun i _ => by
      simp only [ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk]; exact ne_comm)
  rw [h1, h2, card_map, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

private theorem closeCodewordsQ_of_bound {ζ : F} {s m : ℕ} (hζ : IsPrimitiveRoot ζ s)
    (hm_eq : s = 2 * m) (hms : m + 2 ≤ s) (B : ℕ)
    (hB : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem ((muSet ζ s).erase 1) u m p) →
      L.card ≤ B)
    (y : Fin (s - 1) → F) :
    (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y
      (s / 2 - 2)).Finite ∧
    (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y
      (s / 2 - 2)).ncard ≤ B := by
  have hs : 0 < s := by omega
  have hsub : Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y
      (s / 2 - 2)
      ⊆ (ReedSolomon.evalOnPoints (domQ hζ)) '' {p : F[X] | IsMem ((muSet ζ s).erase 1) (wordFunQ hζ y) m p} := by
    intro c ⟨hcode, hball⟩
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hcode
    refine ⟨p, ⟨mem_degreeLT.mp hp, ?_⟩, rfl⟩
    have := card_agr_add_hammingDistQ hζ hs y p
    simp only [Code.mem_hammingBall_iff] at hball
    have hb : hammingDist y (ReedSolomon.evalOnPoints (domQ hζ) p) ≤ s / 2 - 2 := by convert hball
    omega
  have hfin_p : {p : F[X] | IsMem ((muSet ζ s).erase 1) (wordFunQ hζ y) m p}.Finite := by
    apply Set.Finite.of_finite_image (f := err ((muSet ζ s).erase 1) (wordFunQ hζ y))
    · apply (((muSet ζ s).erase 1).powerset : Set (Finset F)).toFinite.subset
      rintro _ ⟨p, -, rfl⟩; exact mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))
    · intro p hp q hq h; exact eq_of_err_eq hp hq h
  have hfin_c := (hfin_p.image _).subset hsub
  refine ⟨hfin_c, ?_⟩
  have := Set.ncard_le_ncard hsub (hfin_p.image _)
  have hle_p := Set.ncard_image_le (f := ReedSolomon.evalOnPoints (domQ hζ)) hfin_p
  have hBp : {p : F[X] | IsMem ((muSet ζ s).erase 1) (wordFunQ hζ y) m p}.ncard ≤ B := by
    have heq := Set.ncard_coe_finset hfin_p.toFinset
    rw [Set.Finite.coe_toFinset] at heq
    rw [heq]; exact hB _ _ (fun p hp => (Set.Finite.mem_toFinset hfin_p).mp hp)
  exact this.trans (hle_p.trans hBp)

/-- In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge for **Theorem Q**, characteristic `0`. -/
theorem closeCodewords_theoremQ_charZero [CharZero F] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let s := 2 ^ ν
    let m := s / 2
    let e := s / 2 - 2
    let R := R_Q s
    (∀ y : Fin (s - 1) → F,
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).ncard ≤ R) ∧
    (∃ y : Fin (s - 1) → F,
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).ncard = R) := by
  obtain ⟨hle, ⟨u, L, hL, hcard⟩, -, -⟩ := theoremQ_charZero ν hν hζ
  have hs64 : 64 ≤ 2 ^ ν := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have hev_s : 2 ^ ν = 2 * (2 ^ ν / 2) := by
    have : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  refine ⟨fun y => closeCodewordsQ_of_bound hζ hev_s (by omega) _ hle y, ?_⟩
  set y : Fin (2 ^ ν - 1) → F := fun i => u (domQ hζ i)
  refine ⟨y, ?_⟩
  have ⟨hfin, hub⟩ := closeCodewordsQ_of_bound hζ hev_s (by omega) _ hle y
  refine le_antisymm hub ?_
  have hmem : ∀ p ∈ L, ReedSolomon.evalOnPoints (domQ hζ) p
      ∈ Code.closeCodewords (ReedSolomon.code (domQ hζ) (2 ^ ν / 2) : Set (Fin (2 ^ ν - 1) → F)) y (2 ^ ν / 2 - 2) := by
    intro p hp
    refine ⟨Submodule.mem_map_of_mem (mem_degreeLT.mpr (hL p hp).1), ?_⟩
    simp only [Code.mem_hammingBall_iff]
    have hagr : agr ((muSet ζ (2 ^ ν)).erase 1) (wordFunQ hζ y) p
        = agr ((muSet ζ (2 ^ ν)).erase 1) u p := by
      refine filter_congr fun x hx => ?_
      rw [← map_domQ hζ (by omega)] at hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      simp [y, wordFunQ_dom]
    have := card_agr_add_hammingDistQ hζ (by omega) y p
    rw [hagr] at this
    have := (hL p hp).2
    convert (show hammingDist y (ReedSolomon.evalOnPoints (domQ hζ) p) ≤ 2 ^ ν / 2 - 2 by omega)
  have hinj : Set.InjOn (ReedSolomon.evalOnPoints (domQ hζ)) (L : Set F[X]) := by
    intro p hp q hq heq
    have hd : (p - q).degree < (2 ^ ν / 2 : ℕ) :=
      (degree_sub_le _ _).trans_lt (max_lt (hL p hp).1 (hL q hq).1)
    apply eq_of_degree_sub_lt_of_eval_finset_eq ((muSet ζ (2 ^ ν)).erase 1)
    · rw [← map_domQ hζ (by omega), card_map, card_univ, Fintype.card_fin]
      exact hd.trans_le (by exact_mod_cast (by omega : 2 ^ ν / 2 ≤ 2 ^ ν - 1))
    · intro x hx
      rw [← map_domQ hζ (by omega)] at hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      have := congrFun heq i
      simpa [ReedSolomon.evalOnPoints] using this
  have hsub : (L.image (ReedSolomon.evalOnPoints (domQ hζ)) : Set (Fin (2 ^ ν - 1) → F))
      ⊆ Code.closeCodewords (ReedSolomon.code (domQ hζ) (2 ^ ν / 2) : Set (Fin (2 ^ ν - 1) → F)) y (2 ^ ν / 2 - 2) := by
    intro c hc; rw [mem_coe, mem_image] at hc
    obtain ⟨p, hp, rfl⟩ := hc; exact hmem p hp
  calc R_Q (2 ^ ν) = L.card := hcard.symm
    _ = (L.image (ReedSolomon.evalOnPoints (domQ hζ))).card := (card_image_of_injOn hinj).symm
    _ = (L.image (ReedSolomon.evalOnPoints (domQ hζ)) : Set _).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge for **Theorem Q**,
characteristic `p > 12^(s/2)`. -/
theorem closeCodewords_theoremQ_of_charP (p : ℕ) [CharP F p] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let s := 2 ^ ν
    let m := s / 2
    let e := s / 2 - 2
    let R := R_Q s
    (∀ y : Fin (s - 1) → F,
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).ncard ≤ R) ∧
    (∃ y : Fin (s - 1) → F,
      (Code.closeCodewords (ReedSolomon.code (domQ hζ) m : Set (Fin (s - 1) → F)) y e).ncard = R) := by
  obtain ⟨hle, ⟨u, L, hL, hcard⟩, -, -⟩ := theoremQ_of_charP p ν hν hp hζ
  have hs64 : 64 ≤ 2 ^ ν := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) hν
  have hev_s : 2 ^ ν = 2 * (2 ^ ν / 2) := by
    have : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  refine ⟨fun y => closeCodewordsQ_of_bound hζ hev_s (by omega) _ hle y, ?_⟩
  set y : Fin (2 ^ ν - 1) → F := fun i => u (domQ hζ i)
  refine ⟨y, ?_⟩
  have ⟨hfin, hub⟩ := closeCodewordsQ_of_bound hζ hev_s (by omega) _ hle y
  refine le_antisymm hub ?_
  have hmem : ∀ q ∈ L, ReedSolomon.evalOnPoints (domQ hζ) q
      ∈ Code.closeCodewords (ReedSolomon.code (domQ hζ) (2 ^ ν / 2) : Set (Fin (2 ^ ν - 1) → F)) y (2 ^ ν / 2 - 2) := by
    intro q hq
    refine ⟨Submodule.mem_map_of_mem (mem_degreeLT.mpr (hL q hq).1), ?_⟩
    simp only [Code.mem_hammingBall_iff]
    have hagr : agr ((muSet ζ (2 ^ ν)).erase 1) (wordFunQ hζ y) q
        = agr ((muSet ζ (2 ^ ν)).erase 1) u q := by
      refine filter_congr fun x hx => ?_
      rw [← map_domQ hζ (by omega)] at hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      simp [y, wordFunQ_dom]
    have := card_agr_add_hammingDistQ hζ (by omega) y q
    rw [hagr] at this
    have := (hL q hq).2
    convert (show hammingDist y (ReedSolomon.evalOnPoints (domQ hζ) q) ≤ 2 ^ ν / 2 - 2 by omega)
  have hinj : Set.InjOn (ReedSolomon.evalOnPoints (domQ hζ)) (L : Set F[X]) := by
    intro q1 h1 q2 h2 heq
    have hd : (q1 - q2).degree < (2 ^ ν / 2 : ℕ) :=
      (degree_sub_le _ _).trans_lt (max_lt (hL q1 h1).1 (hL q2 h2).1)
    apply eq_of_degree_sub_lt_of_eval_finset_eq ((muSet ζ (2 ^ ν)).erase 1)
    · rw [← map_domQ hζ (by omega), card_map, card_univ, Fintype.card_fin]
      exact hd.trans_le (by exact_mod_cast (by omega : 2 ^ ν / 2 ≤ 2 ^ ν - 1))
    · intro x hx
      rw [← map_domQ hζ (by omega)] at hx
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      have := congrFun heq i
      simpa [ReedSolomon.evalOnPoints] using this
  have hsub : (L.image (ReedSolomon.evalOnPoints (domQ hζ)) : Set (Fin (2 ^ ν - 1) → F))
      ⊆ Code.closeCodewords (ReedSolomon.code (domQ hζ) (2 ^ ν / 2) : Set (Fin (2 ^ ν - 1) → F)) y (2 ^ ν / 2 - 2) := by
    intro c hc; rw [mem_coe, mem_image] at hc
    obtain ⟨q, hq, rfl⟩ := hc; exact hmem q hq
  calc R_Q (2 ^ ν) = L.card := hcard.symm
    _ = (L.image (ReedSolomon.evalOnPoints (domQ hζ))).card := (card_image_of_injOn hinj).symm
    _ = (L.image (ReedSolomon.evalOnPoints (domQ hζ)) : Set _).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

end MainQ


end ArkLib.ProximityGap.Frontier.S16L29R1
