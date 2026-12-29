/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1InTreeBridgeGen

/-!
# Theorem R1 (list inverse theorem at agreement `k + 1`) at all dyadic rates `1/2^r`

Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)

Extends `_S16L29R1Rate12Pow2` (rate `1/2`) to **every** dyadic rate `ρ = 1/2^r` (`r ≥ 1`)
and every length `n = 2^ν` with `ν ≥ 3 * r + 3` (so `n ≥ 8 * (2^r)^3`):

* **Rate `1/2`**: `n ≥ 64` (`ν ≥ 6`)
* **Rate `1/4`**: `n ≥ 512` (`ν ≥ 9`)
* **Rate `1/8`**: `n ≥ 4096` (`ν ≥ 12`)
* **Rate `1/16`**: `n ≥ 32768` (`ν ≥ 15`)
* **General `ρ = 1/2^r`**: all `n = 2^ν ≥ 2^(3r + 3)`

These match the `c = 3` threshold table of Corollary R1 in
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` uniformly across
all dyadic rates, with **no** kernel DP tables.

The two new ingredients over `_S16L29ClassCountChar` are:
1. A sharp anchored-class bound `cnt_erase_zero_le_sharp` using Pascal telescoping for
   `(X^d - 1)^N / (X + 1)` and the Vandermonde power inequality `C(N, q)^d ≤ C(dN, dq)`
   to obtain error `(n - 1) * √C(n, k + 1)` (replacing `(n - 1) * n * 2^(n/2)`, which is
   too large at rates `≤ 1/16` where `H(ρ) < 1/2`).
2. A convexity-based numeric lemma `numeric_dyadic_gen` valid for all `q ≥ 2` and
   `8 * q^3 ≤ n`, reducing `j ∈ [1, (e - 1) / 2]` to its two endpoints `j = 1` and
   `j = (e - 1) / 2`.

All theorems are proved both unconditionally in characteristic `0` (`r1_dyadic_pow2_charZero`,
`closeCodewords_dyadic_pow2_charZero`) and unconditionally in every characteristic
`p > 12^(n/2)` (`r1_dyadic_pow2_of_charP`, `closeCodewords_dyadic_pow2_of_charP`) via
`_S16L29FpTransferGen.classifies_of_charP_gen`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP

/-! ## 1. Elementary binomial inequalities -/

theorem choose_mul_choose_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  have hmem : (i, j) ∈ antidiagonal (i + j) := mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) hmem

theorem choose_pow_le_choose_mul (d N q : ℕ) :
    N.choose q ^ d ≤ (d * N).choose (d * q) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ ih).trans (choose_mul_choose_le (d * N) N (d * q) q)

theorem choose_le_choose_of_two_mul_le {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
      refine (ih (by omega)).trans ?_
      have h := Nat.choose_succ_right_eq n k
      have hle : (k + 1) * n.choose k ≤ (n - k) * n.choose k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [mul_comm (n - k) (n.choose k), ← h] at hle
      exact Nat.le_of_mul_le_mul_right (by linarith) (by omega : 0 < k + 1)

theorem choose_le_choose_left_mono {a b m : ℕ} (h : a ≤ b) : a.choose m ≤ b.choose m :=
  Nat.choose_le_choose m h

theorem two_mul_add_one_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      omega

theorem two_pow_le_choose {n m : ℕ} (hm : 3 ≤ m) (h2m : 2 * m ≤ n) : 2 ^ m ≤ n.choose m := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have h3 : (2 * m + 1) * 2 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    calc (2 * m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (two_mul_add_one_le_two_pow hm)
      _ = 4 ^ m := h2
      _ ≤ (2 * m + 1) * (2 * m).choose m := h1
  have h4 : 2 ^ m ≤ (2 * m).choose m := Nat.le_of_mul_le_mul_left h3 (by omega)
  exact h4.trans (choose_le_choose_left_mono h2m)

theorem alt_sum_choose (N s : ℕ) (hN : 1 ≤ N) (hs : s < N) :
    ∑ u ∈ range (s + 1), (-1 : ℤ) ^ u * (N.choose u : ℤ) = (-1 : ℤ) ^ s * ((N - 1).choose s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hpas : N.choose (s + 1) = (N - 1).choose s + (N - 1).choose (s + 1) := by
        have := Nat.choose_succ_succ (N - 1) s
        rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show N - 1 + 1 = N by omega] at this
      rw [hpas]
      push_cast
      rw [pow_succ (-1 : ℤ) s]
      ring

/-! ## 2. Sharp anchored-class bound via Pascal telescoping and Vandermonde -/

theorem coeff_div_X_add_one (Q R : ℂ[X]) (hQR : (X + C 1) * Q = R) (l : ℕ) :
    Q.coeff l = (-1 : ℂ) ^ l * ∑ t ∈ range (l + 1), (-1 : ℂ) ^ t * R.coeff t := by
  have h0 : Q.coeff 0 = R.coeff 0 := by
    rw [← hQR, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul, one_mul, zero_add]
  have hs : ∀ i, Q.coeff (i + 1) = R.coeff (i + 1) - Q.coeff i := by
    intro i
    rw [← hQR, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, one_mul]
    ring
  induction l with
  | zero => simp [h0]
  | succ l ih =>
      rw [hs, ih, Finset.sum_range_succ, pow_succ (-1 : ℂ) l]
      have hsq2 : (-1 : ℂ) ^ (l * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [show l + 1 + 1 = (l + 1) + 1 by rfl, Finset.sum_range_succ (n := l + 1),
        Finset.sum_range_succ (n := l), pow_succ (-1 : ℂ) l]
      ring_nf
      rw [hsq2]
      ring

theorem norm_coeff_div_X_add_one_even_pow (d N l : ℕ) (hd : 0 < d) (hev : Even d) (hN : 1 ≤ N)
    (hl : l < d * N) (Q : ℂ[X]) (hQR : (X + C 1) * Q = (X ^ d - 1) ^ N) :
    ‖Q.coeff l‖ = ((N - 1).choose (l / d) : ℝ) := by
  rw [coeff_div_X_add_one Q _ hQR l]
  have hsum : ∑ t ∈ range (l + 1), (-1 : ℂ) ^ t * ((X ^ d - 1 : ℂ[X]) ^ N).coeff t
      = (-1 : ℂ) ^ N * ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ) := by
    have hrewrite : ∀ t ∈ range (l + 1),
        (-1 : ℂ) ^ t * ((X ^ d - 1 : ℂ[X]) ^ N).coeff t
        = if d ∣ t then (-1 : ℂ) ^ (N - t / d) * (N.choose (t / d) : ℂ) else 0 := by
      intro t _
      rw [coeff_X_pow_sub_one_pow]
      by_cases hdvd : d ∣ t
      · rw [ite_eq_left hdvd]
        obtain ⟨u, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ hd]
        have hu_le : u ≤ N := by
          have : d * u < d * N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp ‹_›)) hl
          exact (Nat.lt_of_mul_lt_mul_left this).le
        have hsing : ∑ k ∈ range (N + 1),
            (if d * u = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0)
            = (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro k _ hne; simp [Nat.mul_left_cancel_iff hd |>.not.mpr hne.symm]
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
        rw [hsing, pow_mul, hev.neg_one_pow, one_pow, one_mul]
      · rw [ite_eq_right hdvd]
        have hzero : ∑ k ∈ range (N + 1),
            (if t = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            split_ifs with heq
            · exact absurd ⟨k, heq⟩ hdvd
            · rfl
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
    have hbij : ∑ t ∈ (range (l + 1)).filter (fun t => d ∣ t),
          (-1 : ℂ) ^ (N - t / d) * (N.choose (t / d) : ℂ)
        = ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
      refine Finset.sum_nbij (fun t => t / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        have htl : t ≤ l := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right htl))
      · intro t1 ht1 t2 ht2 heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (mem_filter.mp ht1).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp ht2).2
        rw [← h1, heq, h2]
      · intro u hu
        have hul : u ≤ l / d := Nat.lt_succ_iff.mp (mem_range.mp hu)
        refine ⟨d * u, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d u⟩,
          Nat.mul_div_cancel_left u hd⟩
        have : d * u ≤ l := (Nat.mul_le_mul_left d hul).trans (Nat.mul_div_le l d)
        omega
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hul : u ≤ l / d := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have huN : u ≤ N := (hul.trans ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hl)).le)
    rw [← mul_assoc]
    congr 1
    have hpow : (-1 : ℂ) ^ N = (-1 : ℂ) ^ (N - u) * (-1 : ℂ) ^ u := by
      rw [← pow_add, Nat.sub_add_cancel huN]
    rw [hpow, mul_assoc, ← mul_pow]; norm_num
  rw [hsum]
  have halt : ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ)
      = (-1 : ℂ) ^ (l / d) * ((N - 1).choose (l / d) : ℂ) := by
    have h := congrArg (fun z : ℤ => (z : ℂ))
      (alt_sum_choose N (l / d) hN ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hl)))
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
  rw [halt]
  simp [norm_pow]

theorem norm_esum_erase_zero_le_sharp {ω : ℂ} {ν k j : ℕ} (hω : IsPrimitiveRoot ω (2 ^ ν))
    (h2k : 2 * k ≤ 2 ^ ν) (hk2 : 2 ≤ k) (hj0 : 0 < j) (hj : j < 2 ^ ν) :
    ‖esum ((range (2 ^ ν)).erase 0) (2 ^ ν - k - 2) (ω ^ j)‖
      ≤ Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
  obtain ⟨d, hd0, hev, hdvd, -, hη⟩ := order_facts hω hj0 hj
  set n := 2 ^ ν with hndef
  set m := n - k - 2 with hmdef
  have hcard : ((range n).erase 0).card = n - 1 := by
    rw [card_erase_of_mem (mem_range.mpr (by positivity)), card_range]
  rw [esum_eq_coeff _ _ (by rw [hcard]; omega), hcard]
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc; exact absurd hc (by positivity)
    · exact h
  have hQR : (X + C 1) * ∏ a ∈ (range n).erase 0, (X + C ((ω ^ j) ^ a))
      = (X ^ d - 1) ^ c := by
    rw [← prod_X_add_C_range_mul hd0 hev hη c, ← hc]
    have := mul_prod_erase (range n) (fun x => X + C ((ω ^ j) ^ x))
      (mem_range.mpr (by positivity : 0 < n))
    simpa using this
  have hsub : n - 1 - m = k + 1 := by rw [hmdef]; omega
  rw [hsub]
  have hk_lt_n : k + 1 < n := by omega
  have hnorm := norm_coeff_div_X_add_one_even_pow d c (k + 1) hd0 hev hc1
    (by rw [← hc]; exact hk_lt_n) _ hQR
  rw [hnorm]
  have hd2 : 2 ≤ d := by
    obtain ⟨t, ht⟩ := hev
    omega
  set q := (k + 1) / d
  have hdq_le : d * q ≤ k + 1 := Nat.mul_div_le (k + 1) d
  have hch_le : n.choose (d * q) ≤ max (n.choose k) (n.choose (k + 1)) := by
    rcases le_or_gt (d * q) k with hle | hgt
    · exact (choose_le_choose_of_two_mul_le hle h2k).trans (le_max_left _ _)
    · have heq : d * q = k + 1 := by omega
      rw [heq]; exact le_max_right _ _
  have hsq : ((c - 1).choose q) ^ 2 ≤ max (n.choose k) (n.choose (k + 1)) := by
    calc ((c - 1).choose q) ^ 2
        ≤ (c.choose q) ^ 2 := Nat.pow_le_pow_left (choose_le_choose_left_mono (by omega)) 2
      _ ≤ (c.choose q) ^ d := Nat.pow_le_pow_right (by
          apply Nat.choose_pos
          have : d * q ≤ d * c := by omega
          exact Nat.le_of_mul_le_mul_left this hd0) hd2
      _ ≤ (d * c).choose (d * q) := choose_pow_le_choose_mul d c q
      _ = n.choose (d * q) := by rw [← hc]
      _ ≤ max (n.choose k) (n.choose (k + 1)) := hch_le
  refine Real.le_sqrt_of_sq_le ?_
  have hcast : (((c - 1).choose q : ℕ) : ℝ) ^ 2 ≤ ((max (n.choose k) (n.choose (k + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hsq
  simpa only [Nat.cast_max] using hcast

theorem cnt_erase_zero_le_sharp_of_prim {ω : ℂ} {ν k s : ℕ}
    (hω : IsPrimitiveRoot ω (2 ^ ν)) (h2k : 2 * k ≤ 2 ^ ν) (hk2 : 2 ≤ k) (hs : s < 2 ^ ν) :
    ((2 ^ ν * cnt (2 ^ ν) ((range (2 ^ ν)).erase 0) (2 ^ ν - k - 2) s : ℕ) : ℝ)
      ≤ ((2 ^ ν - 1).choose (2 ^ ν - k - 2) : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
  have hn : 0 < 2 ^ ν := by positivity
  set A := (range (2 ^ ν)).erase 0
  set m := 2 ^ ν - k - 2
  set K := 2 ^ ν * cnt (2 ^ ν) A m s
  have h := orth hω hn A m s hs
  have hcard : A.card = 2 ^ ν - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hn), card_range]
  rw [sum_range_split _ hn, pow_zero, one_pow, one_mul, esum_one, hcard] at h
  have hrest : ‖∑ j ∈ Ico 1 (2 ^ ν), (ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j)‖
      ≤ ((2 ^ ν - 1 : ℕ) : ℝ) * Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Ico 1 (2 ^ ν), ‖(ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j)‖
        ≤ Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [norm_mul, norm_pow, norm_pow, hω.norm'_eq_one hn.ne', one_pow, one_pow, one_mul]
      exact norm_esum_erase_zero_le_sharp hω h2k hk2 (by omega) hj.2
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hc : ((((K : ℕ) : ℝ) - (((2 ^ ν - 1).choose m : ℕ) : ℝ) : ℝ) : ℂ)
      = ∑ j ∈ Ico 1 (2 ^ ν), (ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast, h]; ring
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at hrest
  linarith [(le_abs_self _).trans hrest]

/-- **Sharp anchored-class bound.** For `n = 2^ν`, `2 ≤ k`, and `2 * k ≤ n`,
`n · #{(n - k - 2)-subsets of ℤ/n ∖ {0} with sum ≡ s} ≤ C(n - 1, n - k - 2) + (n - 1) √max(C(n, k), C(n, k + 1))`. -/
theorem cnt_erase_zero_le_sharp {ν k s : ℕ} (h2k : 2 * k ≤ 2 ^ ν) (hk2 : 2 ≤ k) (hs : s < 2 ^ ν) :
    ((2 ^ ν * cnt (2 ^ ν) ((range (2 ^ ν)).erase 0) (2 ^ ν - k - 2) s : ℕ) : ℝ)
      ≤ ((2 ^ ν - 1).choose (2 ^ ν - k - 2) : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) :=
  cnt_erase_zero_le_sharp_of_prim (Complex.isPrimitiveRoot_exp (2 ^ ν) (by positivity)) h2k hk2 hs

/-! ## 3. Universal numeric step for all dyadic rates `1/q` with `8 * q^3 ≤ n` -/

/-- Exact convexity helper: for `0 < t₂ ≤ t ≤ t₁`, `A, B ≥ 0`, the function
`t ↦ A * (2 * t - (E - 2)) + B / t` attains its maximum on `[t₂, t₁]` at one of the endpoints. -/
theorem affine_plus_inv_le_endpoints (A B E t t₁ t₂ : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (ht2 : 0 < t₂) (hle1 : t₂ ≤ t) (hle2 : t ≤ t₁) :
    A * (2 * t - (E - 2)) + B / t ≤
      max (A * (2 * t₁ - (E - 2)) + B / t₁) (A * (2 * t₂ - (E - 2)) + B / t₂) := by
  have htpos : 0 < t := lt_of_lt_of_le ht2 hle1
  have ht1pos : 0 < t₁ := lt_of_lt_of_le htpos hle2
  rcases eq_or_lt_of_le (hle1.trans hle2) with heq | hlt
  · have : t = t₁ := le_antisymm hle2 (heq ▸ hle1)
    rw [this]; exact le_max_left _ _
  · set lam : ℝ := (t - t₂) / (t₁ - t₂)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hlin : t = lam * t₁ + (1 - lam) * t₂ := by
      dsimp only [lam]; field_simp; ring
    have hinv : 1 / t ≤ lam * (1 / t₁) + (1 - lam) * (1 / t₂) := by
      have hkey : (t₁ - t₂) * (t₁ * t₂) ≤ (t - t₂) * t * t₂ + (t₁ - t) * t * t₁ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle2) (mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hlt.le))]
      have hden : 0 < t * t₁ * t₂ * (t₁ - t₂) := by positivity
      dsimp only [lam]
      field_simp
      linarith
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

private theorem numeric_dyadic_F_norm {q k n e Fc P : ℕ}
    (hq : 2 ≤ q) (hk32 : 32 ≤ k) (hndef : n = q * k) (hedef : e = n - k - 1)
    (herr : 4 * (100 * q * n) ^ 2 ≤ 2 ^ k)
    (hP : n * P = n.choose e)
    (hF : ((n * Fc : ℕ) : ℝ) ≤ ((n - 1).choose (n - k - 2) : ℝ)
      + ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)) :
    (Fc : ℝ) ≤ ((e : ℝ) / (n : ℝ) + 1 / (100 * (q : ℝ))) * (P : ℝ) := by
  have h2k : 2 * k ≤ n := by rw [hndef]; exact Nat.mul_le_mul_right k hq
  have he_ge : 31 ≤ e := by
    have : 2 * k ≤ n := h2k
    omega
  have hPpos : 0 < P := Nat.pos_of_mul_pos_left (hP.symm ▸ Nat.choose_pos (by omega))
  have hsym_e : n.choose (k + 1) = n.choose e := by
    rw [show k + 1 = n - e by omega, Nat.choose_symm (by omega)]
  have hPr : (n : ℝ) * (P : ℝ) = (n.choose e : ℝ) := by exact_mod_cast hP
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose e : ℝ) := by rw [← hPr]; positivity
  have h1 : n * (n - 1).choose (e - 1) = e * n.choose e := by
    have := Nat.add_one_mul_choose_eq (n - 1) (e - 1)
    rw [show n - 1 + 1 = n by omega, show e - 1 + 1 = e by omega, mul_comm (n.choose e) e] at this
    exact this
  have hch_k_le : n.choose k ≤ 2 * n.choose e := by
    rw [← hsym_e]
    have hsucc := Nat.choose_succ_right_eq n k
    have hk1' : k ≤ n - k := by omega
    have hk2' : k + 1 ≤ 2 * k := by omega
    have hmul : k * n.choose k ≤ k * (2 * n.choose (k + 1)) := calc
      k * n.choose k ≤ (n - k) * n.choose k := Nat.mul_le_mul_right _ hk1'
      _ = n.choose k * (n - k) := mul_comm _ _
      _ = n.choose (k + 1) * (k + 1) := hsucc.symm
      _ ≤ n.choose (k + 1) * (2 * k) := Nat.mul_le_mul_left _ hk2'
      _ = k * (2 * n.choose (k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hmax_le : max (n.choose k) (n.choose (k + 1)) ≤ 2 * n.choose e :=
    max_le hch_k_le (by rw [hsym_e]; omega)
  have hsqrt_le : ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)
      ≤ (n.choose e : ℝ) / (100 * (q : ℝ)) := by
    have h2le : 2 ^ k ≤ n.choose k := two_pow_le_choose (by omega) h2k
    have hne_ge : 2 * (100 * q * n) ^ 2 ≤ n.choose e := by
      have h1' : 2 * (2 * (100 * q * n) ^ 2) ≤ 2 * n.choose e := by
        calc 2 * (2 * (100 * q * n) ^ 2) = 4 * (100 * q * n) ^ 2 := by ring
          _ ≤ 2 ^ k := herr
          _ ≤ n.choose k := h2le
          _ ≤ 2 * n.choose e := hch_k_le
      exact Nat.le_of_mul_le_mul_left h1' (by norm_num)
    have hnat_sq : (100 * q * (n - 1)) ^ 2 * max (n.choose k) (n.choose (k + 1)) ≤ (n.choose e) ^ 2 := by
      calc (100 * q * (n - 1)) ^ 2 * max (n.choose k) (n.choose (k + 1))
          ≤ (100 * q * n) ^ 2 * (2 * n.choose e) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) 2) hmax_le
        _ = (2 * (100 * q * n) ^ 2) * n.choose e := by ring
        _ ≤ n.choose e * n.choose e := Nat.mul_le_mul_right _ hne_ge
        _ = (n.choose e) ^ 2 := (sq _).symm
    have hR : ((100 * q * (n - 1) : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ)
        ≤ (n.choose e : ℝ) ^ 2 := by
      have hc := Nat.cast_le (α := ℝ).mpr hnat_sq
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_max] using hc
    have hsq : (((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)) ^ 2
        ≤ ((n.choose e : ℝ) / (100 * (q : ℝ))) ^ 2 := by
      have hqpos : (0 : ℝ) < (100 * (q : ℝ)) ^ 2 := by positivity
      rw [mul_pow, Real.sq_sqrt (le_max_of_le_left (Nat.cast_nonneg _)), div_pow, le_div_iff₀ hqpos]
      have heq : ((n - 1 : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ) * (100 * (q : ℝ)) ^ 2
          = ((100 * q * (n - 1) : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ) := by
        push_cast; ring
      rw [heq]; exact hR
    exact le_of_sq_le_sq hsq (div_nonneg hch_pos.le (by positivity))
  have h1r : (n : ℝ) * ((n - 1).choose (e - 1) : ℝ) = (e : ℝ) * (n.choose e : ℝ) := by exact_mod_cast h1
  have he_sub : n - k - 2 = e - 1 := by omega
  have hFr : (n : ℝ) * (Fc : ℝ) ≤ ((n - 1).choose (e - 1) : ℝ)
      + ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ) := by
    rw [he_sub] at hF
    push_cast at hF
    exact hF
  have hmul : (n : ℝ) * (Fc : ℝ) ≤ ((e : ℝ) / (n : ℝ) + 1 / (100 * (q : ℝ))) * ((n : ℝ) * (P : ℝ)) := by
    have hterm1 : ((n - 1).choose (e - 1) : ℝ) = ((e : ℝ) / (n : ℝ)) * (n.choose e : ℝ) := by
      field_simp; linarith
    have hterm2 : (n.choose e : ℝ) / (100 * (q : ℝ)) = (1 / (100 * (q : ℝ))) * (n.choose e : ℝ) := by ring
    rw [hPr]; linarith
  exact le_of_mul_le_mul_left (by linarith) hnpos

private theorem numeric_dyadic_S_rat {n k e S P : ℕ}
    (hke : k + e + 1 = n) (hP : n * P = n.choose e)
    (hS : S * (k + 2).choose k ≤ n.choose k) :
    (S : ℝ) ≤ (2 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ))) * (P : ℝ) := by
  have hsym_e : n.choose (k + 1) = n.choose e := by
    rw [show k + 1 = n - e by omega, Nat.choose_symm (by omega)]
  have hPr : (n : ℝ) * (P : ℝ) = (n.choose e : ℝ) := by exact_mod_cast hP
  have hch_k : (e + 1) * n.choose k = (k + 1) * n.choose e := by
    have := Nat.choose_succ_right_eq n k
    rw [show n - k = e + 1 by omega, hsym_e] at this; linarith
  have hch2 : 2 * (k + 2).choose k = (k + 2) * (k + 1) := by
    have hsym : (k + 2).choose k = (k + 2).choose 2 := by
      rw [← Nat.choose_symm (by omega : k ≤ k + 2)]; congr 1; omega
    rw [hsym, Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd
  have hS1 : S * (k + 2) * (e + 1) ≤ 2 * n.choose e := by
    have h1 : S * (2 * (k + 2).choose k) ≤ 2 * n.choose k := by linarith
    rw [hch2] at h1
    have h3 : (k + 1) * (S * (k + 2) * (e + 1)) ≤ (k + 1) * (2 * n.choose e) := by
      calc (k + 1) * (S * (k + 2) * (e + 1))
          = (S * ((k + 2) * (k + 1))) * (e + 1) := by ring
        _ ≤ (2 * n.choose k) * (e + 1) := Nat.mul_le_mul_right _ h1
        _ = 2 * ((e + 1) * n.choose k) := by ring
        _ = 2 * ((k + 1) * n.choose e) := by rw [hch_k]
        _ = (k + 1) * (2 * n.choose e) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hS1r : (S : ℝ) * (((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * (P : ℝ) := by
    have hc : ((S * (k + 2) * (e + 1) : ℕ) : ℝ) ≤ ((2 * n.choose e : ℕ) : ℝ) := Nat.cast_le.mpr hS1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hPr] at hc
    linarith
  have hden : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  exact hS1r

private theorem numeric_dyadic_C_eq {n k e P : ℕ}
    (he2 : 2 ≤ e) (hke : k + e + 1 = n) (hP : n * P = n.choose e) :
    (6 * n.choose (e - 2) : ℝ)
      = (6 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) * (e : ℝ) * ((e : ℝ) - 1) * (P : ℝ) := by
  have hPr : (n : ℝ) * (P : ℝ) = (n.choose e : ℝ) := by exact_mod_cast hP
  have he1r : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
    have hc : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by exact_mod_cast (by omega : e - 1 + 1 = e)
    linarith
  have i1 := Nat.choose_succ_right_eq n (e - 1)
  rw [show e - 1 + 1 = e by omega, show n - (e - 1) = k + 2 by omega] at i1
  have i2 := Nat.choose_succ_right_eq n (e - 2)
  rw [show e - 2 + 1 = e - 1 by omega, show n - (e - 2) = k + 3 by omega] at i2
  have hCnat : (k + 2) * (k + 3) * n.choose (e - 2) = e * (e - 1) * n.choose e := by
    calc (k + 2) * (k + 3) * n.choose (e - 2)
        = (k + 2) * (n.choose (e - 2) * (k + 3)) := by ring
      _ = (k + 2) * (n.choose (e - 1) * (e - 1)) := by rw [← i2]
      _ = (e - 1) * (n.choose (e - 1) * (k + 2)) := by ring
      _ = (e - 1) * (n.choose e * e) := by rw [← i1]
      _ = e * (e - 1) * n.choose e := by ring
  have hCr : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * (n.choose (e - 2) : ℝ)
      = (e : ℝ) * ((e : ℝ) - 1) * ((n : ℝ) * (P : ℝ)) := by
    have hc : (((k + 2) * (k + 3) * n.choose (e - 2) : ℕ) : ℝ)
        = ((e * (e - 1) * n.choose e : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) hCnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, he1r, ← hPr] at hc
    exact hc
  field_simp; linarith

private theorem numeric_dyadic_end_bounds {q k n e : ℕ}
    (hq : 2 ≤ q) (hndef : n = q * k) (hke : k + e + 1 = n)
    (hk_ge : 8 * q ^ 2 ≤ k) (he_ge : 31 ≤ e) :
    let α : ℝ := 6 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))
    let β : ℝ := 2 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ))
    α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 99 / (100 * (q : ℝ)) ∧
    2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 29 / 31 := by
  intro α β
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hkr : (8 : ℝ) * (q : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hnr : (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hndef
  have he_ger : (31 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (32 : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by nlinarith
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by rw [hnr]; exact mul_pos (by linarith) hkpos
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hα_bound : α ≤ 3 / (4 * (q : ℝ)) := by
    have hd : (k : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]; nlinarith
    have h1 : α ≤ 6 * (n : ℝ) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hnpos.le) (pow_pos hkpos 2) hd
    have h2 : 6 * (n : ℝ) / (k : ℝ) ^ 2 = 6 * (q : ℝ) / (k : ℝ) := by rw [hnr]; field_simp
    have h3 : 6 * (q : ℝ) / (k : ℝ) ≤ 3 / (4 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hkpos (mul_pos (by norm_num) hqpos)]
      calc 6 * (q : ℝ) * (4 * (q : ℝ)) = 3 * (8 * (q : ℝ) ^ 2) := by ring
        _ ≤ 3 * (k : ℝ) := by linarith [hkr]
    exact h1.trans (h2.le.trans h3)
  have hβ_sharp : β ≤ 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) := by
    have hek : ((e + 1 : ℕ) : ℝ) = (k : ℝ) * ((q : ℝ) - 1) := by
      have hc : ((e + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : e + 1 + k = n)
      linarith [hnr]
    have hden_pos : (0 : ℝ) < (k : ℝ) * ((q : ℝ) - 1) * (k : ℝ) :=
      mul_pos (mul_pos hkpos hqm1) hkpos
    have hden : (k : ℝ) * ((q : ℝ) - 1) * (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) := by
      rw [hek, Nat.cast_add, Nat.cast_ofNat]
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (k : ℝ) + 2 by linarith)
        (mul_nonneg hkpos.le hqm1.le)
      linarith
    have hstep1 : β ≤ 2 * (n : ℝ) / ((k : ℝ) * ((q : ℝ) - 1) * (k : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hnpos.le) hden_pos hden
    have hstep2 : 2 * (n : ℝ) / ((k : ℝ) * ((q : ℝ) - 1) * (k : ℝ))
        = 2 * (q : ℝ) / (((q : ℝ) - 1) * (k : ℝ)) := by rw [hnr]; field_simp
    have hstep3 : 2 * (q : ℝ) / (((q : ℝ) - 1) * (k : ℝ))
        ≤ 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (mul_pos hqm1 hkpos) (mul_pos (mul_pos (by norm_num) hqpos) hqm1)]
      calc 2 * (q : ℝ) * (4 * (q : ℝ) * ((q : ℝ) - 1))
          = (8 * (q : ℝ) ^ 2) * ((q : ℝ) - 1) := by ring
        _ ≤ (k : ℝ) * ((q : ℝ) - 1) := mul_le_mul_of_nonneg_right hkr hqm1.le
        _ = 1 * (((q : ℝ) - 1) * (k : ℝ)) := by ring
    exact hstep1.trans (hstep2.le.trans hstep3)
  have hratio : ((e : ℝ) - 1) / ((e : ℝ) - 2) ≤ 30 / 29 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hα_end : α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 99 / (100 * (q : ℝ)) := by
    rcases eq_or_lt_of_le hq with rfl | hq3
    · have hk32r : (32 : ℝ) ≤ (k : ℝ) := by norm_num at hk_ge; exact_mod_cast hk_ge
      have hα2 : α ≤ 12 / 37 := by
        dsimp only [α]; rw [hnr]; push_cast
        have hden : (37 : ℝ) * (k : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
        have hden_pos : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      have hek2 : ((e + 1 : ℕ) : ℝ) = (k : ℝ) := by
        have hc : ((e + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : e + 1 + k = n)
        push_cast at hnr; linarith
      have hβ2 : β ≤ 2 / 17 := by
        dsimp only [β]; rw [hnr, hek2]; push_cast
        have hden : (34 : ℝ) * (k : ℝ) ≤ ((k : ℝ) + 2) * (k : ℝ) := by nlinarith
        have hden_pos : (0 : ℝ) < ((k : ℝ) + 2) * (k : ℝ) := by positivity
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      have h3 : α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ (12 / 37) * (30 / 29) :=
        mul_le_mul hα2 hratio (div_nonneg (by linarith) (by linarith)) (by norm_num)
      have : α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) := by ring
      rw [this]; push_cast; linarith
    · have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have hβ3 : β ≤ 1 / (8 * (q : ℝ)) := by
        refine hβ_sharp.trans ?_
        rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hqpos) hqm1) (mul_pos (by norm_num) hqpos)]
        calc 1 * (8 * (q : ℝ)) = 4 * (q : ℝ) * 2 := by ring
          _ ≤ 4 * (q : ℝ) * ((q : ℝ) - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = 1 * (4 * (q : ℝ) * ((q : ℝ) - 1)) := by ring
      have h3 : α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ (3 / (4 * (q : ℝ))) * (30 / 29) :=
        mul_le_mul hα_bound hratio (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by norm_num) (by linarith))
      have : α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) := by ring
      rw [this]
      have hsum : (3 / (4 * (q : ℝ))) * (30 / 29) + 1 / (8 * (q : ℝ)) < 99 / (100 * (q : ℝ)) := by
        field_simp; norm_num
      linarith
  have hα_mid : 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 29 / 31 := by
    rcases eq_or_lt_of_le hq with rfl | hq3
    · have hk32r : (32 : ℝ) ≤ (k : ℝ) := by norm_num at hk_ge; exact_mod_cast hk_ge
      have hα2 : α ≤ 12 / 37 := by
        dsimp only [α]; rw [hnr]; push_cast
        have hden : (37 : ℝ) * (k : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
        have hden_pos : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 3) := by positivity
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      have hek2 : ((e + 1 : ℕ) : ℝ) = (k : ℝ) := by
        have hc : ((e + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : e + 1 + k = n)
        push_cast at hnr; linarith
      have hβ2 : β ≤ 2 / 17 := by
        dsimp only [β]; rw [hnr, hek2]; push_cast
        have hden : (34 : ℝ) * (k : ℝ) ≤ ((k : ℝ) + 2) * (k : ℝ) := by nlinarith
        have hden_pos : (0 : ℝ) < ((k : ℝ) + 2) * (k : ℝ) := by positivity
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      have h3 : 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ 2 * (12 / 37) * (30 / 29) := by
        have hm := mul_le_mul hα2 hratio (div_nonneg (by linarith) (by linarith)) (by norm_num)
        linarith
      have heq : 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) := by ring
      rw [heq]; linarith
    · have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have h1 : 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ 2 * (3 / (4 * (q : ℝ))) * (30 / 29) := by
        have hm := mul_le_mul hα_bound hratio (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by norm_num) (by linarith))
        linarith
      have heq : 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) := by ring
      rw [heq]
      have hsum : 2 * (3 / (4 * (q : ℝ))) * (30 / 29) + 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) < 29 / 31 := by
        have h1q : 45 / (29 * (q : ℝ)) ≤ 15 / 29 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2q : 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hqpos) hqm1) (by norm_num)]
          nlinarith
        rw [show 2 * (3 / (4 * (q : ℝ))) * (30 / 29) = 45 / (29 * (q : ℝ)) by ring]
        linarith
      linarith [hβ_sharp]
  exact ⟨hα_end, hα_mid⟩

private theorem numeric_dyadic_finish {q α β e P Fc M S t : ℝ}
    (hqpos : 0 < q) (hα0 : 0 ≤ α) (he : 31 ≤ e) (hP : 0 < P)
    (hF0 : 0 ≤ Fc) (hF : Fc ≤ (1 - 99 / (100 * q)) * P) (hS : S ≤ β * P)
    (hα_end : α * (e - 1) / (e - 2) + β < 99 / (100 * q))
    (hα_mid : 2 * α * (e - 1) / (e - 2) + β < 29 / 31)
    (ht_lo : e / 2 - 1 ≤ t) (ht_hi : t ≤ e - 2)
    (hFM : Fc + M ≤ (Fc / e) * (2 * t - (e - 4)) + (α * (e - 1) * P) / t) :
    Fc + M + S < P := by
  have hepos : 0 < e := by linarith
  have ht2_pos : 0 < e / 2 - 1 := by linarith
  have hA0 : 0 ≤ Fc / e := div_nonneg hF0 hepos.le
  have hB0 : 0 ≤ α * (e - 1) * P := mul_nonneg (mul_nonneg hα0 (by linarith)) hP.le
  have hconv := affine_plus_inv_le_endpoints (Fc / e) (α * (e - 1) * P) (e - 2) t (e - 2) (e / 2 - 1)
    hA0 hB0 ht2_pos ht_lo ht_hi
  have hconv' : (Fc / e) * (2 * t - (e - 4)) + (α * (e - 1) * P) / t ≤
      max ((Fc / e) * (2 * (e - 2) - (e - 4)) + (α * (e - 1) * P) / (e - 2))
          ((Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + (α * (e - 1) * P) / (e / 2 - 1)) := by
    have : e - 2 - 2 = e - 4 := by ring
    simpa only [this] using hconv
  have hend1 : (Fc / e) * (2 * (e - 2) - (e - 4)) + (α * (e - 1) * P) / (e - 2) + S < P := by
    have hF1 : (Fc / e) * (2 * (e - 2) - (e - 4)) = Fc := by field_simp; ring
    have hB1 : (α * (e - 1) * P) / (e - 2) = (α * (e - 1) / (e - 2)) * P := by ring
    have hcoef : (1 - 99 / (100 * q)) + α * (e - 1) / (e - 2) + β < 1 := by linarith
    have hmul : ((1 - 99 / (100 * q)) + α * (e - 1) / (e - 2) + β) * P < 1 * P :=
      mul_lt_mul_of_pos_right hcoef hP
    rw [hF1, hB1]; linarith
  have hend2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + (α * (e - 1) * P) / (e / 2 - 1) + S < P := by
    have hFc_le_P : Fc ≤ P := by
      have hpos : 0 < 99 / (100 * q) := div_pos (by norm_num) (mul_pos (by norm_num) hqpos)
      nlinarith
    have hF2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) ≤ (2 / 31) * P := by
      have heq : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) = 2 * Fc / e := by ring
      rw [heq, show (2 / 31) * P = 2 * P / 31 by ring]
      exact div_le_div₀ (by positivity) (by linarith) (by norm_num) he
    have hB2 : (α * (e - 1) * P) / (e / 2 - 1) = (2 * α * (e - 1) / (e - 2)) * P := by
      have hne : e - 2 ≠ 0 := by linarith
      field_simp
    have hmul : (2 * α * (e - 1) / (e - 2) + β) * P < (29 / 31) * P :=
      mul_lt_mul_of_pos_right hα_mid hP
    rw [hB2]; linarith
  rcases le_max_iff.mp hconv' with h1 | h2 <;> linarith

private theorem numeric_dyadic_bdef {B e Fc M t : ℝ}
    (hepos : 0 < e) (ht : 0 < t)
    (hM' : M * (e * t) + Fc * (2 * t * (e - 2 - t)) ≤ B * e) :
    Fc + M ≤ (Fc / e) * (2 * t - (e - 4)) + B / t := by
  have hene : e ≠ 0 := hepos.ne'
  have hfac : (M + Fc * (2 * (e - 2 - t) / e)) * t * e
      = M * (e * t) + Fc * (2 * t * (e - 2 - t)) := by field_simp
  have hle1 : (M + Fc * (2 * (e - 2 - t) / e)) * t ≤ B :=
    le_of_mul_le_mul_right (by rw [hfac]; exact hM') hepos
  have hdiv : M + Fc * (2 * (e - 2 - t) / e) ≤ B / t := (le_div_iff₀ ht).mpr hle1
  have hFrw : Fc - Fc * (2 * (e - 2 - t) / e) = (Fc / e) * (2 * t - (e - 4)) := by
    field_simp; ring
  linarith

private theorem numeric_dyadic_case1 {α β e P Fc M S j : ℝ} {q : ℝ}
    (hqpos : 0 < q) (hα0 : 0 ≤ α) (he : 31 ≤ e) (hP : 0 < P)
    (hF0 : 0 ≤ Fc) (hF : Fc ≤ (1 - 99 / (100 * q)) * P) (hS : S ≤ β * P)
    (hα_end : α * (e - 1) / (e - 2) + β < 99 / (100 * q))
    (hα_mid : 2 * α * (e - 1) / (e - 2) + β < 29 / 31)
    (hj1 : 1 ≤ j) (h2j : 2 * j ≤ e)
    (hdcr : Fc * (2 * (j * (e - 1 - j))) + M * (e * (e - 1 - j)) ≤ (α * (e - 1) * P) * e) :
    Fc + M + S < P := by
  set t : ℝ := e - 1 - j
  have ht_lo : e / 2 - 1 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ e - 2 := by dsimp only [t]; linarith
  have hle_j : 2 * t * (e - 2 - t) ≤ 2 * (j * t) := by
    have heq_t : e - 2 - t = j - 1 := by dsimp only [t]; ring
    rw [heq_t]
    have hmul := mul_le_mul_of_nonneg_left (show j - 1 ≤ j by linarith) (show 0 ≤ 2 * t by linarith)
    linarith
  have hM' : M * (e * t) + Fc * (2 * t * (e - 2 - t)) ≤ (α * (e - 1) * P) * e := by
    have hmul := mul_le_mul_of_nonneg_left hle_j hF0
    linarith
  exact numeric_dyadic_finish hqpos hα0 he hP hF0 hF hS hα_end hα_mid ht_lo ht_hi
    (numeric_dyadic_bdef (by linarith) (by linarith) hM')

private theorem numeric_dyadic_case2 {α β e P Fc M S j : ℝ} {q : ℝ}
    (hqpos : 0 < q) (hα0 : 0 ≤ α) (he : 31 ≤ e) (hP : 0 < P)
    (hF0 : 0 ≤ Fc) (hF : Fc ≤ (1 - 99 / (100 * q)) * P) (hS : S ≤ β * P)
    (hα_end : α * (e - 1) / (e - 2) + β < 99 / (100 * q))
    (hα_mid : 2 * α * (e - 1) / (e - 2) + β < 29 / 31)
    (h2j : e < 2 * j) (hje : j + 1 ≤ e)
    (hdcr : Fc * (2 * (j * (e - j - 1))) + M * (e * (j - 1)) ≤ (α * (e - 1) * P) * e) :
    Fc + M + S < P := by
  set t : ℝ := j - 1
  have ht_lo : e / 2 - 1 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ e - 2 := by dsimp only [t]; linarith
  have hle_j : 2 * t * (e - 2 - t) ≤ 2 * (j * (e - j - 1)) := by
    have heq_t : e - j - 1 = e - 2 - t := by dsimp only [t]; ring
    rw [heq_t]
    have hmul := mul_le_mul_of_nonneg_right (show t ≤ j by dsimp only [t]; linarith)
      (show 0 ≤ 2 * (e - 2 - t) by linarith)
    linarith
  have hM' : M * (e * t) + Fc * (2 * t * (e - 2 - t)) ≤ (α * (e - 1) * P) * e := by
    have hmul := mul_le_mul_of_nonneg_left hle_j hF0
    linarith
  exact numeric_dyadic_finish hqpos hα0 he hP hF0 hF hS hα_end hα_mid ht_lo ht_hi
    (numeric_dyadic_bdef (by linarith) (by linarith) hM')

theorem numeric_dyadic_gen (q k j Fc M S L P : ℕ)
    (hq : 2 ≤ q) (hk : 3 ≤ k) (hn8 : 8 * q ^ 3 ≤ q * k)
    (hj1 : 1 ≤ j) (hje : j + 1 ≤ q * k - k - 1)
    (herr : 4 * (100 * q * (q * k)) ^ 2 ≤ 2 ^ k)
    (hP : q * k * P = (q * k).choose (q * k - k - 1))
    (hF : ((q * k * Fc : ℕ) : ℝ)
      ≤ ((q * k - 1).choose (q * k - k - 2) : ℝ)
        + ((q * k - 1 : ℕ) : ℝ) * Real.sqrt (max ((q * k).choose k) ((q * k).choose (k + 1)) : ℝ))
    (hS : S * (k + 2).choose k ≤ (q * k).choose k)
    (hdc : Fc * (2 * (j * (q * k - k - 1 - j) - j))
      + M * ((q * k - k - 1) * (q * k - k - 2 - min j (q * k - k - 1 - j)))
      ≤ 2 * 3 * (q * k).choose (q * k - k - 3))
    (hL : L ≤ Fc + M + S) : L < P := by
  set n := q * k with hndef
  set e := n - k - 1 with hedef
  have hk_ge : 8 * q ^ 2 ≤ k := by
    have : q * (8 * q ^ 2) ≤ q * k := by
      calc q * (8 * q ^ 2) = 8 * q ^ 3 := by ring
        _ ≤ q * k := hn8
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hk32 : 32 ≤ k := by
    have h4 : 4 ≤ q ^ 2 := by nlinarith
    exact (by omega : 32 ≤ 8 * 4).trans ((Nat.mul_le_mul_left 8 h4).trans hk_ge)
  have h2k : 2 * k ≤ n := by rw [hndef]; exact Nat.mul_le_mul_right k hq
  have he_ge : 31 ≤ e := by omega
  have hke : k + e + 1 = n := by omega
  have hPpos : 0 < P := Nat.pos_of_mul_pos_left (hP.symm ▸ Nat.choose_pos (by omega))
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hnr : (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hndef
  have her : (e : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    have hc : (e : ℝ) + (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : e + k + 1 = n)
    linarith
  have he_ger : (31 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge
  have hF_norm := numeric_dyadic_F_norm hq hk32 hndef hedef herr hP hF
  have hS_rat := numeric_dyadic_S_rat hke hP hS
  have hC_eq := numeric_dyadic_C_eq (by omega) hke hP
  obtain ⟨hα_end, hα_mid⟩ := numeric_dyadic_end_bounds hq hndef hke hk_ge he_ge
  have he_n_le : (e : ℝ) / (n : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [her, hnr]; field_simp; linarith
  have hF_simple : (Fc : ℝ) ≤ (1 - 99 / (100 * (q : ℝ))) * (P : ℝ) := by
    refine hF_norm.trans (mul_le_mul_of_nonneg_right ?_ hPposR.le)
    have : 1 - 1 / (q : ℝ) + 1 / (100 * (q : ℝ)) = 1 - 99 / (100 * (q : ℝ)) := by field_simp; ring
    linarith
  have hα_nn : 0 ≤ 6 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdcr : (Fc : ℝ) * (2 * ((j * (e - j) - j : ℕ) : ℝ))
      + (M : ℝ) * ((e : ℝ) * ((e - 1 - min j (e - j) : ℕ) : ℝ))
      ≤ ((6 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ) := by
    have hraw : ((Fc * (2 * (j * (e - j) - j)) + M * (e * (e - 1 - min j (e - j))) : ℕ) : ℝ)
        ≤ ((2 * 3 * n.choose (e - 2) : ℕ) : ℝ) := by exact_mod_cast hdc
    push_cast at hraw
    have : 2 * 3 * (n.choose (e - 2) : ℝ)
        = ((6 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))) * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ) := by
      linarith [hC_eq]
    linarith
  have hLr : (L : ℝ) ≤ (Fc : ℝ) + (M : ℝ) + (S : ℝ) := by exact_mod_cast hL
  have hL_lt_real : (L : ℝ) < (P : ℝ) := by
    by_cases hcase : 2 * j ≤ e
    · rw [min_eq_left (by omega)] at hdcr
      have htr : ((e - 1 - j : ℕ) : ℝ) = (e : ℝ) - 1 - (j : ℝ) := by
        have hc : ((e - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = (e : ℝ) := by
          exact_mod_cast (by omega : e - 1 - j + j + 1 = e)
        linarith
      have hjt : j * (e - j) - j = j * (e - 1 - j) := by
        calc j * (e - j) - j = j * (e - j) - j * 1 := by simp
          _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
          _ = j * (e - 1 - j) := by congr 1; omega
      rw [hjt] at hdcr; push_cast at hdcr; rw [htr] at hdcr
      rw [show ((k : ℝ) + 2) * ((k : ℝ) + 3) = ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) by push_cast; ring] at hdcr
      exact hLr.trans_lt (numeric_dyadic_case1 (j := (j : ℝ)) (by linarith) hα_nn he_ger hPposR
        (Nat.cast_nonneg Fc) hF_simple hS_rat hα_end hα_mid
        (by exact_mod_cast hj1) (by exact_mod_cast hcase) hdcr)
    · rw [min_eq_right (by omega)] at hdcr
      have htr : ((e - 1 - (e - j) : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [show e - 1 - (e - j) = j - 1 by omega]
        have hc : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
        linarith
      have hjt : j * (e - j) - j = j * (e - j - 1) := by
        calc j * (e - j) - j = j * (e - j) - j * 1 := by simp
          _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
      rw [hjt] at hdcr; push_cast at hdcr; rw [htr] at hdcr
      have hrem : ((e - j - 1 : ℕ) : ℝ) = (e : ℝ) - (j : ℝ) - 1 := by
        have hc : ((e - j - 1 : ℕ) : ℝ) + (j : ℝ) + 1 = (e : ℝ) := by
          exact_mod_cast (by omega : e - j - 1 + j + 1 = e)
        linarith
      rw [hrem] at hdcr
      rw [show ((k : ℝ) + 2) * ((k : ℝ) + 3) = ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) by push_cast; ring] at hdcr
      exact hLr.trans_lt (numeric_dyadic_case2 (j := (j : ℝ)) (by linarith) hα_nn he_ger hPposR
        (Nat.cast_nonneg Fc) hF_simple hS_rat hα_end hα_mid
        (by exact_mod_cast (by omega : e < 2 * j)) (by exact_mod_cast hje) hdcr)
  exact_mod_cast hL_lt_real

/-! ## 4. Main Theorems: Theorem R1 for all dyadic rates `1/2^r` (`ν ≥ 3*r + 3`) -/

theorem four_mul_le_two_pow {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem err_bound_dyadic {r ν : ℕ} (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν) :
    4 * (100 * 2 ^ r * 2 ^ ν) ^ 2 ≤ 2 ^ (2 ^ (ν - r)) := by
  have h100 : 4 * (100 : ℕ) ^ 2 ≤ 2 ^ 16 := by norm_num
  have hlhs : 4 * (100 * 2 ^ r * 2 ^ ν) ^ 2 ≤ 2 ^ (16 + 2 * r + 2 * ν) := by
    calc 4 * (100 * 2 ^ r * 2 ^ ν) ^ 2
        = (4 * 100 ^ 2) * (2 ^ r) ^ 2 * (2 ^ ν) ^ 2 := by ring
      _ ≤ 2 ^ 16 * 2 ^ (2 * r) * 2 ^ (2 * ν) := by
          rw [← pow_mul, ← pow_mul, mul_comm r 2, mul_comm ν 2]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h100)
      _ = 2 ^ (16 + 2 * r + 2 * ν) := by rw [pow_add, pow_add]
  refine hlhs.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  set m := ν - r with hmdef
  have hm_ge : 2 * r + 3 ≤ m := by omega
  have hν_eq : ν = m + r := by omega
  have hkey : 16 + 4 * r + 2 * m ≤ 2 ^ m := by
    rcases lt_or_ge m 6 with hm_lt | hm6
    · have hm5eq : m = 5 := by omega
      have hr1 : r = 1 := by omega
      rw [hm5eq, hr1]; norm_num
    · have hlin : 16 + 4 * r + 2 * m ≤ 4 * m + 10 := by omega
      have h6 : ∀ t : ℕ, 6 ≤ t → 4 * t + 10 ≤ 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => norm_num
        | succ u hu ih => rw [pow_succ]; omega
      exact hlin.trans (h6 m hm6)
  omega

/-- **Theorem R1 at dyadic rate `1/2^r`, `n = 2^ν` (`ν ≥ 3*r + 3`), given `IL₃` for centres.** -/
theorem r1_dyadic_pow2_of_ilBound {F : Type*} [Field F] [DecidableEq F]
    {ζ : F} (r ν : ℕ) (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν))
    (hIL : ∀ u : F → F, ILBound (muSet ζ (2 ^ ν)) (synd (muSet ζ (2 ^ ν)) u) 3) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  set n := 2 ^ ν with hndef
  set q := 2 ^ r with hqdef
  set k := 2 ^ (ν - r) with hkdef
  set e := n - k - 1 with hedef
  set P := n.choose e / n with hPdef
  have hqk : q * k = n := by
    rw [hqdef, hkdef, hndef, ← pow_add, show r + (ν - r) = ν by omega]
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hk3 : 3 ≤ k := by
    have : 2 ^ 5 ≤ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn8 : 8 * q ^ 3 ≤ q * k := by
    rw [hqk, hndef, hqdef, ← pow_mul, show 8 = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2k : 2 * k ≤ n := by rw [← hqk]; exact Nat.mul_le_mul_right k hq2
  have hn_pos : 0 < n := by positivity
  have hodd : Odd e := by
    obtain ⟨a, ha⟩ : Even n := Nat.even_pow.mpr ⟨even_two, by omega⟩
    obtain ⟨b, hb⟩ : Even k := Nat.even_pow.mpr ⟨even_two, by omega⟩
    refine ⟨a - b - 1, ?_⟩
    omega
  have hPc : ∀ s, s < n → n * cnt n (range n) e s = n.choose e :=
    fun s hs => cnt_range_odd (ν := ν) (by omega) hodd (by omega) s hs
  have hcntP : ∀ s, s < n → cnt n (range n) e s = P := by
    intro s hs; rw [hPdef, ← hPc s hs, Nat.mul_div_cancel_left _ hn_pos]
  have hPmul : q * k * P = (q * k).choose (q * k - k - 1) := by
    rw [hqk, ← hcntP 0 hn_pos]; exact hPc 0 hn_pos
  have herr : 4 * (100 * q * (q * k)) ^ 2 ≤ 2 ^ k := by
    rw [hqk]; exact err_bound_dyadic hr hν
  have hD := dom_muSet hζ hn_pos
  have hnonrat : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P := by
    intro u L hL hnr
    rcases r1_core hD (k := k) (by omega) (by omega) u 3 (hIL u) L hL with
      h | ⟨hrat, _, _⟩ | ⟨_, j, y0, z0, Fc, M, S, hj1, hje, hy0, hLc, hS, hF, hdc⟩
    · have hlt := numeric_dyadic_gen q k 1 0 0 L.card L.card P hq2 hk3 hn8 le_rfl
        (by rw [hqk]; omega) herr hPmul (by simp; positivity) (by rw [hqk]; exact h)
        (by simp) (by simp)
      exact hlt
    · exact absurd hrat hnr
    · set B_real : ℝ := ((n - 1).choose (e - 1) : ℝ)
        + ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)
      have hB1 : ∀ s, s < n → cnt n ((range n).erase 0) (e - 1) s ≤ Nat.floor (B_real / (n : ℝ)) := by
        intro s hs
        have hsh := cnt_erase_zero_le_sharp (ν := ν) (k := k) h2k (by omega) hs
        have he1 : n - k - 2 = e - 1 := by omega
        rw [he1] at hsh
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by positivity)]
        have : ((n * cnt n ((range n).erase 0) (e - 1) s : ℕ) : ℝ) ≤ B_real := hsh
        push_cast at this; linarith
      have hF1 := hF.trans (card_anchor_class_le_gen hζ hn_pos _ hB1 y0 z0 hy0)
      have hF2 : ((q * k * Fc : ℕ) : ℝ) ≤ ((q * k - 1).choose (q * k - k - 2) : ℝ)
          + ((q * k - 1 : ℕ) : ℝ) * Real.sqrt (max ((q * k).choose k) ((q * k).choose (k + 1)) : ℝ) := by
        have hle_nat : n * Fc ≤ n * Nat.floor (B_real / (n : ℝ)) := Nat.mul_le_mul_left n hF1
        have hle_r : ((n * Fc : ℕ) : ℝ) ≤ (n : ℝ) * (Nat.floor (B_real / (n : ℝ)) : ℝ) := by
          exact_mod_cast hle_nat
        have hfl : (Nat.floor (B_real / (n : ℝ)) : ℝ) ≤ B_real / (n : ℝ) :=
          Nat.floor_le (by positivity)
        have hfin : (n : ℝ) * (Nat.floor (B_real / (n : ℝ)) : ℝ) ≤ B_real := by
          have := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ (n : ℝ))
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        have hEq2 : n - k - 2 = e - 1 := by omega
        rw [hqk, hEq2]
        exact hle_r.trans hfin
      exact numeric_dyadic_gen q k j Fc M S L.card P hq2 hk3 hn8 hj1
        (by rw [hqk]; exact hje) herr hPmul hF2 (by rw [hqk]; exact hS)
        (by rw [hqk]; exact hdc) hLc
  have hle : ∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P := by
    intro u L hL
    by_cases hnr : HasRep (synd (muSet ζ n) u) e ∅
    · rcases r1_core hD (k := k) (by omega) (by omega) u 3 (hIL u) L hL with
        h | ⟨_, z0, hz⟩ | ⟨hnr', _⟩
      · exact (numeric_dyadic_gen q k 1 0 0 L.card L.card P hq2 hk3 hn8 le_rfl
          (by rw [hqk]; omega) herr hPmul (by simp; positivity) (by rw [hqk]; exact h)
          (by simp) (by simp)).le
      · exact hz.trans (card_class_le_gen hζ hn_pos hodd P (fun s hs => (hcntP s hs).le) z0)
      · exact absurd hnr hnr'
    · exact (hnonrat u L hL hnr).le
  have hatt : ∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P := by
    obtain ⟨u, L, hL, hc⟩ := attained hζ (k := k) (by omega) (by omega) (-1) (by norm_num)
    refine ⟨u, L, hL, ?_⟩
    have h1 := card_class_le_gen hζ hn_pos hodd P (fun s hs => (hcntP s hs).le) (-1)
    have h2 := le_card_class_gen hζ hodd
    rw [hcntP 0 hn_pos] at h2
    exact le_antisymm (hc ▸ h1) (hc ▸ h2)
  refine ⟨hle, hatt, hnonrat, fun u L hL hPeq => ?_⟩
  by_contra hnr
  have := hnonrat u L hL hnr
  rw [hPeq] at this
  exact lt_irrefl _ this

/-- **Theorem R1 at every dyadic rate `1/2^r`, `n = 2^ν ≥ 2^(3r + 3)`, characteristic `0`.** -/
theorem r1_dyadic_pow2_charZero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {ζ : F} (r ν : ℕ) (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_of_ilBound r ν hr hν hζ (fun _ =>
    ilBound_charZero ν (muSet ζ (2 ^ ν)) (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

/-- **Theorem R1 at every dyadic rate `1/2^r`, `n = 2^ν ≥ 2^(3r + 3)`, characteristic `p > 12^(n/2)`.** -/
theorem r1_dyadic_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (r ν : ℕ) (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν)
    (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hcl := classifies_of_charP_gen (m := m) (by omega) p (by simpa using hp) hζ
  exact r1_dyadic_pow2_of_ilBound r (m + 1) hr hν hζ (fun _ =>
    ilBound_of_classifies (by omega) hζ hcl (muSet ζ (2 ^ (m + 1)))
      (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

/-- In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge for all dyadic rates, char `0`. -/
theorem closeCodewords_dyadic_pow2_charZero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {ζ : F} (r ν : ℕ) (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).ncard ≤ P) ∧
    (∃ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).ncard = P) := by
  obtain ⟨hle, ⟨u, L, hL, hcard⟩, -, -⟩ := r1_dyadic_pow2_charZero r ν hr hν hζ
  have hkn : 2 ^ (ν - r) + 1 ≤ 2 ^ ν := by
    have hmul : 2 ^ (ν - r) * 2 ≤ 2 ^ ν := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (ν - r) := by positivity
    omega
  refine ⟨fun y => closeCodewords_le_ofN hζ hkn _ hle y, ?_⟩
  refine ⟨fun i => u (domN hζ i), ?_⟩
  have hub := (closeCodewords_le_ofN hζ hkn _ hle (fun i => u (domN hζ i))).2
  have hlb := closeCodewords_ge_ofN hζ hkn _ hle u L hL
  exact le_antisymm hub (hcard ▸ hlb)

/-- In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge for all dyadic rates,
characteristic `p > 12^(n/2)`. -/
theorem closeCodewords_dyadic_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (r ν : ℕ) (hr : 1 ≤ r) (hν : 3 * r + 3 ≤ ν)
    (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ y : Fin n → K,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → K)) y e).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → K)) y e).ncard ≤ P) ∧
    (∃ y : Fin n → K,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → K)) y e).ncard = P) := by
  obtain ⟨hle, ⟨u, L, hL, hcard⟩, -, -⟩ := r1_dyadic_pow2_of_charP p r ν hr hν hp hζ
  have hkn : 2 ^ (ν - r) + 1 ≤ 2 ^ ν := by
    have hmul : 2 ^ (ν - r) * 2 ≤ 2 ^ ν := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (ν - r) := by positivity
    omega
  refine ⟨fun y => closeCodewords_le_ofN hζ hkn _ hle y, ?_⟩
  refine ⟨fun i => u (domN hζ i), ?_⟩
  have hub := (closeCodewords_le_ofN hζ hkn _ hle (fun i => u (domN hζ i))).2
  have hlb := closeCodewords_ge_ofN hζ hkn _ hle u L hL
  exact le_antisymm hub (hcard ▸ hlb)

/-- Named Corollary: **Rate `1/4`, all `n = 2^ν ≥ 512` (`ν ≥ 9`), characteristic `0`.** -/
theorem r1_rate_quarter_pow2_charZero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {ζ : F} (ν : ℕ) (hν : 9 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 2)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_charZero 2 ν (by norm_num) (by omega) hζ

/-- Named Corollary: **Rate `1/8`, all `n = 2^ν ≥ 4096` (`ν ≥ 12`), characteristic `0`.** -/
theorem r1_rate_eighth_pow2_charZero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {ζ : F} (ν : ℕ) (hν : 12 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 3)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_charZero 3 ν (by norm_num) (by omega) hζ

/-- Named Corollary: **Rate `1/16`, all `n = 2^ν ≥ 32768` (`ν ≥ 15`), characteristic `0`.** -/
theorem r1_rate_sixteenth_pow2_charZero {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    {ζ : F} (ν : ℕ) (hν : 15 ≤ ν) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 4)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ n) u k p) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_charZero 4 ν (by norm_num) (by omega) hζ

/-- Named Corollary: **Rate `1/4`, all `n = 2^ν ≥ 512`, char `p > 12^(n/2)`.** -/
theorem r1_rate_quarter_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (ν : ℕ) (hν : 9 ≤ ν) (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 2)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_of_charP p 2 ν (by norm_num) (by omega) hp hζ

/-- Named Corollary: **Rate `1/8`, all `n = 2^ν ≥ 4096`, char `p > 12^(n/2)`.** -/
theorem r1_rate_eighth_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (ν : ℕ) (hν : 12 ≤ ν) (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 3)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_of_charP p 3 ν (by norm_num) (by omega) hp hζ

/-- Named Corollary: **Rate `1/16`, all `n = 2^ν ≥ 32768`, char `p > 12^(n/2)`.** -/
theorem r1_rate_sixteenth_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (ν : ℕ) (hν : 15 ≤ ν) (hp : 12 ^ (2 ^ (ν - 1)) < p) (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - 4)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) :=
  r1_dyadic_pow2_of_charP p 4 ν (by norm_num) (by omega) hp hζ

end ArkLib.ProximityGap.Frontier.S16L29R1
