/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Lane 29 — the numeric step of Theorem R1 at rate `1/2` for all `n ≥ 128`

`numeric_gen`: with `n = 2e + 2`, `k = e + 1`, `e ≥ 63`, `P = C(n,e)/n`, the counting
constraints coming out of `r1_core` force `20 |L| ≤ 19 P`. The class counts used are the
character bounds of `_S16L29ClassCountChar`: the exact class `C(n,e)/n` and the anchored class
`(C(n-1,e-1) + (n-1)·n·2^k)/n`.

The proof splits on the anchor complexity `j`:

* `j ≤ e - j`: `a/b = 2j/e`, and the full-member term is at most `0.501 P (e - 2)/e`;
* `j > e - j`: `b ≥ e(e-1)/2`.

Each case closes with one polynomial inequality in `e ≥ 63`. The binomial identities
`C(n,e-2)/C(n,e) = e(e-1)/((e+4)(e+3))` and `C(n,e+1)/C(n,e) = (e+2)/(e+1)` are exact.
`2^k (n-1) n ≤ C(n,e)/1000` uses `4^k ≤ (2k+1) C(2k,k)` and `2000(2k+1)^3 ≤ 2^k` for `k ≥ 64`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

/-! ## 1. Two real-variable cases -/

theorem numeric_case1 (E J t p Fc M S L C : ℝ) (hE : 63 ≤ E) (hJ : 1 ≤ J) (h2J : 2 * J ≤ E)
    (ht : t = E - 1 - J) (hp : 0 < p) (_hFc0 : 0 ≤ Fc) (_hM0 : 0 ≤ M) (hS0 : 0 ≤ S)
    (hF : Fc ≤ 501 / 1000 * p) (hS : (E + 3) * S ≤ 4 * p)
    (hC : (E + 4) * (6 * C) ≤ 12 * (E + 1) * E * p)
    (hdc : Fc * (2 * J * t) + M * (E * t) ≤ 6 * C) (hL : L ≤ Fc + M + S) :
    20 * L ≤ 19 * p := by
  have ht0 : E / 2 - 1 ≤ t := by rw [ht]; linarith
  have htpos : 0 < t := by linarith
  have hb : 0 < E * t := by positivity
  have h1 := mul_le_mul_of_nonneg_left hL hb.le
  have hEJ : 0 ≤ t * (E - 2 * J) := mul_nonneg htpos.le (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hF hEJ
  have h3 : t * (E - 2 * J) ≤ t * (E - 2) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
  have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 501 / 1000 * p)
  have h4 : 6 * C ≤ 12 * E * p := by
    have : (E + 4) * (6 * C) ≤ (E + 4) * (12 * E * p) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h5 : E * S ≤ 4 * p := by nlinarith
  have h5' := mul_le_mul_of_nonneg_left h5 htpos.le
  have h6 : 12 * E * p ≤ 25 * p * t := by nlinarith
  have h7 : E * t * L ≤ p * t * (501 / 1000 * (E - 2) + 29) := by nlinarith
  have h8 : p * t * (501 / 1000 * (E - 2) + 29) ≤ p * t * (19 / 20 * E) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : E * t * (20 * L) ≤ E * t * (19 * p) := by nlinarith
  exact le_of_mul_le_mul_left h9 hb

theorem poly_case2 (E : ℝ) (hE : 63 ≤ E) :
    24 * (E + 1) * (E + 3) ≤ (E - 1) * (E + 4) * (449 / 1000 * E - 2653 / 1000) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hE),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hE)) (sub_nonneg.mpr hE)]

theorem numeric_case2 (E a b p Fc M S L C : ℝ) (hE : 63 ≤ E) (ha : 0 ≤ a)
    (hb2 : E * (E - 1) / 2 ≤ b) (hp : 0 < p) (hFc0 : 0 ≤ Fc) (_hM0 : 0 ≤ M) (_hS0 : 0 ≤ S)
    (hF : Fc ≤ 501 / 1000 * p) (hS : (E + 3) * S ≤ 4 * p)
    (hC : (E + 4) * (6 * C) ≤ 12 * (E + 1) * E * p)
    (hdc : Fc * a + M * b ≤ 6 * C) (hL : L ≤ Fc + M + S) :
    20 * L ≤ 19 * p := by
  have hbpos : 0 < b := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hL hbpos.le
  have hFa : 0 ≤ Fc * a := mul_nonneg hFc0 ha
  have h2 := mul_le_mul_of_nonneg_left hF hbpos.le
  have hpoly := poly_case2 E hE
  have hbr : 0 ≤ 449 / 1000 * E - 2653 / 1000 := by linarith
  -- (E+3)(E+4)(6C + bS) ≤ 449/1000 p b (E+3)(E+4)
  have hk1 : (E + 3) * ((E + 4) * (6 * C)) ≤ (E + 3) * (12 * (E + 1) * E * p) :=
    mul_le_mul_of_nonneg_left hC (by linarith)
  have hk2 : (E + 4) * (b * ((E + 3) * S)) ≤ (E + 4) * (b * (4 * p)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hbpos.le) (by linarith)
  have hk3 : 12 * (E + 1) * E * (E + 3) ≤ b * ((E + 4) * (449 / 1000 * E - 2653 / 1000)) := by
    have hq : 0 ≤ (E + 4) * (449 / 1000 * E - 2653 / 1000) := mul_nonneg (by linarith) hbr
    have := mul_le_mul_of_nonneg_right hb2 hq
    nlinarith
  have hk3' := mul_le_mul_of_nonneg_left hk3 hp.le
  have hsum : (E + 3) * (E + 4) * (6 * C + b * S)
      ≤ (E + 3) * (E + 4) * (449 / 1000 * p * b) := by nlinarith
  have hsum' : 6 * C + b * S ≤ 449 / 1000 * p * b :=
    le_of_mul_le_mul_left hsum (by positivity)
  have h9 : b * (20 * L) ≤ b * (19 * p) := by nlinarith
  exact le_of_mul_le_mul_left h9 hbpos

/-! ## 2. The error term -/

theorem two_pow_ge (k : ℕ) (hk : 64 ≤ k) : 2000 * (2 * k + 1) ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hx : 129 ≤ 2 * k + 1 := by omega
      have hx3 : (2 * k + 1) * (2 * k + 1) * 129 ≤ (2 * k + 1) * (2 * k + 1) * (2 * k + 1) :=
        Nat.mul_le_mul_left _ hx
      have : (2 * (k + 1) + 1) ^ 3 ≤ 2 * (2 * k + 1) ^ 3 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring]
        nlinarith
      calc 2000 * (2 * (k + 1) + 1) ^ 3 ≤ 2000 * (2 * (2 * k + 1) ^ 3) :=
            Nat.mul_le_mul_left _ this
        _ = 2 * (2000 * (2 * k + 1) ^ 3) := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (k + 1) := by ring

theorem err_le (e : ℕ) (he : 63 ≤ e) :
    1000 * ((2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1))) ≤ (2 * e + 2).choose e := by
  have hc := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (e + 1)
  have hid := Nat.choose_succ_right_eq (2 * (e + 1)) e
  rw [show 2 * (e + 1) - e = e + 2 by omega] at hid
  have h2 := two_pow_ge (e + 1) (by omega)
  have h4 : (4 : ℕ) ^ (e + 1) = 2 ^ (e + 1) * 2 ^ (e + 1) := by
    rw [← mul_pow]; norm_num
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  rw [show 2 * (e + 1) = 2 * e + 2 by ring] at hc hid
  rw [h4] at hc
  -- C(2k,k) (k) = C(2k,k-1) (k+1), k = e+1
  have hpos : 0 < (e + 2) * (2 * (e + 1) + 1) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hA : (2 * e + 1) * (e + 2) ≤ (2 * (e + 1) + 1) ^ 2 := by nlinarith
  calc 1000 * ((2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1))) * ((e + 2) * (2 * (e + 1) + 1))
      = 2 ^ (e + 1) * (e + 1) * (2000 * ((2 * e + 1) * (e + 2)) * (2 * (e + 1) + 1)) := by ring
    _ ≤ 2 ^ (e + 1) * (e + 1) * (2000 * (2 * (e + 1) + 1) ^ 3) := by
        apply Nat.mul_le_mul_left
        nlinarith
    _ ≤ 2 ^ (e + 1) * (e + 1) * 2 ^ (e + 1) := Nat.mul_le_mul_left _ h2
    _ = (2 ^ (e + 1) * 2 ^ (e + 1)) * (e + 1) := by ring
    _ ≤ (2 * (e + 1) + 1) * (2 * e + 2).choose (e + 1) * (e + 1) := Nat.mul_le_mul_right _ hc
    _ = (2 * e + 2).choose e * ((e + 2) * (2 * (e + 1) + 1)) := by rw [mul_assoc, hid]; ring

/-! ## 3. The numeric step -/

theorem numeric_gen (e j Fc M S L P : ℕ) (he : 63 ≤ e) (hj1 : 1 ≤ j) (hje : j + 1 ≤ e)
    (hP : (2 * e + 2) * P = (2 * e + 2).choose e)
    (hF : (2 * e + 2) * Fc ≤ (2 * e + 1).choose (e - 1) + (2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1)))
    (hS : S * (e + 3).choose (e + 1) ≤ (2 * e + 2).choose (e + 1))
    (hdc : Fc * (2 * (j * (e - j) - j)) + M * (e * (e - 1 - min j (e - j)))
      ≤ 2 * 3 * (2 * e + 2).choose (e - 2))
    (hL : L ≤ Fc + M + S) : 20 * L ≤ 19 * P := by
  obtain ⟨d, rfl⟩ : ∃ d, e = j + 1 + d := ⟨e - j - 1, by omega⟩
  set e := j + 1 + d with hedef
  -- binomial identities
  have i1 := Nat.choose_succ_right_eq (2 * e + 2) e
  rw [show 2 * e + 2 - e = e + 2 by omega] at i1
  have i2 := Nat.choose_succ_right_eq (2 * e + 2) (e - 1)
  rw [show e - 1 + 1 = e by omega, show 2 * e + 2 - (e - 1) = e + 3 by omega] at i2
  have i3 := Nat.choose_succ_right_eq (2 * e + 2) (e - 2)
  rw [show e - 2 + 1 = e - 1 by omega, show 2 * e + 2 - (e - 2) = e + 4 by omega] at i3
  have i4 := Nat.add_one_mul_choose_eq (2 * e + 1) (e - 1)
  rw [show e - 1 + 1 = e by omega, show 2 * e + 1 + 1 = 2 * e + 2 by ring] at i4
  have i5 : (e + 3).choose (e + 1) = (e + 3).choose 2 := by
    rw [show e + 3 = (e + 1) + 2 by ring, Nat.choose_symm_add]
  have herr := err_le e he
  -- casts
  have hE : (63 : ℝ) ≤ e := by exact_mod_cast he
  have hP' := congrArg (Nat.cast (R := ℝ)) hP
  push_cast at hP'
  have hPpos : (0 : ℝ) < P := by
    have hQpos : 0 < ((2 * e + 2).choose e) := Nat.choose_pos (by omega)
    have : (0 : ℝ) < ((2 * e + 2).choose e) := by exact_mod_cast hQpos
    nlinarith
  -- full members
  have hF' : Fc ≤ 501 / 1000 * (P : ℝ) ∧ (0 : ℝ) ≤ Fc := by
    have a1 : (((2 * e + 2) * Fc : ℕ) : ℝ) ≤ (((2 * e + 1).choose (e - 1) : ℕ) : ℝ)
        + (((2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1)) : ℕ) : ℝ) := by exact_mod_cast hF
    push_cast at a1
    have a2 := congrArg (Nat.cast (R := ℝ)) i4
    push_cast at a2
    have a3 := (Nat.cast_le (α := ℝ)).mpr herr
    push_cast at a3
    refine ⟨?_, by positivity⟩
    have hN : (0 : ℝ) < 2 * (e : ℝ) + 2 := by linarith
    have c1 := mul_le_mul_of_nonneg_left a1 hN.le
    have hNP := mul_pos hN hPpos
    have b1 : (2 * (e : ℝ) + 2) * ((2 * (e : ℝ) + 2) * (Fc : ℝ))
        ≤ (2 * (e : ℝ) + 2) * (501 / 1000 * ((2 * (e : ℝ) + 2) * P)) := by
      nlinarith [mul_le_mul_of_nonneg_left (show (e : ℝ) ≤ 501 / 1000 * (2 * e + 2) by linarith)
        hNP.le]
    have b2 := le_of_mul_le_mul_left b1 hN
    have b3 : (2 * (e : ℝ) + 2) * (Fc : ℝ) ≤ (2 * (e : ℝ) + 2) * (501 / 1000 * P) := by linarith
    exact le_of_mul_le_mul_left b3 hN
  -- short members
  have hS' : ((e : ℝ) + 3) * (S : ℝ) ≤ 4 * P := by
    have a1 : (S : ℝ) * ((e + 3).choose 2 : ℕ) ≤ ((2 * e + 2).choose (e + 1) : ℕ) := by
      rw [← i5]; exact_mod_cast hS
    rw [Nat.cast_choose_two] at a1
    have a2 := congrArg (Nat.cast (R := ℝ)) i1
    push_cast at a2
    push_cast at a1
    have hE1 : (0 : ℝ) < (e : ℝ) + 1 := by linarith
    have hE2 : (0 : ℝ) < (e : ℝ) + 2 := by linarith
    have b1 : ((e : ℝ) + 2) * (((e : ℝ) + 1) * (((e : ℝ) + 3) * S))
        ≤ ((e : ℝ) + 2) * (((e : ℝ) + 1) * (4 * P)) := by
      nlinarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left b1 hE2) hE1
  -- non-full members
  have hC' : ((e : ℝ) + 4) * (6 * (((2 * e + 2).choose (e - 2) : ℕ) : ℝ))
      ≤ 12 * ((e : ℝ) + 1) * (e : ℝ) * P := by
    have a2 := congrArg (Nat.cast (R := ℝ)) i2
    push_cast at a2
    have a3 := congrArg (Nat.cast (R := ℝ)) i3
    push_cast [Nat.cast_sub (by omega : 1 ≤ e)] at a3
    have hC0 : (0 : ℝ) ≤ (((2 * e + 2).choose (e - 1) : ℕ) : ℝ) := by positivity
    have hE3 : (0 : ℝ) < (e : ℝ) + 3 := by linarith
    have b1 : ((e : ℝ) + 3) * (((e : ℝ) + 4) * (((2 * e + 2).choose (e - 2) : ℕ) : ℝ))
        ≤ ((e : ℝ) + 3) * (((2 * e + 2).choose e) * (e : ℝ)) := by nlinarith
    have b2 := le_of_mul_le_mul_left b1 hE3
    nlinarith
  -- the case split on the anchor complexity
  have hsub : e - j = d + 1 := by omega
  have ha : 2 * (j * (e - j) - j) = 2 * (j * d) := by
    rw [hsub, Nat.mul_succ]; omega
  have hdc' := hdc
  rw [ha] at hdc'
  have hL' : (L : ℝ) ≤ Fc + M + S := by exact_mod_cast hL
  by_cases hcase : j ≤ d + 1
  · have hb : e * (e - 1 - min j (e - j)) = e * d := by
      rw [hsub, min_eq_left hcase]; congr 1; omega
    rw [hb] at hdc'
    have hdcR : (Fc : ℝ) * (2 * (j : ℝ) * d) + M * ((e : ℝ) * d)
        ≤ 6 * (((2 * e + 2).choose (e - 2) : ℕ) : ℝ) := by
      have : ((Fc * (2 * (j * d)) + M * (e * d) : ℕ) : ℝ)
          ≤ ((2 * 3 * (2 * e + 2).choose (e - 2) : ℕ) : ℝ) := by exact_mod_cast hdc'
      push_cast at this
      linarith
    have h := numeric_case1 (e : ℝ) j d P Fc M S L _ hE (by exact_mod_cast hj1)
      (by rw [hedef]; push_cast; have : (j : ℝ) ≤ d + 1 := by exact_mod_cast hcase
          linarith)
      (by rw [hedef]; push_cast; ring) hPpos hF'.2 (by positivity) (by positivity)
      hF'.1 hS' hC' hdcR hL'
    exact_mod_cast h
  · have hb : e * (e - 1 - min j (e - j)) = e * (j - 1) := by
      rw [hsub, min_eq_right (by omega)]; congr 1; omega
    rw [hb] at hdc'
    have hdcR : (Fc : ℝ) * (2 * (j * d : ℕ)) + M * ((e : ℝ) * ((j - 1 : ℕ) : ℝ))
        ≤ 6 * (((2 * e + 2).choose (e - 2) : ℕ) : ℝ) := by
      have : ((Fc * (2 * (j * d)) + M * (e * (j - 1)) : ℕ) : ℝ)
          ≤ ((2 * 3 * (2 * e + 2).choose (e - 2) : ℕ) : ℝ) := by exact_mod_cast hdc'
      push_cast at this ⊢
      linarith
    have hb2 : (e : ℝ) * ((e : ℝ) - 1) / 2 ≤ (e : ℝ) * ((j - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj1, Nat.cast_one, hedef]
      have : (d : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : d + 2 ≤ j)
      push_cast
      nlinarith
    have h := numeric_case2 (e : ℝ) _ _ P Fc M S L _ hE (by positivity) hb2 hPpos hF'.2
      (by positivity) (by positivity) hF'.1 hS' hC' hdcR hL'
    exact_mod_cast h

#print axioms numeric_gen

end ArkLib.ProximityGap.Frontier.S16L29R1
