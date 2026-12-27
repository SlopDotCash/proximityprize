/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Half-rate lists at 353/500 and 1411/2000 agreement (`half-list-joint-occupancy.md`)

Standalone Mathlib-only formalization of the core algebraic, valuation, Cauchy-Schwarz occupancy,
radial-site fraction, and exact parameter results from
`docs/research/proximity-gap/half-list-joint-occupancy.md`
(`scripts/probes/probe_half_joint_occupancy.py`):

1. **`quartic_disc_identity` and `quartic_disc_valuation_bounds`:** exact expansion
   `4 I^3 - J^2 = 27 * disc16` over any `CommRing R` (16 nonzero monomials, all of degree `6`
   and index weight `12`) and the exact valuation lower bounds under the linear-equation order
   profile `phiLin j o = max (o - j - 1) (if j < o then 1 else 0)`: at least `1, 3, 7` at
   `o = 2, 3, 4`, and at least `6 * (o - 1) - 12` for all `o >= 5`.
2. **`quad_syzygy_and_colength`:** for `v = 2`, the degree-`m` identities
   `U^2 a0 + U S a1 + S^2 a2 = 0` and `U a1 + 2 S a2 = 0` over any `CommRing R` imply
   `S^2 a2 = U^2 a0` and the exact kernel syzygy `(S^2 - 2 t U S) a2 - U^2 (a0 + t a1) = 0`
   for every scalar `t`; also verifies `phiQuad` monotonicity.
3. **`content_monotone` and `content_occ_cs`:** content monotonicity
   `H + p (phi - H) <= h + p max(phi - h, 0)` for `H <= h`, `0 <= p <= 1`, and the square-root-free
   Cauchy-Schwarz bound `E[p_x 1_{x in C}] <= s c + sigma / 2` for `|C| <= c n`.
4. **`radial_site_fraction_bound`:** derives
   `J <= (b + 2) * (1 - s^2 / U)` over `ℝ` from the weighted slope-overlap second moment bound
   `sum_{nonrad} ((b+2)/(b+1)) p_x^2 + sum_{rad} p_x^2 <= n U`.
5. **`half_joint_occupancy_params`:** exact arithmetic checks at `n = 2^30`, `R = 1/2`:
   - `s = 353/500`, `L = 500000`, `b0 = 16`, cap `1,000,016`, radius `315,680,096`;
   - `s = 1411/2000`, `L = 600000`, `b0 = 18`, cap `1,200,018`, radius `316,216,967`.

This file does NOT formalize scalarization, the 143/121 and 204/155 order-20000 dual interval
certificates, generic Bezout/resultant degree bounds, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.HalfListJointOccupancy

open Finset

/-! ### 1. Binary quartic invariants, 16-term discriminant, and valuations -/

def invI {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) : R :=
  b2 ^ 2 - 3 * b1 * b3 + 12 * b0 * b4

def invJ {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) : R :=
  2 * b2 ^ 3 - 9 * b1 * b2 * b3 + 27 * b0 * b3 ^ 2 + 27 * b1 ^ 2 * b4 - 72 * b0 * b2 * b4

def disc16 {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) : R :=
  b1 ^ 2 * b2 ^ 2 * b3 ^ 2
    - 4 * b1 ^ 2 * b2 ^ 3 * b4
    - 4 * b1 ^ 3 * b3 ^ 3
    + 18 * b1 ^ 3 * b2 * b3 * b4
    - 27 * b1 ^ 4 * b4 ^ 2
    - 4 * b0 * b2 ^ 3 * b3 ^ 2
    + 16 * b0 * b2 ^ 4 * b4
    + 18 * b0 * b1 * b2 * b3 ^ 3
    - 80 * b0 * b1 * b2 ^ 2 * b3 * b4
    - 6 * b0 * b1 ^ 2 * b3 ^ 2 * b4
    + 144 * b0 * b1 ^ 2 * b2 * b4 ^ 2
    - 27 * b0 ^ 2 * b3 ^ 4
    + 144 * b0 ^ 2 * b2 * b3 ^ 2 * b4
    - 128 * b0 ^ 2 * b2 ^ 2 * b4 ^ 2
    - 192 * b0 ^ 2 * b1 * b3 * b4 ^ 2
    + 256 * b0 ^ 3 * b4 ^ 3

theorem quartic_disc_identity {R : Type*} [CommRing R] (b0 b1 b2 b3 b4 : R) :
    4 * (invI b0 b1 b2 b3 b4) ^ 3 - (invJ b0 b1 b2 b3 b4) ^ 2 =
      27 * disc16 b0 b1 b2 b3 b4 := by
  unfold invI invJ disc16
  ring

def phiLin (j o : ℕ) : ℕ :=
  max (o - j - 1) (if j < o then 1 else 0)

def disc16Exps : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (0, 2, 2, 2, 0), (0, 2, 3, 0, 1), (0, 3, 0, 3, 0), (0, 3, 1, 1, 1),
    (0, 4, 0, 0, 2), (1, 0, 3, 2, 0), (1, 0, 4, 0, 1), (1, 1, 1, 3, 0),
    (1, 1, 2, 1, 1), (1, 2, 0, 2, 1), (1, 2, 1, 0, 2), (2, 0, 0, 4, 0),
    (2, 0, 1, 2, 1), (2, 0, 2, 0, 2), (2, 1, 0, 1, 2), (3, 0, 0, 0, 3) ]

def monoVal (e : ℕ × ℕ × ℕ × ℕ × ℕ) (o : ℕ) : ℕ :=
  e.1 * phiLin 0 o + e.2.1 * phiLin 1 o + e.2.2.1 * phiLin 2 o +
    e.2.2.2.1 * phiLin 3 o + e.2.2.2.2 * phiLin 4 o

theorem quartic_disc_valuation_bounds :
    disc16Exps.length = 16 ∧
    (∀ e ∈ disc16Exps,
      e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 = 6 ∧
      e.2.1 + 2 * e.2.2.1 + 3 * e.2.2.2.1 + 4 * e.2.2.2.2 = 12) ∧
    (∀ e ∈ disc16Exps, 1 ≤ monoVal e 2) ∧
    (∀ e ∈ disc16Exps, 3 ≤ monoVal e 3) ∧
    (∀ e ∈ disc16Exps, 7 ≤ monoVal e 4) ∧
    (∀ e ∈ disc16Exps, ∀ o : ℕ, 5 ≤ o → 6 * (o - 1) - 12 ≤ monoVal e o) := by
  have hlen : disc16Exps.length = 16 := by decide
  have hdeg : ∀ e ∈ disc16Exps,
      e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 = 6 ∧
      e.2.1 + 2 * e.2.2.1 + 3 * e.2.2.2.1 + 4 * e.2.2.2.2 = 12 := by decide
  refine ⟨hlen, hdeg, by decide, by decide, by decide, ?_⟩
  intro e he o ho
  obtain ⟨hd, hw⟩ := hdeg e he
  have hphi : ∀ j ≤ 4, o - j - 1 ≤ phiLin j o := fun j _ => le_max_left _ _
  have h0 := hphi 0 (by omega)
  have h1 := hphi 1 (by omega)
  have h2 := hphi 2 (by omega)
  have h3 := hphi 3 (by omega)
  have h4 := hphi 4 (by omega)
  have hsum :
      e.1 * (o - 1) + e.2.1 * (o - 2) + e.2.2.1 * (o - 3) +
        e.2.2.2.1 * (o - 4) + e.2.2.2.2 * (o - 5) ≤ monoVal e o := by
    unfold monoVal
    gcongr
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hlin :
      6 * (o - 1) - 12 ≤
      e.1 * (o - 1) + e.2.1 * (o - 2) + e.2.2.1 * (o - 3) +
        e.2.2.2.1 * (o - 4) + e.2.2.2.2 * (o - 5) := by
    have ho1 : 1 ≤ o := by omega
    have ho2 : 2 ≤ o := by omega
    have ho3 : 3 ≤ o := by omega
    have ho4 : 4 ≤ o := by omega
    have ho5 : 5 ≤ o := by omega
    have ho12 : 12 ≤ 6 * (o - 1) := by omega
    zify [ho1, ho2, ho3, ho4, ho5, ho12] at hd hw ⊢
    nlinarith
  exact le_trans hlin hsum

/-! ### 2. Quadratic coefficient syzygy and `phiQuad` monotonicity -/

theorem quad_syzygy_and_colength {R : Type*} [CommRing R]
    (U S a0 a1 a2 t : R)
    (h0 : U ^ 2 * a0 + U * S * a1 + S ^ 2 * a2 = 0)
    (h1 : U * a1 + 2 * S * a2 = 0) :
    S ^ 2 * a2 = U ^ 2 * a0 ∧
    (S ^ 2 - 2 * t * U * S) * a2 - U ^ 2 * (a0 + t * a1) = 0 := by
  have hsym : S ^ 2 * a2 = U ^ 2 * a0 := by
    linear_combination S * h1 - h0
  refine ⟨hsym, ?_⟩
  linear_combination hsym - t * U * h1

def phiQuad (j o : ℕ) : ℕ :=
  max (o - j - 2) (max (if j < o then 1 else 0) (if j + 2 < o then 2 else 0))

theorem phiQuad_antitone (j a o : ℕ) (hja : j ≤ a) :
    phiQuad a o ≤ phiQuad j o ∧
    (phiQuad 0 o = if o = 0 then 0 else if o ≤ 2 then 1 else if o ≤ 4 then 2 else o - 2) := by
  constructor
  · unfold phiQuad
    split_ifs <;> omega
  · unfold phiQuad
    split_ifs <;> omega

/-! ### 3. Content monotonicity and square-root-free occupancy Cauchy-Schwarz -/

private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    have h1 : ∀ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        (S.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ S, f y + ∑ y ∈ S, f y ^ 2 := by
      intro x _
      have hexp : ∀ y ∈ S, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y _ =>
        by ring
      rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hmid : ∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y = 2 * (∑ x ∈ S, f x) ^ 2 := by
      have : ∀ x ∈ S, 2 * f x * ∑ y ∈ S, f y = (2 * ∑ y ∈ S, f y) * f x := fun _ _ => by ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid,
      sum_const, nsmul_eq_mul]
    ring
  linarith

theorem content_occ_cs {α : Type*}
    (X C : Finset α) (p : α → ℝ) (s c sigma : ℝ)
    (hCX : C ⊆ X) (hn : 0 < X.card) (hsigma : 0 ≤ sigma)
    (hs : 0 ≤ s)
    (hCc : (C.card : ℝ) ≤ c * (X.card : ℝ))
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hvar : ∑ x ∈ X, (p x - s) ^ 2 ≤ (X.card : ℝ) * sigma ^ 2) :
    (∑ x ∈ C, p x) / (X.card : ℝ) ≤ s * c + sigma / 2 := by
  classical
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hn
  set D : Finset α := X \ C
  have hpart : ∀ f : α → ℝ, ∑ x ∈ C, f x + ∑ x ∈ D, f x = ∑ x ∈ X, f x := fun f => by
    have := sum_sdiff hCX (f := f); linarith
  have hcard : (C.card : ℝ) + (D.card : ℝ) = (X.card : ℝ) := by
    have : C.card + D.card = X.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hCX]
    exact_mod_cast this
  set u : ℝ := ∑ x ∈ C, (p x - s)
  have hu_sum : u = ∑ x ∈ C, p x - (C.card : ℝ) * s := by
    simp only [u, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hzero : u + ∑ x ∈ D, (p x - s) = 0 := by
    rw [hpart (fun x => p x - s), sum_sub_distrib, hp_sum, sum_const, nsmul_eq_mul]
    ring
  have hneg : ∑ x ∈ D, (p x - s) = -u := by linarith
  have hcsC : u ^ 2 ≤ (C.card : ℝ) * ∑ x ∈ C, (p x - s) ^ 2 :=
    sq_sum_le_card_mul_sum_sq' C (fun x => p x - s)
  have hcsD : u ^ 2 ≤ (D.card : ℝ) * ∑ x ∈ D, (p x - s) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq' D (fun x => p x - s)
    rw [hneg, neg_sq] at h1
    exact h1
  set a : ℝ := (C.card : ℝ)
  set b : ℝ := (D.card : ℝ)
  set n : ℝ := (X.card : ℝ)
  set sC : ℝ := ∑ x ∈ C, (p x - s) ^ 2
  set sD : ℝ := ∑ x ∈ D, (p x - s) ^ 2
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _
  have hb_nn : 0 ≤ b := Nat.cast_nonneg _
  have hcomb : n * u ^ 2 ≤ a * b * (sC + sD) := by
    have h1 : b * u ^ 2 ≤ a * b * sC := by nlinarith
    have h2 : a * u ^ 2 ≤ a * b * sD := by nlinarith
    rw [← hcard]; linarith
  have hab : a * b ≤ n ^ 2 / 4 := by nlinarith [sq_nonneg (a - b), hcard]
  have hs_le : sC + sD ≤ n * sigma ^ 2 := by
    rw [hpart (fun x => (p x - s) ^ 2)]
    exact hvar
  have hs_nn : 0 ≤ sC + sD := by
    have : 0 ≤ sC := sum_nonneg fun _ _ => sq_nonneg _
    have : 0 ≤ sD := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hu2 : u ^ 2 ≤ (n * sigma / 2) ^ 2 := by
    have hmul : n * u ^ 2 ≤ n * (n * sigma / 2) ^ 2 := by
      calc
        n * u ^ 2 ≤ a * b * (sC + sD) := hcomb
        _ ≤ (n ^ 2 / 4) * (n * sigma ^ 2) :=
            mul_le_mul hab hs_le hs_nn (by positivity)
        _ = n * (n * sigma / 2) ^ 2 := by ring
    nlinarith
  have hu_le : u ≤ n * sigma / 2 := by
    nlinarith [sq_nonneg (u - n * sigma / 2), mul_nonneg hn_pos.le hsigma]
  rw [div_le_iff₀ hn_pos]
  nlinarith

theorem content_monotone (H h p phiVal : ℝ) (hHh : H ≤ h) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    H + p * (phiVal - H) ≤ h + p * max (phiVal - h) 0 := by
  by_cases hle : h ≤ phiVal
  · rw [max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right (by linarith)]; nlinarith

/-! ### 4. Radial-site fraction bound -/

theorem radial_site_fraction_bound {α : Type*} [DecidableEq α]
    (X NR : Finset α) (p : α → ℝ) (b s U : ℝ)
    (hNRX : NR ⊆ X) (hn : 0 < X.card) (hb : 0 ≤ b) (hU : 0 < U)
    (hp_sum : ∑ x ∈ X, p x = (X.card : ℝ) * s)
    (hbound : ∑ x ∈ NR, ((b + 2) / (b + 1)) * p x ^ 2 +
        ∑ x ∈ X \ NR, p x ^ 2 ≤ (X.card : ℝ) * U) :
    (NR.card : ℝ) / (X.card : ℝ) ≤ (b + 2) * (1 - s ^ 2 / U) := by
  set Rad : Finset α := X \ NR
  set n : ℝ := (X.card : ℝ)
  set m : ℝ := (NR.card : ℝ)
  set r : ℝ := (Rad.card : ℝ)
  set A : ℝ := ∑ x ∈ NR, p x
  set B : ℝ := ∑ x ∈ Rad, p x
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hr_nn : 0 ≤ r := Nat.cast_nonneg _
  have hb1 : 0 < b + 1 := by linarith
  have hb2 : 0 < b + 2 := by linarith
  have hmr : m + r = n := by
    have : NR.card + Rad.card = X.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hNRX]
    dsimp only [m, r, n]; exact_mod_cast this
  have hAB : A + B = n * s := by
    have := sum_sdiff hNRX (f := p); linarith
  have hcs1 : A ^ 2 ≤ m * ∑ x ∈ NR, p x ^ 2 := sq_sum_le_card_mul_sum_sq' NR p
  have hcs2 : B ^ 2 ≤ r * ∑ x ∈ Rad, p x ^ 2 := sq_sum_le_card_mul_sum_sq' Rad p
  set c1 : ℝ := m * (b + 1) / (b + 2)
  set c2 : ℝ := r
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc12 : c1 + c2 = n - m / (b + 2) := by
    dsimp only [c1, c2]; field_simp [ne_of_gt hb2]; rw [← hmr]; ring
  have hc12_pos : 0 < c1 + c2 := by
    rw [hc12]
    have : m / (b + 2) ≤ m / 2 := div_le_div_of_nonneg_left hm_nn (by norm_num) (by linarith)
    nlinarith
  have hkey : (n * s) ^ 2 ≤ (c1 + c2) * (n * U) := by
    have hlow : (A + B) ^ 2 ≤ (c1 + c2) *
        (∑ x ∈ NR, ((b + 2) / (b + 1)) * p x ^ 2 + ∑ x ∈ Rad, p x ^ 2) := by
      have hscale : ∑ x ∈ NR, ((b + 2) / (b + 1)) * p x ^ 2 =
          ((b + 2) / (b + 1)) * ∑ x ∈ NR, p x ^ 2 := by rw [← mul_sum]
      rw [hscale]
      set S1 : ℝ := ∑ x ∈ NR, p x ^ 2
      set S2 : ℝ := ∑ x ∈ Rad, p x ^ 2
      have hS1_nn : 0 ≤ S1 := sum_nonneg fun _ _ => sq_nonneg _
      have hS2_nn : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
      have h1 : A ^ 2 ≤ c1 * (((b + 2) / (b + 1)) * S1) := by
        have hEq : c1 * ((b + 2) / (b + 1)) = m := by
          dsimp only [c1]; field_simp [ne_of_gt hb1, ne_of_gt hb2]
        rw [← mul_assoc, hEq]; exact hcs1
      have h2 : B ^ 2 ≤ c2 * S2 := hcs2
      set T1 : ℝ := ((b + 2) / (b + 1)) * S1
      have hT1_nn : 0 ≤ T1 := mul_nonneg (div_nonneg hb2.le hb1.le) hS1_nn
      have hcs_ab : (A + B) ^ 2 ≤ (c1 + c2) * (T1 + S2) := by
        have : (c1 + c2) * (T1 + S2) - (A + B) ^ 2 =
            (c1 * T1 - A ^ 2) + (c2 * S2 - B ^ 2) + (c2 * T1 + c1 * S2 - 2 * A * B) := by ring
        have hdet : 0 ≤ c2 * T1 + c1 * S2 - 2 * A * B := by
          by_cases hc1z : c1 = 0
          · have hAz : A = 0 := by nlinarith [sq_nonneg A]
            rw [hAz, hc1z]; nlinarith
          · by_cases hc2z : c2 = 0
            · have hBz : B = 0 := by nlinarith [sq_nonneg B]
              rw [hBz, hc2z]; nlinarith
            · have hc1p : 0 < c1 := lt_of_le_of_ne hc1_nn (Ne.symm hc1z)
              have hc2p : 0 < c2 := lt_of_le_of_ne hr_nn (Ne.symm hc2z)
              have hsq : 0 ≤ (c2 * A - c1 * B) ^ 2 := sq_nonneg _
              have hT1_ge : A ^ 2 / c1 ≤ T1 := (div_le_iff₀ hc1p).mpr (by linarith)
              have hS2_ge : B ^ 2 / c2 ≤ S2 := (div_le_iff₀ hc2p).mpr (by linarith)
              have hcomb : 2 * A * B ≤ c2 * (A ^ 2 / c1) + c1 * (B ^ 2 / c2) := by
                have := div_nonneg hsq (mul_pos hc1p hc2p).le
                field_simp [ne_of_gt hc1p, ne_of_gt hc2p] at this ⊢
                linarith
              nlinarith
        linarith
      exact hcs_ab
    rw [hAB] at hlow
    exact le_trans hlow (mul_le_mul_of_nonneg_left hbound hc12_pos.le)
  have hdiv : s ^ 2 / U ≤ 1 - m / n / (b + 2) := by
    have h1 : n * s ^ 2 ≤ (n - m / (b + 2)) * U := by
      rw [hc12] at hkey
      nlinarith
    rw [div_le_iff₀ hU]
    have h2 : n * (1 - m / n / (b + 2)) = n - m / (b + 2) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hb2]
    nlinarith
  have hfin : m / n / (b + 2) ≤ 1 - s ^ 2 / U := by linarith
  exact (div_le_iff₀ hb2).mp hfin |>.trans_eq (by ring)

/-! ### 5. Exact parameter checks for both agreement thresholds -/

theorem half_joint_occupancy_params :
    let n : ℕ := 2 ^ 30
    let s1n : ℕ := 353
    let s1d : ℕ := 500
    let L1 : ℕ := 500000
    let b01 : ℕ := 16
    let s2n : ℕ := 1411
    let s2d : ℕ := 2000
    let L2 : ℕ := 600000
    let b02 : ℕ := 18
    2 * L1 + b01 = 1000016 ∧
    n - (s1n * n + s1d - 1) / s1d = 315680096 ∧
    3 * b01 ^ 2 < L1 ∧
    b01 * (2 * 20000 * s1n / s1d) < L1 ∧
    2 * L2 + b02 = 1200018 ∧
    n - (s2n * n + s2d - 1) / s2d = 316216967 ∧
    3 * b02 ^ 2 < L2 ∧
    b02 * (2 * 20000 * s2n / s2d) < L2 ∧
    s2d < 3 * s2n := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.HalfListJointOccupancy
