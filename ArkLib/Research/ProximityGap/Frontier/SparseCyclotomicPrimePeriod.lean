/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A sparse prime-field period exceeding twice the binary-log scale
(`sparse-cyclotomic-prime-period.md`)

Standalone Mathlib-only formalization of the finite cyclotomic alignment bounds and quoted
certificate discriminant check from `docs/research/proximity-gap/sparse-cyclotomic-prime-period.md`:

1. **`sparse_period_block_quotient_bound`:** for `1 ≤ s`, `1 ≤ m`, `0 ≤ c`, `A : ℝ`, and any
   coefficient vector `coeff : Fin s → ℝ` with `|coeff j| ≤ A`, proves the geometric-series bound:
   `|c * ∑ j : Fin s, coeff j * (2 : ℝ) ^ (m * j.val)| / ((2 : ℝ) ^ (m * s) - 1) ≤
    c * A / ((2 : ℝ) ^ m - 1)`.
2. **`sparse_period_cos_deficit_le`:** for any `u : ℝ`, proves
   `1 - Real.cos (2 * Real.pi * u) ≤ 2 * Real.pi ^ 2 * u ^ 2`.
3. **`sparse_period_alignment_lower_bound`:** for `1 ≤ m`, `L ≤ m`, `c A : ℝ`,
   and `u : Fin s → Fin m → ℝ` with `|u a t| ≤ c * A * (2 : ℝ) ^ t.val / ((2 : ℝ) ^ m - 1)`, proves:
   `((s * m : ℕ) : ℝ) - 2 * (s : ℝ) * (L : ℝ) -
      (8 * Real.pi ^ 2 / 3) * (s : ℝ) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) ≤
    ∑ a : Fin s, ∑ t : Fin m, Real.cos (2 * Real.pi * u a t)`.
4. **`sparse_period_phi36960_checks`:** verifies the exact integer facts for `n = 36960`:
   - `36960 = 2 ^ 5 * 3 * 5 * 7 * 11`,
   - `Nat.totient 36960 = 7680` and `36960 ^ 2 < 2 ^ 7680`,
   - `2 ^ 15 < 36960 ∧ 36960 < 2 ^ 16` (so `p < 2 ^ 7681` gives `p / 36960 < 2 ^ 7666`),
   - the quoted certificate discriminant identity
     `3375063425202 ^ 2 - 4 * 36960 * 7666 * 10 ^ 16 = 57638724136256248740804` and positivity.

This file does NOT formalize the PRIMO primality certificate for `p = Φ_{36960}(2)`, the
`vcert` replay, the multiplicative order check for `2 mod p`, the Taylor cosine interval sum
yielding the quoted literal `3375063425202` (`Re η_1 ≥ 33750.63425202`), the cyclotomic identity
`Φ_{sm}(2) = Φ_s(2^m)`, or `scripts/probes/probe_sparse_cyclotomic_period.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SparseCyclotomicPrimePeriod

/-! ### 1. Block quotient bound via geometric series -/

theorem sparse_period_block_quotient_bound (s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (c A : ℝ) (hc : 0 ≤ c) (coeff : Fin s → ℝ)
    (hcoeff : ∀ j : Fin s, |coeff j| ≤ A) :
    |c * ∑ j : Fin s, coeff j * (2 : ℝ) ^ (m * j.val)| / ((2 : ℝ) ^ (m * s) - 1) ≤
      c * A / ((2 : ℝ) ^ m - 1) := by
  have h2m_gt1 : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have h2ms_gt1 : (1 : ℝ) < (2 : ℝ) ^ (m * s) :=
    one_lt_pow₀ (by norm_num) (Nat.mul_ne_zero (by omega) (by omega))
  have hden1 : 0 < (2 : ℝ) ^ m - 1 := sub_pos.mpr h2m_gt1
  have hden2 : 0 < (2 : ℝ) ^ (m * s) - 1 := sub_pos.mpr h2ms_gt1
  have hsum_abs : |∑ j : Fin s, coeff j * (2 : ℝ) ^ (m * j.val)| ≤
      A * ∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val := by
    calc |∑ j : Fin s, coeff j * (2 : ℝ) ^ (m * j.val)|
        ≤ ∑ j : Fin s, |coeff j * (2 : ℝ) ^ (m * j.val)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin s, |coeff j| * ((2 : ℝ) ^ m) ^ j.val := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, pow_mul]
            congr 1
            exact abs_of_pos (pow_pos (pow_pos (by norm_num) m) j.val)
      _ ≤ ∑ j : Fin s, A * ((2 : ℝ) ^ m) ^ j.val :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hcoeff j) (by positivity)
      _ = A * ∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val := (Finset.mul_sum _ _ _).symm
  have hgeom : (∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val) * ((2 : ℝ) ^ m - 1) =
      (2 : ℝ) ^ (m * s) - 1 := by
    have hfin : ∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val =
        ∑ k ∈ Finset.range s, ((2 : ℝ) ^ m) ^ k := Fin.sum_univ_eq_sum_range _ _
    rw [hfin, geom_sum_mul ((2 : ℝ) ^ m) s, ← pow_mul]
  have hsum_eq : ∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val =
      ((2 : ℝ) ^ (m * s) - 1) / ((2 : ℝ) ^ m - 1) :=
    (eq_div_iff hden1.ne').mpr hgeom
  rw [abs_mul, abs_of_nonneg hc, div_le_div_iff₀ hden2 hden1]
  have hbound : c * |∑ j : Fin s, coeff j * (2 : ℝ) ^ (m * j.val)| ≤
      c * (A * ∑ j : Fin s, ((2 : ℝ) ^ m) ^ j.val) :=
    mul_le_mul_of_nonneg_left hsum_abs hc
  rw [hsum_eq] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound hden1.le
  have hsimp : c * (A * (((2 : ℝ) ^ (m * s) - 1) / ((2 : ℝ) ^ m - 1))) * ((2 : ℝ) ^ m - 1) =
      c * A * ((2 : ℝ) ^ (m * s) - 1) := by field_simp [hden1.ne']
  linarith

/-! ### 2. Quadratic cosine deficit bound -/

theorem sparse_period_cos_deficit_le (u : ℝ) :
    1 - Real.cos (2 * Real.pi * u) ≤ 2 * Real.pi ^ 2 * u ^ 2 := by
  have hid : 1 - Real.cos (2 * (Real.pi * u)) = 2 * Real.sin (Real.pi * u) ^ 2 := by
    have h1 := Real.cos_two_mul (Real.pi * u)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * u)
    linarith
  have hsin : Real.sin (Real.pi * u) ^ 2 ≤ (Real.pi * u) ^ 2 := by
    have habs : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
    calc Real.sin (Real.pi * u) ^ 2
        = |Real.sin (Real.pi * u)| ^ 2 := (sq_abs _).symm
      _ ≤ |Real.pi * u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (Real.pi * u) ^ 2 := sq_abs _
  rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, hid]
  nlinarith

/-! ### 3. Block-aligned cosine sum lower bound -/

theorem sparse_period_alignment_lower_bound (s m L : ℕ) (hm : 1 ≤ m) (hL : L ≤ m)
    (c A : ℝ) (u : Fin s → Fin m → ℝ)
    (hu : ∀ a t, |u a t| ≤ c * A * (2 : ℝ) ^ t.val / ((2 : ℝ) ^ m - 1)) :
    ((s * m : ℕ) : ℝ) - 2 * (s : ℝ) * (L : ℝ) -
      (8 * Real.pi ^ 2 / 3) * (s : ℝ) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) ≤
    ∑ a : Fin s, ∑ t : Fin m, Real.cos (2 * Real.pi * u a t) := by
  have h2m_lb : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m - 1 := by
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      have hm' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm', pow_succ]
      ring
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    linarith
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hblock : ∀ a : Fin s,
      ∑ t : Fin m, (1 - Real.cos (2 * Real.pi * u a t)) ≤
        2 * (L : ℝ) + (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by
    intro a
    let low : Finset (Fin m) := Finset.univ.filter fun t => t.val < m - L
    let high : Finset (Fin m) := Finset.univ.filter fun t => ¬(t.val < m - L)
    have hsplit : ∑ t : Fin m, (1 - Real.cos (2 * Real.pi * u a t)) =
        (∑ t ∈ low, (1 - Real.cos (2 * Real.pi * u a t))) +
        (∑ t ∈ high, (1 - Real.cos (2 * Real.pi * u a t))) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => t.val < m - L) _).symm
    have hhigh_card : high.card = L := by
      have hsub : (Finset.range m).filter (fun k => ¬(k < m - L)) = Finset.Ico (m - L) m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hcard_eq : high.card = ((Finset.range m).filter (fun k => ¬(k < m - L))).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht
          simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t.isLt, ht⟩
        · intro t1 _ t2 _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hlt, hnot⟩
          exact ⟨⟨k, Finset.mem_range.mp hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
      rw [hcard_eq, hsub, Nat.card_Ico]; omega
    have hhigh : ∑ t ∈ high, (1 - Real.cos (2 * Real.pi * u a t)) ≤ 2 * (L : ℝ) := by
      calc ∑ t ∈ high, (1 - Real.cos (2 * Real.pi * u a t))
          ≤ ∑ _t ∈ high, (2 : ℝ) := Finset.sum_le_sum fun t _ => by
              linarith [Real.neg_one_le_cos (2 * Real.pi * u a t)]
        _ = (high.card : ℝ) * 2 := by simp
        _ = 2 * (L : ℝ) := by rw [hhigh_card]; ring
    have hlow_geom : ∑ t ∈ low, (4 : ℝ) ^ t.val ≤ (4 : ℝ) ^ (m - L) / 3 := by
      have hbij : ∑ t ∈ low, (4 : ℝ) ^ t.val = ∑ k ∈ Finset.range (m - L), (4 : ℝ) ^ k := by
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_range.mpr ht
        · intro t1 _ t2 _ h; exact Fin.ext h
        · intro k hk
          have hlt : k < m - L := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hg := geom_sum_mul (4 : ℝ) (m - L)
      have h3 : (4 : ℝ) - 1 = 3 := by norm_num
      rw [h3] at hg
      linarith
    have hlow : ∑ t ∈ low, (1 - Real.cos (2 * Real.pi * u a t)) ≤
        (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by
      have hterm : ∀ t ∈ low, 1 - Real.cos (2 * Real.pi * u a t) ≤
          8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val := by
        intro t _
        have hcos := sparse_period_cos_deficit_le (u a t)
        have hu_sq : u a t ^ 2 ≤ (c * A * (2 : ℝ) ^ t.val / ((2 : ℝ) ^ m - 1)) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hu a t) 2
          rwa [sq_abs] at this
        have hden_sq : ((2 : ℝ) ^ (m - 1)) ^ 2 ≤ ((2 : ℝ) ^ m - 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2m_lb 2
        have hdiv : (c * A * (2 : ℝ) ^ t.val) ^ 2 / ((2 : ℝ) ^ m - 1) ^ 2 ≤
            (c * A * (2 : ℝ) ^ t.val) ^ 2 / ((2 : ℝ) ^ (m - 1)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_sq
        have h4m : ((2 : ℝ) ^ (m - 1)) ^ 2 = (4 : ℝ) ^ m / 4 := by
          have hm' : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm', pow_succ]
          have : (4 : ℝ) ^ (m - 1) = ((2 : ℝ) ^ (m - 1)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          linarith
        have h4t : ((2 : ℝ) ^ t.val) ^ 2 = (4 : ℝ) ^ t.val := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [div_pow] at hu_sq
        have hbound : u a t ^ 2 ≤ 4 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val := by
          calc u a t ^ 2
              ≤ (c * A * (2 : ℝ) ^ t.val) ^ 2 / ((2 : ℝ) ^ (m - 1)) ^ 2 := hu_sq.trans hdiv
            _ = (c * A) ^ 2 * (4 : ℝ) ^ t.val / ((4 : ℝ) ^ m / 4) := by rw [mul_pow, h4t, h4m]
            _ = 4 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val := by ring
        have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * Real.pi ^ 2)
        have heq : 2 * Real.pi ^ 2 * (4 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val) =
            8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val := by ring
        linarith
      calc ∑ t ∈ low, (1 - Real.cos (2 * Real.pi * u a t))
          ≤ ∑ t ∈ low, 8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * (4 : ℝ) ^ t.val :=
              Finset.sum_le_sum hterm
        _ = 8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * ∑ t ∈ low, (4 : ℝ) ^ t.val :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * ((4 : ℝ) ^ (m - L) / 3) :=
              mul_le_mul_of_nonneg_left hlow_geom (by positivity)
        _ = (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by
              have h4L : (4 : ℝ) ^ (m - L) / (4 : ℝ) ^ m = (4 : ℝ) ^ (-(L : ℤ)) := by
                rw [zpow_neg, zpow_natCast]
                have hsplit_pow : (4 : ℝ) ^ m = (4 : ℝ) ^ (m - L) * (4 : ℝ) ^ L := by
                  rw [← pow_add]; congr 1; omega
                rw [hsplit_pow]
                have hne : (4 : ℝ) ^ (m - L) ≠ 0 := by positivity
                field_simp [hne]
              calc 8 * Real.pi ^ 2 * (c * A) ^ 2 / (4 : ℝ) ^ m * ((4 : ℝ) ^ (m - L) / 3)
                  = (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * ((4 : ℝ) ^ (m - L) / (4 : ℝ) ^ m) := by
                      ring
                _ = (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by rw [h4L]
    linarith
  have htot : ∑ a : Fin s, ∑ t : Fin m, (1 - Real.cos (2 * Real.pi * u a t)) ≤
      2 * (s : ℝ) * (L : ℝ) +
      (8 * Real.pi ^ 2 / 3) * (s : ℝ) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by
    calc ∑ a : Fin s, ∑ t : Fin m, (1 - Real.cos (2 * Real.pi * u a t))
        ≤ ∑ _a : Fin s,
            (2 * (L : ℝ) + (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ))) :=
            Finset.sum_le_sum fun a _ => hblock a
      _ = (s : ℝ) *
            (2 * (L : ℝ) + (8 * Real.pi ^ 2 / 3) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ))) := by
            simp [mul_add]
      _ = 2 * (s : ℝ) * (L : ℝ) +
            (8 * Real.pi ^ 2 / 3) * (s : ℝ) * (c * A) ^ 2 * (4 : ℝ) ^ (-(L : ℤ)) := by ring
  have hsum_eq : ∑ a : Fin s, ∑ t : Fin m, (1 - Real.cos (2 * Real.pi * u a t)) =
      ((s * m : ℕ) : ℝ) - ∑ a : Fin s, ∑ t : Fin m, Real.cos (2 * Real.pi * u a t) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  linarith

/-! ### 4. Quoted `n = 36960` certificate arithmetic checks -/

theorem sparse_period_phi36960_checks :
    let n : ℕ := 36960
    n = 2 ^ 5 * 3 * 5 * 7 * 11 ∧
    Nat.totient n = 7680 ∧
    n ^ 2 < 2 ^ 7680 ∧
    2 ^ 15 < n ∧ n < 2 ^ 16 ∧
    (3375063425202 : ℤ) ^ 2 - 4 * (n : ℤ) * 7666 * 10 ^ 16 = 57638724136256248740804 ∧
    0 < (57638724136256248740804 : ℤ) := by
  dsimp only
  have hphi : Nat.totient 36960 = 7680 := by
    have hfac : (36960 : ℕ) = 32 * (3 * (5 * (7 * 11))) := by norm_num
    rw [hfac,
      Nat.totient_mul (by decide : Nat.Coprime 32 (3 * (5 * (7 * 11)))),
      Nat.totient_mul (by decide : Nat.Coprime 3 (5 * (7 * 11))),
      Nat.totient_mul (by decide : Nat.Coprime 5 (7 * 11)),
      Nat.totient_mul (by decide : Nat.Coprime 7 11)]
    have h32 : Nat.totient 32 = 16 := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num,
        Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num : 0 < 5)]
      norm_num
    rw [h32,
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 11)]
  have hsq : 36960 ^ 2 < 2 ^ 7680 := by
    have h1 : 36960 ^ 2 < 2 ^ 32 := by norm_num
    have h3 : 2 ^ 32 ≤ 2 ^ 7680 :=
      Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 32 ≤ 7680)
    exact lt_of_lt_of_le h1 h3
  exact ⟨by norm_num, hphi, hsq, by norm_num, by norm_num, by norm_num, by norm_num⟩

end ArkLib.Research.ProximityGap.Frontier.SparseCyclotomicPrimePeriod
