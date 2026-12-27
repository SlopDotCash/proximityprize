/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# More than three affine heads on an arbitrary evaluation domain (`many-head-locator-attack.md`)

Standalone Mathlib-only formalization of the parameter validity bounds, fresh-label and
exclusion counts, slope nonvanishing identity, and all three production table rows from
`docs/research/proximity-gap/many-head-locator-attack.md`:

1. **`many_head_parameters_valid`:** for `l k n e : ℕ` with `2 ≤ l`, `2 ≤ k`, `e + 1 + k ≤ n`,
   and `(l - 1) * (n - k) + (l - 2) ≤ l * e`, putting `t = n - e` and
   `h = if l * (t - 1) ≤ n then 0 else (l * (t - 1) - n + (l - 2)) / (l - 1)`, proves:
   - `h ≤ k - 2`,
   - `h ≤ t - 1` (so private count `r = t - 1 - h ≥ 0`),
   - `h + l * (t - 1 - h) ≤ n` (so extra count `λ = n - h - l * r ≥ 0`),
   - `n - (t - 1) = e + 1` (each head gets `e + 1` fresh labels).
2. **`many_head_exclusion_counts`:** for `l n e : ℕ` with `2 ≤ l`, `3 ≤ n`, `e + 2 ≤ n`, proves:
   - `Nat.choose ((l - 1) * n) 2 < l ^ 2 * n ^ 2` (hyperplane count),
   - `l ^ 2 * (e + 1) + Nat.choose l 2 < l ^ 2 * n ^ 2` (extra-site excluded values).
3. **`slope_factorization_nonzero`:** over any field `K`, for `bi bj : K` with `bi ≠ bj` and
   `bi + bj ≠ 0`, proves `(bi ^ 2 - bj ^ 2) / (bi - bj) = bi + bj` and `bi ^ 2 - bj ^ 2 ≠ 0`.
4. **`many_head_table_rows`:** verifies all three rows at `n = 2 ^ 30` (`2 * n = 2147483648`):
   - Rate `1/2`, `l = 5`, `e = 429496731`: `l * (e + 1) = 2147483660 = 2 * n + 12`,
   - Rate `1/4`, `l = 4`, `e = 603979777`: `l * (e + 1) = 2415919112 > 2 * n`, `e < 715827882`,
   - Rate `1/8`, `l = 4`, `e = 704643073`: `l * (e + 1) = 2818572296 > 2 * n`, `e < 715827882`.

This file does NOT formalize the affine-hyperplane avoidance argument over `F^l`, the MCA-bad
witness verification, or `scripts/probes/probe_many_head_locator_attack.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ManyHeadLocatorAttack

/-! ### 1. Parameter validity for `h`, `r`, and `λ` -/

theorem many_head_parameters_valid (l k n e : ℕ)
    (hl : 2 ≤ l) (hk : 2 ≤ k) (hkn : e + 1 + k ≤ n)
    (herr : (l - 1) * (n - k) + (l - 2) ≤ l * e) :
    let t : ℕ := n - e
    let h : ℕ := if l * (t - 1) ≤ n then 0 else (l * (t - 1) - n + (l - 2)) / (l - 1)
    h ≤ k - 2 ∧ h ≤ t - 1 ∧ h + l * (t - 1 - h) ≤ n ∧ n - (t - 1) = e + 1 := by
  dsimp only
  set t : ℕ := n - e
  have ht1 : k ≤ t - 1 := by omega
  have hfresh : n - (t - 1) = e + 1 := by omega
  split_ifs with hle
  · refine ⟨by omega, by omega, by simpa only [Nat.zero_add, Nat.sub_zero] using hle, hfresh⟩
  · have hgt : n < l * (t - 1) := by omega
    set h : ℕ := (l * (t - 1) - n + (l - 2)) / (l - 1)
    have hmul_lb : l * (t - 1) - n ≤ (l - 1) * h := by
      have hdiv : (l - 1) * h + (l * (t - 1) - n + (l - 2)) % (l - 1) =
          l * (t - 1) - n + (l - 2) := Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (l * (t - 1) - n + (l - 2)) (by omega : 0 < l - 1)
      omega
    have hh_le_k2 : h ≤ k - 2 := by
      have hX_ub : l * (t - 1) - n ≤ (l - 1) * (k - 2) := by
        have heq : l * (t - 1) + l = l * (n - e) := by
          have : (t - 1) + 1 = n - e := by omega
          calc l * (t - 1) + l = l * ((t - 1) + 1) := by ring
            _ = l * (n - e) := by rw [this]
        have h1 : (l - 1) * (n - k) = (l - 1) * n - (l - 1) * k := Nat.mul_sub_left_distrib _ _ _
        have h2 : l * (n - e) = l * n - l * e := Nat.mul_sub_left_distrib _ _ _
        have h3 : (l - 1) * (k - 2) = (l - 1) * k - 2 * (l - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_comm (l - 1) 2]
        have h4 : l * n = (l - 1) * n + n := by
          have : l = (l - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        have hnk : (l - 1) * k ≤ (l - 1) * n := Nat.mul_le_mul_left _ (by omega)
        have hle_e : l * e ≤ l * n := Nat.mul_le_mul_left _ (by omega)
        have h2k : 2 * (l - 1) ≤ (l - 1) * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
        have he_le : e ≤ n := by omega
        have h1t : 1 ≤ t := by omega
        have hn_le_lt : n ≤ l * (t - 1) := hgt.le
        have hnk_le : k ≤ n := by omega
        zify [h2k, hnk, hle_e, he_le, h1t, hn_le_lt, hl, hnk_le, (show 2 ≤ k by omega),
          (show 1 ≤ l by omega)] at herr heq h1 h2 h3 h4 ⊢
        linarith
      have hlt : l * (t - 1) - n + (l - 2) < (l - 1) * (k - 2 + 1) := by
        have hadd : (l - 1) * (k - 2 + 1) = (l - 1) * (k - 2) + (l - 1) := by ring
        omega
      have hdiv_lt : h < k - 2 + 1 := Nat.div_lt_of_lt_mul hlt
      omega
    have hh_le_t1 : h ≤ t - 1 := by omega
    have hcap : h + l * (t - 1 - h) ≤ n := by
      have hdist : l * (t - 1 - h) = l * (t - 1) - l * h := Nat.mul_sub_left_distrib _ _ _
      have hlh : l * h = (l - 1) * h + h := by
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this]
        ring
      omega
    exact ⟨hh_le_k2, hh_le_t1, hcap, hfresh⟩

/-! ### 2. Field-size exclusion bounds -/

theorem many_head_exclusion_counts (l n e : ℕ) (hl : 2 ≤ l) (hn : 3 ≤ n) (he : e + 2 ≤ n) :
    Nat.choose ((l - 1) * n) 2 < l ^ 2 * n ^ 2 ∧
    l ^ 2 * (e + 1) + Nat.choose l 2 < l ^ 2 * n ^ 2 := by
  constructor
  · rw [Nat.choose_two_right]
    have h1 : (l - 1) * n < l * n := by
      have : (l - 1) < l := by omega
      exact Nat.mul_lt_mul_of_pos_right this (by omega)
    have h2 : ((l - 1) * n) * ((l - 1) * n - 1) < (l * n) * (l * n) := by
      have hsub : (l - 1) * n - 1 ≤ l * n := le_trans (Nat.sub_le _ _) h1.le
      exact Nat.mul_lt_mul_of_lt_of_le h1 hsub (by nlinarith)
    have h3 : ((l - 1) * n) * ((l - 1) * n - 1) / 2 ≤ ((l - 1) * n) * ((l - 1) * n - 1) :=
      Nat.div_le_self _ _
    have h4 : (l * n) * (l * n) = l ^ 2 * n ^ 2 := by ring
    omega
  · rw [Nat.choose_two_right]
    have h1 : l * (l - 1) / 2 < l ^ 2 := by
      have ha : l * (l - 1) < l * l := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hb : l * (l - 1) / 2 ≤ l * (l - 1) := Nat.div_le_self _ _
      have hc : l * l = l ^ 2 := by ring
      omega
    have h2 : l ^ 2 * (e + 1) + l ^ 2 ≤ l ^ 2 * n := by
      have : l ^ 2 * (e + 1) + l ^ 2 = l ^ 2 * (e + 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ he
    have h3 : l ^ 2 * n ≤ l ^ 2 * n ^ 2 :=
      Nat.mul_le_mul_left _ (by nlinarith)
    omega

/-! ### 3. Distinct-slope factorization -/

theorem slope_factorization_nonzero {K : Type*} [Field K] (bi bj : K)
    (hne : bi ≠ bj) (hsum : bi + bj ≠ 0) :
    (bi ^ 2 - bj ^ 2) / (bi - bj) = bi + bj ∧ bi ^ 2 - bj ^ 2 ≠ 0 := by
  have hsub : bi - bj ≠ 0 := sub_ne_zero.mpr hne
  have hfac : bi ^ 2 - bj ^ 2 = (bi - bj) * (bi + bj) := by ring
  refine ⟨?_, ?_⟩
  · rw [hfac, mul_div_cancel_left₀ _ hsub]
  · rw [hfac]; exact mul_ne_zero hsub hsum

/-! ### 4. Second-prime table rows at `n = 2^30` -/

theorem many_head_table_rows :
    let n : ℕ := 2 ^ 30
    (let k := n / 2; let l := 5; let e := 429496731
      (l - 1) * (n - k) + (l - 2) ≤ l * e ∧ e + 1 + k ≤ n ∧
      l * (e + 1) = 2147483660 ∧ 2147483660 = 2 * n + 12) ∧
    (let k := n / 4; let l := 4; let e := 603979777
      (l - 1) * (n - k) + (l - 2) ≤ l * e ∧ e + 1 + k ≤ n ∧
      l * (e + 1) = 2415919112 ∧ 2 * n < 2415919112 ∧ e < 715827882) ∧
    (let k := n / 8; let l := 4; let e := 704643073
      (l - 1) * (n - k) + (l - 2) ≤ l * e ∧ e + 1 + k ≤ n ∧
      l * (e + 1) = 2818572296 ∧ 2 * n < 2818572296 ∧ e < 715827882) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ManyHeadLocatorAttack
