/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.CoupledDirect

/-!
# Small-dimension `direct(i, d)` bounds for the BLS unsafe-limit table

Stacked on `CoupledDirect.lean` (PR T). Proves the `4` exact `directExactQ` upper bounds
needed (together with `CoupledDirect.direct_46_1_le_cap`) to close all `14` unsafe-limit
rows (`i = 46..50, s = 0..4`) of `docs/research/proximity-gap/coupled-half-fibres.md`:

- `ordinaryExactQ_anti_ex`: monotonicity in `extra` (`ex₁ ≤ ex₂` implies smaller bound).
- `columns_lin_lb_small`: linear column lower bound for `34 ≤ J ≤ 39`, `161 ≤ n ≤ 166`,
  `extra ≤ 1`.
- `direct_37_1_le`, `direct_37_2_le`, `direct_37_3_le`, `direct_39_1_le`: exact integer
  upper bounds covering all `32` distinct `(J, E, n, min(extra, 1))` terms.

Note: Helper module for closing the `i = 46..50, s = 0..4` unsafe-limit table. Connecting
the BLS exchange triple check (`≤ 8` / `≤ 252`), the `m = 2` exceptional line, and
`RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledDirectSmall

open Finset ProximityGap.NonfullFamily ProximityGap.CoupledExchange ProximityGap.CoupledDirect
open scoped BigOperators

section Helpers

private lemma checkRatioProdLE_sound' (a b B : ℕ) (hb : 0 < b) :
    ∀ j num den : ℕ, 0 < den → checkRatioProdLE a b B j num den →
    (num : ℚ) * (∏ k ∈ Finset.range j, (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) ≤
      (B : ℚ) * (den : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro num den _ h; simp only [checkRatioProdLE] at h
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]; exact_mod_cast h
  | succ j' ih =>
    intro num den hden h; simp only [checkRatioProdLE] at h
    have hpos : 0 < b + j' := by omega
    have hih := ih (num * (a + j')) (den * (b + j')) (Nat.mul_pos hden hpos) h
    rw [Finset.prod_range_succ]
    have hlhs : (num : ℚ) * ((∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) *
        (((a + j' : ℕ) : ℚ) / ((b + j' : ℕ) : ℚ))) =
        ((num * (a + j') : ℕ) : ℚ) *
          (∏ k ∈ Finset.range j', (((a + k : ℕ) : ℚ) / ((b + k : ℕ) : ℚ))) /
        ((b + j' : ℕ) : ℚ) := by push_cast; ring
    rw [hlhs, div_le_iff₀ (by exact_mod_cast hpos)]
    calc _ ≤ (B : ℚ) * ((den * (b + j') : ℕ) : ℚ) := hih
      _ = (B : ℚ) * (den : ℚ) * ((b + j' : ℕ) : ℚ) := by push_cast; ring

private lemma choose_add_eq_prod (m k : ℕ) :
    (Nat.choose (m + k) k : ℚ) =
      ∏ j ∈ Finset.range k, (((m + 1 + j : ℕ) : ℚ) / ((1 + j : ℕ) : ℚ)) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hn : Nat.choose (m + k' + 1) (k' + 1) * (k' + 1) =
        Nat.choose (m + k') k' * (m + k' + 1) := by
      have hpos : 0 < (k' + 1).factorial * m.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have ha := Nat.choose_mul_factorial_mul_factorial (by omega : k' + 1 ≤ m + k' + 1)
      have hb := Nat.choose_mul_factorial_mul_factorial (by omega : k' ≤ m + k')
      rw [show m + k' + 1 - (k' + 1) = m by omega] at ha
      rw [show m + k' - k' = m by omega] at hb
      calc Nat.choose (m + k' + 1) (k' + 1) * (k' + 1) * ((k' + 1).factorial * m.factorial)
          = (k' + 1) * (Nat.choose (m + k' + 1) (k' + 1) * (k' + 1).factorial * m.factorial) := by
            ring
        _ = (k' + 1) * (m + k' + 1).factorial := by rw [ha]
        _ = (k' + 1) * ((m + k' + 1) * (m + k').factorial) := by rw [Nat.factorial_succ]
        _ = (m + k' + 1) * ((k' + 1) * (Nat.choose (m + k') k' * k'.factorial * m.factorial)) := by
            rw [← hb]; ring
        _ = Nat.choose (m + k') k' * (m + k' + 1) * ((k' + 1).factorial * m.factorial) := by
            rw [Nat.factorial_succ k']; ring
    have hq : (Nat.choose (m + (k' + 1)) (k' + 1) : ℚ) * ((1 + k' : ℕ) : ℚ) =
        (Nat.choose (m + k') k' : ℚ) * ((m + 1 + k' : ℕ) : ℚ) := by
      have hc : ((Nat.choose (m + (k' + 1)) (k' + 1) * (1 + k') : ℕ) : ℚ) =
          ((Nat.choose (m + k') k' * (m + 1 + k') : ℕ) : ℚ) := by
        exact_mod_cast (by
          rw [show m + (k' + 1) = m + k' + 1 by omega, show 1 + k' = k' + 1 by omega,
            show m + 1 + k' = m + k' + 1 by omega]
          exact hn)
      simpa [Nat.cast_mul] using hc
    have hd : ((1 + k' : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd]; exact hq

private lemma columns_diag_eq (J n : ℕ) :
    columns n (J + 2) (J + 2) = (J + 2) * (J + 1) / 2 * (n - (J + 2)) + (J + 2) := by
  unfold columns
  rw [show J + 2 - 2 = J by omega, show J + 2 - 1 = J + 1 by omega,
    ← Nat.choose_symm (by omega : J ≤ J + 2), ← Nat.choose_symm (by omega : J + 1 ≤ J + 2),
    show J + 2 - J = 2 by omega, show J + 2 - (J + 1) = 1 by omega,
    Nat.choose_two_right, Nat.choose_one_right, show J + 2 - 1 = J + 1 by omega]

private lemma choose_add_symm_eq (J k : ℕ) :
    Nat.choose (J + k) J = (J + k).descFactorial k / k.factorial := by
  rw [← Nat.choose_symm (by omega : J ≤ J + k), show J + k - J = k by omega,
    Nat.choose_eq_descFactorial_div_factorial]

/-- `ordinaryExactQ J E n ex` is non-increasing in `ex` whenever `E = 0` or `J ≥ E + 3 + ex₁`
(with `10 ≤ J` when `E = 1`). -/
lemma ordinaryExactQ_anti_ex {J E n ex₁ ex₂ : ℕ}
    (hex : ex₁ ≤ ex₂)
    (hJ : E = 0 ∨ (E = 1 ∧ 10 ≤ J ∧ E + 3 + ex₁ ≤ J) ∨ (2 ≤ E ∧ E + 3 + ex₁ ≤ J)) :
    ordinaryExactQ J E n ex₂ ≤ ordinaryExactQ J E n ex₁ := by
  unfold ordinaryExactQ
  by_cases hE0 : E = 0
  · subst hE0; simp only [ite_true]
    unfold fullExactQ
    by_cases h2 : J + 2 + ex₂ ≤ n
    · have h1 : J + 2 + ex₁ ≤ n := by omega
      rw [dite_eq_left h2, dite_eq_left h1]
      have hbn : (0 : ℚ) ≤ ((Nat.choose n (J + 2 - 1) *
          (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
          ((columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2) : ℕ) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hbn
      refine Finset.sup'_le _ _ fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      have hmem : x ∈ Finset.Icc (J + 2 + ex₁) n := Finset.mem_Icc.mpr ⟨by omega, hx.2⟩
      have hle : ((columns n (J + 2) (J + 2) * (x - (J + 2) - ex₂ + 1) : ℕ) : ℚ) /
            (columns n (J + 2) x : ℚ) ≤
          ((columns n (J + 2) (J + 2) * (x - (J + 2) - ex₁ + 1) : ℕ) : ℚ) /
            (columns n (J + 2) x : ℚ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.mul_le_mul_left _ (by omega)
      exact hle.trans (Finset.le_sup'
        (f := fun y => ((columns n (J + 2) (J + 2) * (y - (J + 2) - ex₁ + 1) : ℕ) : ℚ) /
          (columns n (J + 2) y : ℚ)) hmem)
    · rw [dite_eq_right h2]
      by_cases h1 : J + 2 + ex₁ ≤ n
      · rw [dite_eq_left h1]
        have hbn : (0 : ℚ) ≤ ((Nat.choose n (J + 2 - 1) *
            (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
            ((columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2) : ℕ) : ℚ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hsp : (0 : ℚ) ≤ (Finset.Icc (J + 2 + ex₁) n).sup' (Finset.nonempty_Icc.mpr h1)
            (fun y => ((columns n (J + 2) (J + 2) * (y - (J + 2) - ex₁ + 1) : ℕ) : ℚ) /
              (columns n (J + 2) y : ℚ)) := by
          have := Finset.le_sup'
            (f := fun y => ((columns n (J + 2) (J + 2) * (y - (J + 2) - ex₁ + 1) : ℕ) : ℚ) /
              (columns n (J + 2) y : ℚ))
            (Finset.mem_Icc.mpr ⟨le_rfl, h1⟩)
          exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) this
        exact mul_nonneg hbn hsp
      · rw [dite_eq_right h1]
  · simp only [ite_eq_right hE0]
    rcases hJ with rfl | ⟨rfl, h10, hJb⟩ | ⟨hE2, hJb⟩
    · exact (hE0 rfl).elim
    · obtain ⟨hpos, hlin⟩ := bases_E1_linear_lower_bound (J := J) (extra := ex₁)
        (x := J + 1 + 2 + ex₂) h10 hJb (by omega)
      have hle : basesQ J 1 (J + 1 + 2 + ex₁) ≤ basesQ J 1 (J + 1 + 2 + ex₂) := by
        calc basesQ J 1 (J + 1 + 2 + ex₁)
            = 1 * basesQ J 1 (J + 1 + 2 + ex₁) := (one_mul _).symm
          _ ≤ ((J + 1 + 2 + ex₂ - (J + 1 + 2 + ex₁) + 1 : ℕ) : ℚ) *
                basesQ J 1 (J + 1 + 2 + ex₁) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ _)) hpos.le
          _ ≤ basesQ J 1 (J + 1 + 2 + ex₂) := hlin
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle
    · obtain ⟨hpos, hlin⟩ := bases_E_ge_two_linear_lower_bound (J := J) (E := E) (extra := ex₁)
        (x := J + E + 2 + ex₂) hE2 hJb (by omega)
      have hle : basesQ J E (J + E + 2 + ex₁) ≤ basesQ J E (J + E + 2 + ex₂) := by
        calc basesQ J E (J + E + 2 + ex₁)
            = 1 * basesQ J E (J + E + 2 + ex₁) := (one_mul _).symm
          _ ≤ ((J + E + 2 + ex₂ - (J + E + 2 + ex₁) + 1 : ℕ) : ℚ) *
                basesQ J E (J + E + 2 + ex₁) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ _)) hpos.le
          _ ≤ basesQ J E (J + E + 2 + ex₂) := hlin
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle

/-- Column linear lower bound for `34 ≤ J ≤ 39`, `161 ≤ n ≤ 166`, `extra ≤ 1`,
and `J + 2 + extra ≤ x ≤ n`. -/
lemma columns_lin_lb_small {J n extra x : ℕ}
    (hJ1 : 34 ≤ J) (hJ2 : J ≤ 39) (hn1 : 161 ≤ n) (hn2 : n ≤ 166)
    (he : extra ≤ 1) (hx1 : J + 2 + extra ≤ x) (hx2 : x ≤ n) :
    (x - (J + 2 + extra) + 1) * columns n (J + 2) (J + 2 + extra) ≤
      columns n (J + 2) x := by
  set t := J + 2
  set a := t + extra
  set wa := columns n t a
  have hwa_le : wa ≤ 1500000 := by
    change columns n t a ≤ 1500000
    unfold columns
    have h1 : Nat.choose a (t - 2) ≤ Nat.choose 42 3 := by
      have hsym : Nat.choose a (t - 2) = Nat.choose a (a - (t - 2)) :=
        (Nat.choose_symm (by omega : t - 2 ≤ a)).symm
      rw [hsym]
      have : a - (t - 2) ≤ 3 := by omega
      calc Nat.choose a (a - (t - 2)) ≤ Nat.choose 42 (a - (t - 2)) :=
            Nat.choose_le_choose _ (by omega)
        _ ≤ Nat.choose 42 3 := by
            have hle3 : ∀ k ≤ 3, Nat.choose 42 k ≤ Nat.choose 42 3 := by
              intro k hk
              interval_cases k
              · simp [Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · simp [Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · rw [Nat.choose_two_right, Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · exact le_rfl
            exact hle3 _ this
    have h2 : Nat.choose a (t - 1) ≤ Nat.choose 42 2 := by
      have hsym : Nat.choose a (t - 1) = Nat.choose a (a - (t - 1)) :=
        (Nat.choose_symm (by omega : t - 1 ≤ a)).symm
      rw [hsym]
      have : a - (t - 1) ≤ 2 := by omega
      calc Nat.choose a (a - (t - 1)) ≤ Nat.choose 42 (a - (t - 1)) :=
            Nat.choose_le_choose _ (by omega)
        _ ≤ Nat.choose 42 2 := by
            have hle2 : ∀ k ≤ 2, Nat.choose 42 k ≤ Nat.choose 42 2 := by
              intro k hk
              interval_cases k
              · simp [Nat.choose_two_right]
              · simp [Nat.choose_two_right]
              · exact le_rfl
            exact hle2 _ this
    have h42_3 : Nat.choose 42 3 = 11480 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    have h42_2 : Nat.choose 42 2 = 861 := by rw [Nat.choose_two_right]
    have : n - a ≤ 130 := by omega
    have hm : Nat.choose a (t - 2) * (n - a) ≤ 11480 * 130 := Nat.mul_le_mul (by omega) this
    omega
  have hstep_at_a : wa ≤ Nat.choose a (t - 3) * (n - a - 1) := by
    have hc1 : Nat.choose a (t - 2) * (t - 2) = Nat.choose a (t - 3) * (a - (t - 3)) := by
      simpa [show t - 3 + 1 = t - 2 by omega] using Nat.choose_succ_right_eq a (t - 3)
    have hc2 : Nat.choose a (t - 1) * (t - 1) = Nat.choose a (t - 2) * (a - (t - 2)) := by
      simpa [show t - 2 + 1 = t - 1 by omega] using Nat.choose_succ_right_eq a (t - 2)
    have h1 : 34 * Nat.choose a (t - 2) ≤ 4 * Nat.choose a (t - 3) := by
      have := Nat.mul_le_mul_right (Nat.choose a (t - 2)) (by omega : 34 ≤ t - 2)
      have := Nat.mul_le_mul_right (Nat.choose a (t - 3)) (by omega : a - (t - 3) ≤ 4)
      linarith
    have h2 : Nat.choose a (t - 1) ≤ Nat.choose a (t - 2) := by
      have := Nat.mul_le_mul_right (Nat.choose a (t - 1)) (by omega : 35 ≤ t - 1)
      have := Nat.mul_le_mul_right (Nat.choose a (t - 2)) (by omega : a - (t - 2) ≤ 3)
      linarith
    have h3 : 118 * Nat.choose a (t - 3) ≤ Nat.choose a (t - 3) * (n - a - 1) := by
      rw [mul_comm 118]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : Nat.choose a (t - 2) * (n - a) ≤ 130 * Nat.choose a (t - 2) := by
      rw [mul_comm 130]; exact Nat.mul_le_mul_left _ (by omega)
    unfold wa columns; omega
  have hgn2 : wa ≤ Nat.choose (n - 2) (t - 3) * (n - (n - 2) - 1) := by
    have h1 : Nat.choose 159 5 ≤ Nat.choose (n - 2) 5 := Nat.choose_le_choose 5 (by omega)
    have h2 : Nat.choose (n - 2) 5 ≤ Nat.choose (n - 2) (t - 3) := by
      have := choose_ge_min_of_mem_Icc (m := n - 2) (a := 5) (b := n - 2 - 5) (k := t - 3)
        rfl (by omega) (by omega) (by omega)
      rwa [Nat.choose_symm (by omega : 5 ≤ n - 2), min_self] at this
    have h159 : Nat.choose 159 5 = 794747031 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [show n - (n - 2) - 1 = 1 by omega, mul_one]; omega
  by_cases hxn : x = n
  · rw [hxn]
    have hcn_eq : columns n t n = Nat.choose n (t - 1) := by unfold columns; simp
    have h1 : Nat.choose 161 6 ≤ Nat.choose n 6 := Nat.choose_le_choose 6 (by omega)
    have h2 : Nat.choose n 6 ≤ Nat.choose n (t - 1) := by
      have := choose_ge_min_of_mem_Icc (m := n) (a := 6) (b := n - 6) (k := t - 1)
        rfl (by omega) (by omega) (by omega)
      rwa [Nat.choose_symm (by omega : 6 ≤ n), min_self] at this
    have h161 : Nat.choose 161 6 = 22013638192 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [hcn_eq]
    have hmul : (n - a + 1) * wa ≤ 131 * 1500000 := Nat.mul_le_mul (by omega) hwa_le
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx1
    have hxm : a + m ≤ n - 1 := by omega
    clear hx1 hx2 hxn
    induction m with
    | zero => simp [wa, a]
    | succ m' ih =>
      have hsucc := columns_succ (n := n) (t := t) (x := a + m') (by omega) (by omega)
      have hmin := choose_mul_rem_ge_min (n := n) (k := t - 3)
        (a := a) (b := n - 2) (x := a + m') rfl (by omega) (by omega) (by omega) (by omega)
      have hstep : wa ≤ Nat.choose (a + m') (t - 3) * (n - (a + m') - 1) :=
        (le_min hstep_at_a hgn2).trans hmin
      have hih := ih (by omega)
      rw [show a + (m' + 1) - a + 1 = (a + m' - a + 1) + 1 by omega, Nat.add_mul, one_mul,
        show a + (m' + 1) = (a + m') + 1 by omega, hsucc]
      exact Nat.add_le_add hih hstep

private lemma fullExactQ_le_of_check_small {J n extra B : ℕ}
    (hJ1 : 34 ≤ J) (hJ2 : J ≤ 39) (hn1 : 161 ≤ n) (hn2 : n ≤ 166) (he : extra ≤ 1)
    (hchk : checkRatioProdLE (n - (J + 1) + 1) 1 B (J + 1)
      (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2)
      (columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2 + extra))) :
    fullExactQ J n extra ≤ (B : ℚ) := by
  unfold fullExactQ
  have hle : J + 2 + extra ≤ n := by omega
  rw [dite_eq_left hle]
  set w := columns n (J + 2) (J + 2)
  set wa := columns n (J + 2) (J + 2 + extra)
  have hw_pos : 0 < w := by
    unfold w columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2); omega
  have hwa_pos : 0 < wa := by
    unfold wa columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2 + extra); omega
  have hsup : (Finset.Icc (J + 2 + extra) n).sup' (Finset.nonempty_Icc.mpr hle)
      (fun x => ((w * (x - (J + 2) - extra + 1) : ℕ) : ℚ) / (columns n (J + 2) x : ℚ)) ≤
      (w : ℚ) / (wa : ℚ) := by
    refine Finset.sup'_le _ _ fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    have hlin := columns_lin_lb_small hJ1 hJ2 hn1 hn2 he hx.1 hx.2
    have hx_pos : 0 < columns n (J + 2) x :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hwa_pos) hlin
    rw [div_le_div_iff₀ (by exact_mod_cast hx_pos) (by exact_mod_cast hwa_pos)]
    have hnat : w * (x - (J + 2) - extra + 1) * wa ≤ w * columns n (J + 2) x := by
      have hlin' : (x - (J + 2) - extra + 1) * wa ≤ columns n (J + 2) x := by
        simpa [Nat.sub_sub] using hlin
      calc _ = w * ((x - (J + 2) - extra + 1) * wa) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hlin'
    exact_mod_cast hnat
  have hbn : (0 : ℚ) ≤
      ((Nat.choose n (J + 2 - 1) * (w + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
      ((w * w : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hsup hbn).trans ?_
  have hwwa_pos : (0 : ℚ) < ((w * wa : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hw_pos hwa_pos
  have hsimp : ((Nat.choose n (J + 2 - 1) * (w + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
        ((w * w : ℕ) : ℚ) * ((w : ℚ) / (wa : ℚ)) =
      (Nat.choose n (J + 1) : ℚ) * ((w + 36 * Nat.choose (n - (J + 2)) 2 : ℕ) : ℚ) /
        ((w * wa : ℕ) : ℚ) := by
    rw [show J + 2 - 1 = J + 1 by omega]; push_cast
    have hw0 : (w : ℚ) ≠ 0 := by positivity
    have hwa0 : (wa : ℚ) ≠ 0 := by positivity
    field_simp [hw0, hwa0]
  rw [hsimp, div_le_iff₀ hwwa_pos]
  have hch : (Nat.choose n (J + 1) : ℚ) =
      ∏ k ∈ Finset.range (J + 1), (((n - (J + 1) + 1 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
    have := choose_add_eq_prod (n - (J + 1)) (J + 1)
    rwa [show n - (J + 1) + (J + 1) = n by omega] at this
  rw [hch, mul_comm]
  exact checkRatioProdLE_sound' (n - (J + 1) + 1) 1 B (by omega) (J + 1)
    (w + 36 * Nat.choose (n - (J + 2)) 2) (w * wa) (Nat.mul_pos hw_pos hwa_pos) hchk

private lemma ord1_le_of_check {J n ex B : ℕ} (hJ10 : 10 ≤ J) (hJn : J ≤ n)
    (hchk : checkRatioProdLE (n - J + 1) 1
      (B * Nat.choose (J + 3 + ex) J * (Nat.choose (J + 3) 3 - 252)) J
      (Nat.choose (J + 3) 3) 1) :
    ordinaryExactQ J 1 n ex ≤ (B : ℚ) := by
  unfold ordinaryExactQ basesQ
  rw [ite_eq_right (by omega : ¬(1 : ℕ) = 0), ite_eq_left rfl]
  have hsym : Nat.choose (J + 3) J = Nat.choose (J + 3) 3 := by
    rw [← Nat.choose_symm (by omega : J ≤ J + 3)]; congr 1; omega
  rw [hsym]
  have hc3 : 252 < Nat.choose (J + 3) 3 := by
    have hge : Nat.choose 13 3 ≤ Nat.choose (J + 3) 3 := Nat.choose_le_choose 3 (by omega)
    have h13 : Nat.choose 13 3 = 286 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    omega
  have hc3_pos : (0 : ℚ) < (Nat.choose (J + 3) 3 : ℚ) := by exact_mod_cast (by omega : 0 < _)
  have ha_pos : (0 : ℚ) < (Nat.choose (J + 3 + ex) J : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ J + 3 + ex)
  have hsub_pos : (0 : ℚ) < ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hc3
  have hsub_eq : (Nat.choose (J + 3) 3 : ℚ) - 252 = ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hc3.le]; simp
  rw [show J + 1 + 2 + ex = J + 3 + ex by omega, hsub_eq]
  have hden_pos : (0 : ℚ) < (Nat.choose (J + 3 + ex) J : ℚ) *
      ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) / (Nat.choose (J + 3) 3 : ℚ) :=
    div_pos (mul_pos ha_pos hsub_pos) hc3_pos
  rw [div_le_iff₀ hden_pos]
  have hmul : (Nat.choose n J : ℚ) * (Nat.choose (J + 3) 3 : ℚ) ≤
      (B : ℚ) * (Nat.choose (J + 3 + ex) J : ℚ) *
        ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) := by
    have hch : (Nat.choose n J : ℚ) =
        ∏ k ∈ Finset.range J, (((n - J + 1 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
      have := choose_add_eq_prod (n - J) J
      rwa [show n - J + J = n by omega] at this
    rw [hch, mul_comm]
    have hsnd := checkRatioProdLE_sound' (n - J + 1) 1
      (B * Nat.choose (J + 3 + ex) J * (Nat.choose (J + 3) 3 - 252)) (by omega) J
      (Nat.choose (J + 3) 3) 1 Nat.one_pos hchk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one] at hsnd
    exact hsnd
  have hrew : (B : ℚ) * ((Nat.choose (J + 3 + ex) J : ℚ) *
      ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) / (Nat.choose (J + 3) 3 : ℚ)) =
      (B : ℚ) * (Nat.choose (J + 3 + ex) J : ℚ) *
        ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) / (Nat.choose (J + 3) 3 : ℚ) := by ring
  rw [hrew, le_div_iff₀ hc3_pos]; exact hmul

private lemma ord_ge2_le_of_check {J E n ex B : ℕ} (hE2 : 2 ≤ E) (hJn : J ≤ n)
    (hchk : checkRatioProdLE (n - J + 1) 1
      (B * Nat.choose (J + E + 2 + ex) J * Nat.choose (E + 2 + ex) E) J
      (Nat.choose (2 * E + 2 + ex) E) 1) :
    ordinaryExactQ J E n ex ≤ (B : ℚ) := by
  unfold ordinaryExactQ basesQ
  rw [ite_eq_right (by omega : ¬E = 0), ite_eq_right (by omega : ¬E = 1)]
  rw [show J + E + 2 + ex - J = E + 2 + ex by omega,
    show E + 2 + ex + E = 2 * E + 2 + ex by omega]
  have ha_pos : (0 : ℚ) < (Nat.choose (J + E + 2 + ex) J : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ J + E + 2 + ex)
  have h1_pos : (0 : ℚ) < (Nat.choose (E + 2 + ex) E : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : E ≤ E + 2 + ex)
  have h2_pos : (0 : ℚ) < (Nat.choose (2 * E + 2 + ex) E : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : E ≤ 2 * E + 2 + ex)
  have hden_pos : (0 : ℚ) < (Nat.choose (J + E + 2 + ex) J : ℚ) *
      (Nat.choose (E + 2 + ex) E : ℚ) / (Nat.choose (2 * E + 2 + ex) E : ℚ) :=
    div_pos (mul_pos ha_pos h1_pos) h2_pos
  rw [div_le_iff₀ hden_pos]
  have hmul : (Nat.choose n J : ℚ) * (Nat.choose (2 * E + 2 + ex) E : ℚ) ≤
      (B : ℚ) * (Nat.choose (J + E + 2 + ex) J : ℚ) * (Nat.choose (E + 2 + ex) E : ℚ) := by
    have hch : (Nat.choose n J : ℚ) =
        ∏ k ∈ Finset.range J, (((n - J + 1 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
      have := choose_add_eq_prod (n - J) J
      rwa [show n - J + J = n by omega] at this
    rw [hch, mul_comm]
    have hsnd := checkRatioProdLE_sound' (n - J + 1) 1
      (B * Nat.choose (J + E + 2 + ex) J * Nat.choose (E + 2 + ex) E) (by omega) J
      (Nat.choose (2 * E + 2 + ex) E) 1 Nat.one_pos hchk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one] at hsnd
    exact hsnd
  have hrew : (B : ℚ) * ((Nat.choose (J + E + 2 + ex) J : ℚ) *
      (Nat.choose (E + 2 + ex) E : ℚ) / (Nat.choose (2 * E + 2 + ex) E : ℚ)) =
      (B : ℚ) * (Nat.choose (J + E + 2 + ex) J : ℚ) *
        (Nat.choose (E + 2 + ex) E : ℚ) / (Nat.choose (2 * E + 2 + ex) E : ℚ) := by ring
  rw [hrew, le_div_iff₀ h2_pos]; exact hmul

end Helpers

section Terms

private lemma ord_34_0_161_0 :
    ordinaryExactQ 34 0 161 0 ≤ (17849592460818194937513589705986 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [show 161 - (34 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_34_0_161_1 :
    ordinaryExactQ 34 0 161 1 ≤ (1458594436545940455436153527138 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 161 (34 + 2) (34 + 2 + 1) = 964146 := by
    unfold columns
    rw [show 34 + 2 - 2 = 34 by omega, show 34 + 2 - 1 = 35 by omega,
      show 34 + 2 + 1 = 37 by omega, choose_add_symm_eq 34 3,
      show 37 = 35 + 2 by omega, choose_add_symm_eq 35 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 161 - (34 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_34_0_162_1 :
    ordinaryExactQ 34 0 162 1 ≤ (1857307164313979038026894898082 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 162 (34 + 2) (34 + 2 + 1) = 971916 := by
    unfold columns
    rw [show 34 + 2 - 2 = 34 by omega, show 34 + 2 - 1 = 35 by omega,
      show 34 + 2 + 1 = 37 by omega, choose_add_symm_eq 34 3,
      show 37 = 35 + 2 by omega, choose_add_symm_eq 35 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 162 - (34 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_35_0_162_0 :
    ordinaryExactQ 35 0 162 0 ≤ (72780308397864332842229277443880 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [show 162 - (35 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_35_0_162_1 :
    ordinaryExactQ 35 0 162 1 ≤ (5790833629196303178673716147403 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 162 (35 + 2) (35 + 2 + 1) = 1046767 := by
    unfold columns
    rw [show 35 + 2 - 2 = 35 by omega, show 35 + 2 - 1 = 36 by omega,
      show 35 + 2 + 1 = 38 by omega, choose_add_symm_eq 35 3,
      show 38 = 36 + 2 by omega, choose_add_symm_eq 36 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 162 - (35 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_35_0_163_1 :
    ordinaryExactQ 35 0 163 1 ≤ (7418720730906832600302727424459 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 163 (35 + 2) (35 + 2 + 1) = 1055203 := by
    unfold columns
    rw [show 35 + 2 - 2 = 35 by omega, show 35 + 2 - 1 = 36 by omega,
      show 35 + 2 + 1 = 38 by omega, choose_add_symm_eq 35 3,
      show 38 = 36 + 2 by omega, choose_add_symm_eq 36 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 163 - (35 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_35_1_161_0 :
    ordinaryExactQ 35 1 161 0 ≤ (37838807820786520107462096900373 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 35 + 3 + 0 = 35 + 3 by omega, choose_add_symm_eq 35 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_35_1_161_1 :
    ordinaryExactQ 35 1 161 1 ≤ (3880903366234514882816625323116 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 35 + 3 + 1 = 35 + 4 by omega, choose_add_symm_eq 35 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_35_1_162_0 :
    ordinaryExactQ 35 1 162 0 ≤ (48266825724152883916605194471342 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 35 + 3 + 0 = 35 + 3 by omega, choose_add_symm_eq 35 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_35_1_162_1 :
    ordinaryExactQ 35 1 162 1 ≤ (4950443664015680401703096868856 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 35 + 3 + 1 = 35 + 4 by omega, choose_add_symm_eq 35 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_0_163_0 :
    ordinaryExactQ 36 0 163 0 ≤ (291446173735310104921590962462271 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [show 163 - (36 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_36_0_163_1 :
    ordinaryExactQ 36 0 163 1 ≤ (22594732936904643792574123005093 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 163 (36 + 2) (36 + 2 + 1) = 1133977 := by
    unfold columns
    rw [show 36 + 2 - 2 = 36 by omega, show 36 + 2 - 1 = 37 by omega,
      show 36 + 2 + 1 = 39 by omega, choose_add_symm_eq 36 3,
      show 39 = 37 + 2 by omega, choose_add_symm_eq 37 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 163 - (36 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_36_0_164_1 :
    ordinaryExactQ 36 0 164 1 ≤ (29121751008170836674341486030193 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 164 (36 + 2) (36 + 2 + 1) = 1143116 := by
    unfold columns
    rw [show 36 + 2 - 2 = 36 by omega, show 36 + 2 - 1 = 37 by omega,
      show 36 + 2 + 1 = 39 by omega, choose_add_symm_eq 36 3,
      show 39 = 37 + 2 by omega, choose_add_symm_eq 37 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 164 - (36 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_36_1_162_0 :
    ordinaryExactQ 36 1 162 0 ≤ (156805177722957799315586148829406 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 3 + 0 = 36 + 3 by omega, choose_add_symm_eq 36 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_1_162_1 :
    ordinaryExactQ 36 1 162 1 ≤ (15680517772295779931558614882941 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 3 + 1 = 36 + 4 by omega, choose_add_symm_eq 36 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_1_163_0 :
    ordinaryExactQ 36 1 163 0 ≤ (201253889518441899908980647710183 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 3 + 0 = 36 + 3 by omega, choose_add_symm_eq 36 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_1_163_1 :
    ordinaryExactQ 36 1 163 1 ≤ (20125388951844189990898064771019 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 3 + 1 = 36 + 4 by omega, choose_add_symm_eq 36 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_2_161_0 :
    ordinaryExactQ 36 2 161 0 ≤ (29649163234998607122172674899177 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 2 + 2 + 0 = 36 + 4 by omega,
    choose_add_symm_eq 36 4,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_2_161_1 :
    ordinaryExactQ 36 2 161 1 ≤ (3037231355780345119832322794550 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 2 + 2 + 1 = 36 + 5 by omega,
    choose_add_symm_eq 36 5,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_2_162_0 :
    ordinaryExactQ 36 2 162 0 ≤ (38120352730712494871364867727513 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 2 + 2 + 0 = 36 + 4 by omega,
    choose_add_symm_eq 36 4,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_36_2_162_1 :
    ordinaryExactQ 36 2 162 1 ≤ (3905011743146158011212986450136 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 36 + 2 + 2 + 1 = 36 + 5 by omega,
    choose_add_symm_eq 36 5,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_1_163_0 :
    ordinaryExactQ 37 1 163 0 ≤ (637625060777405798095563331772896 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 3 + 0 = 37 + 3 by omega, choose_add_symm_eq 37 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_1_164_0 :
    ordinaryExactQ 37 1 164 0 ≤ (823389842263736621162774696147677 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 3 + 0 = 37 + 3 by omega, choose_add_symm_eq 37 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_2_162_0 :
    ordinaryExactQ 37 2 162 0 ≤ (117150352294384740336389593504062 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 2 + 2 + 0 = 37 + 4 by omega,
    choose_add_symm_eq 37 4,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_2_163_0 :
    ordinaryExactQ 37 2 163 0 ≤ (151551646222100894244694474136207 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 2 + 2 + 0 = 37 + 4 by omega,
    choose_add_symm_eq 37 4,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_3_161_0 :
    ordinaryExactQ 37 3 161 0 ≤ (24105010760161469205018434877379 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 3 + 2 + 0 = 37 + 5 by omega,
    choose_add_symm_eq 37 5,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_37_3_162_0 :
    ordinaryExactQ 37 3 162 0 ≤ (31240093945169264089703891601084 : ℚ) := by
  refine ord_ge2_le_of_check (by omega) (by omega) ?_
  rw [show 37 + 3 + 2 + 0 = 37 + 5 by omega,
    choose_add_symm_eq 37 5,
    Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_38_0_165_0 :
    ordinaryExactQ 38 0 165 0 ≤ (4436358805347981839674399851152585 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  rw [show 165 - (38 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_38_0_165_1 :
    ordinaryExactQ 38 0 165 1 ≤ (327160750210668008892565709616548 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 165 (38 + 2) (38 + 2 + 1) = 1322660 := by
    unfold columns
    rw [show 38 + 2 - 2 = 38 by omega, show 38 + 2 - 1 = 39 by omega,
      show 38 + 2 + 1 = 41 by omega, choose_add_symm_eq 38 3,
      show 41 = 39 + 2 by omega, choose_add_symm_eq 39 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 165 - (38 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_38_0_166_1 :
    ordinaryExactQ 38 0 166 1 ≤ (426744394376540616799394116898572 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check_small (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 166 (38 + 2) (38 + 2 + 1) = 1333320 := by
    unfold columns
    rw [show 38 + 2 - 2 = 38 by omega, show 38 + 2 - 1 = 39 by omega,
      show 38 + 2 + 1 = 41 by omega, choose_add_symm_eq 38 3,
      show 41 = 39 + 2 by omega, choose_add_symm_eq 39 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 166 - (38 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma ord_39_1_165_0 :
    ordinaryExactQ 39 1 165 0 ≤ (9983403955443062470533115501434235 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 39 + 3 + 0 = 39 + 3 by omega, choose_add_symm_eq 39 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma ord_39_1_166_0 :
    ordinaryExactQ 39 1 166 0 ≤ (13049173674043687953610213962504591 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 39 + 3 + 0 = 39 + 3 by omega, choose_add_symm_eq 39 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

end Terms

section DirectBounds

/-- Exact upper bound for `directExactQ 37 1` (clamping `extra` to `≤ 1`). -/
theorem direct_37_1_le :
    directExactQ 37 1 ≤ (929071234512715903017154294235167 : ℚ) := by
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]; linarith [ord_36_0_163_0, ord_37_1_163_0]
  · simp [Finset.sum_range_succ]; linarith [ord_36_0_163_1, ord_37_1_163_0]
  · simp [Finset.sum_range_succ]; linarith [ord_36_0_164_1, ord_37_1_164_0]

/-- Exact upper bound for `directExactQ 37 2` (clamping `extra` to `≤ 1`). -/
theorem direct_37_2_le :
    directExactQ 37 2 ≤ (503541016138164671809791168606754 : ℚ) := by
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]; linarith [ord_35_0_162_0, ord_36_1_162_0, ord_37_2_162_0]
  · simp [Finset.sum_range_succ]
    linarith [ord_35_0_162_1, ord_36_1_162_0, ord_36_1_162_1, ord_37_2_162_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 35 0 162 2 ≤
        (5790833629196303178673716147403 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 0) (n := 162)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inl rfl)).trans ord_35_0_162_1
    linarith [ha0, ord_35_0_162_1, ord_36_1_162_1, ord_37_2_162_0]
  · simp [Finset.sum_range_succ]
    linarith [ord_35_0_163_1, ord_36_1_163_0, ord_36_1_163_1, ord_37_2_163_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 35 0 163 2 ≤
        (7418720730906832600302727424459 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 0) (n := 163)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inl rfl)).trans ord_35_0_163_1
    linarith [ha0, ord_35_0_163_1, ord_36_1_163_1, ord_37_2_163_0]

/-- Exact upper bound for `directExactQ 37 3` (clamping `extra` to `≤ 1`). -/
theorem direct_37_3_le :
    directExactQ 37 3 ≤ (244418516388335045831436339982015 : ℚ) := by
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]
    linarith [ord_34_0_161_0, ord_35_1_161_0, ord_36_2_161_0, ord_37_3_161_0]
  · simp [Finset.sum_range_succ]
    linarith [
      ord_34_0_161_1,
      ord_35_1_161_0,
      ord_35_1_161_1,
      ord_36_2_161_0,
      ord_36_2_161_1,
      ord_37_3_161_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 34 0 161 2 ≤
        (1458594436545940455436153527138 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 34) (E := 0) (n := 161)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inl rfl)).trans ord_34_0_161_1
    have ha1 : ordinaryExactQ 35 1 161 2 ≤
        (3880903366234514882816625323116 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 1) (n := 161)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))).trans ord_35_1_161_1
    linarith [
      ha0,
      ha1,
      ord_34_0_161_1,
      ord_35_1_161_1,
      ord_36_2_161_0,
      ord_36_2_161_1,
      ord_37_3_161_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 34 0 161 3 ≤
        (1458594436545940455436153527138 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 34) (E := 0) (n := 161)
        (ex₁ := 1) (ex₂ := 3) (by omega)
        (Or.inl rfl)).trans ord_34_0_161_1
    have ha1 : ordinaryExactQ 35 1 161 2 ≤
        (3880903366234514882816625323116 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 1) (n := 161)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))).trans ord_35_1_161_1
    linarith [ha0, ha1, ord_34_0_161_1, ord_35_1_161_1, ord_36_2_161_1, ord_37_3_161_0]
  · simp [Finset.sum_range_succ]
    linarith [
      ord_34_0_162_1,
      ord_35_1_162_0,
      ord_35_1_162_1,
      ord_36_2_162_0,
      ord_36_2_162_1,
      ord_37_3_162_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 34 0 162 2 ≤
        (1857307164313979038026894898082 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 34) (E := 0) (n := 162)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inl rfl)).trans ord_34_0_162_1
    have ha1 : ordinaryExactQ 35 1 162 2 ≤
        (4950443664015680401703096868856 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 1) (n := 162)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))).trans ord_35_1_162_1
    linarith [
      ha0,
      ha1,
      ord_34_0_162_1,
      ord_35_1_162_1,
      ord_36_2_162_0,
      ord_36_2_162_1,
      ord_37_3_162_0]
  · simp [Finset.sum_range_succ]
    have ha0 : ordinaryExactQ 34 0 162 3 ≤
        (1857307164313979038026894898082 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 34) (E := 0) (n := 162)
        (ex₁ := 1) (ex₂ := 3) (by omega)
        (Or.inl rfl)).trans ord_34_0_162_1
    have ha1 : ordinaryExactQ 35 1 162 2 ≤
        (4950443664015680401703096868856 : ℚ) :=
      (ordinaryExactQ_anti_ex (J := 35) (E := 1) (n := 162)
        (ex₁ := 1) (ex₂ := 2) (by omega)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))).trans ord_35_1_162_1
    linarith [ha0, ha1, ord_34_0_162_1, ord_35_1_162_1, ord_36_2_162_1, ord_37_3_162_0]

/-- Exact upper bound for `directExactQ 39 1` (clamping `extra` to `≤ 1`). -/
theorem direct_39_1_le :
    directExactQ 39 1 ≤ (14419762760791044310207515352586820 : ℚ) := by
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]; linarith [ord_38_0_165_0, ord_39_1_165_0]
  · simp [Finset.sum_range_succ]; linarith [ord_38_0_165_1, ord_39_1_165_0]
  · simp [Finset.sum_range_succ]; linarith [ord_38_0_166_1, ord_39_1_166_0]

end DirectBounds

end ProximityGap.CoupledDirectSmall
