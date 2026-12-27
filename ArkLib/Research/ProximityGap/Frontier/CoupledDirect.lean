/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.CoupledExchange

/-!
# BLS `s = 0` coupled-pair population cap (`coupled-half-fibres.md`)

Formalizes the complete `s = 0` recurrence bound
`coupled0 46 d ≤ BLS_COUPLED_CAP + 1 < B_BLS` for ALL `d : ℕ` (in particular all
`0 ≤ d ≤ 82`), stacked on `CoupledExchange.lean` (PR S):

1. **`direct_46_1_le_cap`:** bounds all `3` `(b, v)` cases of `directExactQ 46 1`
   (using the sharp `x = t + 1` column lower bound `columns_linear_lower_bound_ex1`
   for `J = 45, n ∈ {172, 173}, extra = 1`) by `BLS_COUPLED_CAP + 1`.
2. **`direct_46_2_le_cap`:** bounds all `5` `(b, v)` cases of `directExactQ 46 2`
   (using `fullExactQ_extra_le_fullSimpleQ` for `J ∈ {44, 45}, n ∈ {171, 172}`) by
   `BLS_COUPLED_CAP + 1`.
3. **`env0_46_ge_3_le_cap`:** self-contained `let`-free kernel verification of the
   `47 × 22` ceiling table `envTable` (`0 ≤ i ≤ 46, 0 ≤ d ≤ 21`) with the `d = 21`
   tail-dominator check `2 * (i + 2) * max(E_{i-1,21}, E_{i-1,20}) ≤ (125+2*(i+2))*E_{i-1,21}`,
   proving `env0 46 d ≤ BLS_COUPLED_CAP + 1` for ALL `d ≥ 3` (no upper limit on `d`).
4. **`coupled_46_0_le_cap` & `bls_q78_qz82_summary`:** combines `full_46_173_le_cap`
   (`d = 0`), `direct_46_1_le_cap` (`d = 1`), `direct_46_2_le_cap` (`d = 2`), and
   `env0_46_ge_3_le_cap` (`d ≥ 3`) with `NonfullFamily.famPair_45_le` to prove
   `max (famPair 45).2 (coupled0 46 d) ≤ BLS_COUPLED_CAP + 1 < B_BLS` for ALL `d : ℕ`,
   with `1000 * (BLS_COUPLED_CAP + 1) < (1000 - 2 * 82) * B_BLS`.

Note: Closes the `s = 0, i = 46, d ≥ 0` and `families(45)` arithmetic caps of
`coupled-half-fibres.md`. Connecting the BLS exchange triple check (`≤ 8` / `≤ 252`),
the `i = 46..50, s ≥ 1` unsafe-limit table, the `m = 2` exceptional line, and
`RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledDirect

open Finset ProximityGap.NonfullFamily ProximityGap.CoupledExchange
open scoped BigOperators

section Definitions

/-- Simplified `full(J, n)` upper bound `C(n, J + 1) * (w + 36 * C(n - J - 2, 2)) / w^2`. -/
def fullSimpleQ (J n : ℕ) : ℚ :=
  let t := J + 2
  let w := columns n t t
  ((Nat.choose n (t - 1) * (w + 36 * Nat.choose (n - t) 2) : ℕ) : ℚ) /
    ((w * w : ℕ) : ℚ)

/-- Exact `ordinary(J, E, n, extra)` matching `coupled_half_fibres.py`. -/
noncomputable def ordinaryExactQ (J E n extra : ℕ) : ℚ :=
  if E = 0 then fullExactQ J n extra
  else (Nat.choose n J : ℚ) / basesQ J E (J + E + 2 + extra)

/-- Exact `direct(i, d)` matching `coupled_half_fibres.py`. -/
noncomputable def directExactQ (i d : ℕ) : ℚ :=
  (Finset.range 2).sup' (by simp) fun b =>
    (Finset.range (d - b + 1)).sup' (by simp) fun v =>
      let n := i + 127 - d + b
      ∑ ell ∈ Finset.range (d - b - v + 1),
        ∑ m ∈ Finset.range (v + 1),
          ∑ k ∈ Finset.range (b + 1),
            ((Nat.choose (d - b - v) ell * Nat.choose v m * 2 ^ m : ℕ) : ℚ) *
              ordinaryExactQ (i - (ell + m + k)) (d - (ell + m + k)) n (m + k)

/-- `s = 0` envelope recurrence without `direct`, used for `d ≥ 3`. -/
noncomputable def env0 : ℕ → ℕ → ℚ
  | 0, _ => 1
  | i + 1, 0 => if i + 1 < 20 then basicQ (i + 1) else fullQ (i + 1)
  | i + 1, d + 1 =>
    let oc := env0 i (d + 1)
    let pc := max oc (env0 i d)
    (((i + 1 + 127 - (d + 1) : ℕ) : ℚ) * oc + ((2 * (d + 1) : ℕ) : ℚ) * pc) /
      ((i + 1 + 2 + (d + 1) : ℕ) : ℚ)

/-- Exact `s = 0` coupled recurrence matching `coupled(i, 0, d)` in `coupled_half_fibres.py`. -/
noncomputable def coupled0 : ℕ → ℕ → ℚ
  | 0, _ => 1
  | i + 1, 0 => polyQ (i + 1)
  | i + 1, d + 1 =>
    let oc := coupled0 i (d + 1)
    let pc := max oc (coupled0 i d)
    let r := (((i + 1 + 127 - (d + 1) : ℕ) : ℚ) * oc + ((2 * (d + 1) : ℕ) : ℚ) * pc) /
      ((i + 1 + 2 + (d + 1) : ℕ) : ℚ)
    if d + 1 ≤ 9 ∧ 36 ≤ i + 1 then min r (directExactQ (i + 1) (d + 1)) else r

end Definitions

section Helpers

private lemma checkRatioProdLE_sound'' (a b B : ℕ) (hb : 0 < b) :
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

/-- Simpler ascending product identity for `C(m + k, k) = ∏_{j < k} (m + 1 + j) / (1 + j)`. -/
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

/-- Column linear lower bound for `full(J, n, extra)` with `44 ≤ J ≤ 45`,
`171 ≤ n ≤ 173`, `extra ≤ 2`, and `J + 2 + extra ≤ x ≤ n`. -/
lemma columns_lin_lb_direct {J n extra x : ℕ}
    (hJ1 : 44 ≤ J) (hJ2 : J ≤ 45) (hn1 : 171 ≤ n) (hn2 : n ≤ 173)
    (he : extra ≤ 2) (hx1 : J + 2 + extra ≤ x) (hx2 : x ≤ n) :
    (x - (J + 2 + extra) + 1) * columns n (J + 2) (J + 2 + extra) ≤
      columns n (J + 2) x := by
  set t := J + 2
  set a := t + extra
  set wa := columns n t a
  have hw_le_max : columns n t t ≤ 137334 := by
    unfold columns
    have hsym : Nat.choose t (t - 2) = Nat.choose t 2 := by
      rw [← Nat.choose_symm (by omega : t - 2 ≤ t)]; congr 1; omega
    have hc1 : Nat.choose t (t - 1) = t := by
      rw [← Nat.choose_symm (by omega : t - 1 ≤ t)]
      rw [show t - (t - 1) = 1 by omega, Nat.choose_one_right]
    rw [hsym, hc1, Nat.choose_two_right]
    have h47 : t * (t - 1) / 2 ≤ 1081 := by
      have : t * (t - 1) ≤ 47 * 46 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have : n - t ≤ 127 := by omega
    have hm : t * (t - 1) / 2 * (n - t) ≤ 1081 * 127 := Nat.mul_le_mul h47 this
    omega
  have hwa_mono : columns n t t ≤ wa := by
    clear hx1 hx2
    induction extra with
    | zero => simp [wa, a]
    | succ e' ih =>
      have hs := columns_succ (n := n) (t := t) (x := t + e') (by omega) (by omega)
      refine (ih (by omega)).trans ?_
      change columns n t (t + e') ≤ columns n t (t + (e' + 1))
      rw [show t + (e' + 1) = (t + e') + 1 by omega, hs]; omega
  have hwa_le : wa ≤ 27000000 := by
    change columns n t a ≤ 27000000
    unfold columns
    have h1 : Nat.choose a (t - 2) ≤ Nat.choose 49 4 := by
      have hsym : Nat.choose a (t - 2) = Nat.choose a (a - (t - 2)) :=
        (Nat.choose_symm (by omega : t - 2 ≤ a)).symm
      rw [hsym]
      have : a - (t - 2) ≤ 4 := by omega
      calc Nat.choose a (a - (t - 2)) ≤ Nat.choose 49 (a - (t - 2)) :=
            Nat.choose_le_choose _ (by omega)
        _ ≤ Nat.choose 49 4 := by
            have hle4 : ∀ k ≤ 4, Nat.choose 49 k ≤ Nat.choose 49 4 := by
              intro k hk
              interval_cases k
              · simp [Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · simp [Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · rw [Nat.choose_two_right, Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · rw [Nat.choose_eq_descFactorial_div_factorial,
                  Nat.choose_eq_descFactorial_div_factorial]
                norm_num [Nat.descFactorial, Nat.factorial]
              · exact le_rfl
            exact hle4 _ this
    have h2 : Nat.choose a (t - 1) ≤ Nat.choose 49 3 := by
      have hsym : Nat.choose a (t - 1) = Nat.choose a (a - (t - 1)) :=
        (Nat.choose_symm (by omega : t - 1 ≤ a)).symm
      rw [hsym]
      have : a - (t - 1) ≤ 3 := by omega
      calc Nat.choose a (a - (t - 1)) ≤ Nat.choose 49 (a - (t - 1)) :=
            Nat.choose_le_choose _ (by omega)
        _ ≤ Nat.choose 49 3 := by
            have hle3 : ∀ k ≤ 3, Nat.choose 49 k ≤ Nat.choose 49 3 := by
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
    have h49_4 : Nat.choose 49 4 = 211876 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    have h49_3 : Nat.choose 49 3 = 18424 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    have : n - a ≤ 127 := by omega
    have hm : Nat.choose a (t - 2) * (n - a) ≤ 211876 * 127 := Nat.mul_le_mul (by omega) this
    omega
  have hstep_at_a : wa ≤ Nat.choose a (t - 3) * (n - a - 1) := by
    -- Compute C(a, t-3)*(n-a-1) ≥ C(a, t-2)*(n-a) + C(a, t-1) directly!
    -- Since a ≥ 46, t - 3 ≥ 43, a - (t - 3) = 3 + extra ≤ 5, and n - a - 1 ≥ 123:
    -- (3+extra) * C(a, t-3) = (t-2) * C(a, t-2), so C(a, t-3) ≥ (44/5) * C(a, t-2).
    -- So 123 * C(a, t-3) ≥ 1082 * C(a, t-2) ≥ 127 * C(a, t-2) + C(a, t-1)!
    have hc1 : Nat.choose a (t - 2) * (t - 2) = Nat.choose a (t - 3) * (a - (t - 3)) := by
      simpa [show t - 3 + 1 = t - 2 by omega] using Nat.choose_succ_right_eq a (t - 3)
    have hc2 : Nat.choose a (t - 1) * (t - 1) = Nat.choose a (t - 2) * (a - (t - 2)) := by
      simpa [show t - 2 + 1 = t - 1 by omega] using Nat.choose_succ_right_eq a (t - 2)
    have h1 : 44 * Nat.choose a (t - 2) ≤ 5 * Nat.choose a (t - 3) := by
      have : 44 * Nat.choose a (t - 2) ≤ (t - 2) * Nat.choose a (t - 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have : (a - (t - 3)) * Nat.choose a (t - 3) ≤ 5 * Nat.choose a (t - 3) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    have h2 : Nat.choose a (t - 1) ≤ Nat.choose a (t - 2) := by
      have : 45 * Nat.choose a (t - 1) ≤ 4 * Nat.choose a (t - 2) := by
        have := Nat.mul_le_mul_right (Nat.choose a (t - 1)) (by omega : 45 ≤ t - 1)
        have := Nat.mul_le_mul_right (Nat.choose a (t - 2)) (by omega : a - (t - 2) ≤ 4)
        linarith
      omega
    have h3 : 121 * Nat.choose a (t - 3) ≤ Nat.choose a (t - 3) * (n - a - 1) := by
      rw [mul_comm 121]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : Nat.choose a (t - 2) * (n - a) ≤ 127 * Nat.choose a (t - 2) := by
      rw [mul_comm 127]; exact Nat.mul_le_mul_left _ (by omega)
    unfold wa columns; omega
  have hgn2 : wa ≤ Nat.choose (n - 2) (t - 3) * (n - (n - 2) - 1) := by
    have h1 : Nat.choose 169 5 ≤ Nat.choose (n - 2) 5 := Nat.choose_le_choose 5 (by omega)
    have h2 : Nat.choose (n - 2) 5 ≤ Nat.choose (n - 2) (t - 3) := by
      have := choose_ge_min_of_mem_Icc (m := n - 2) (a := 5) (b := n - 2 - 5) (k := t - 3)
        rfl (by omega) (by omega) (by omega)
      rwa [Nat.choose_symm (by omega : 5 ≤ n - 2), min_self] at this
    have h169 : Nat.choose 169 5 = 1082239158 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [show n - (n - 2) - 1 = 1 by omega, mul_one]
    omega
  by_cases hxn : x = n
  · rw [hxn]
    have hcn_eq : columns n t n = Nat.choose n (t - 1) := by unfold columns; simp
    have h1 : Nat.choose 171 6 ≤ Nat.choose n 6 := Nat.choose_le_choose 6 (by omega)
    have h2 : Nat.choose n 6 ≤ Nat.choose n (t - 1) := by
      have := choose_ge_min_of_mem_Icc (m := n) (a := 6) (b := n - 6) (k := t - 1)
        rfl (by omega) (by omega) (by omega)
      rwa [Nat.choose_symm (by omega : 6 ≤ n), min_self] at this
    have h171 : Nat.choose 171 6 = 31778477094 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
    rw [hcn_eq]
    have hmul : (n - a + 1) * wa ≤ 128 * 27000000 := Nat.mul_le_mul (by omega) hwa_le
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

/-- `fullExactQ J n extra ≤ fullSimpleQ J n * columns n (J+2) (J+2) / columns n (J+2) (J+2+extra)`
for `44 ≤ J ≤ 45`, `171 ≤ n ≤ 173`, `extra ≤ 2`. -/
lemma fullExactQ_le_sharp {J n extra : ℕ}
    (hJ1 : 44 ≤ J) (hJ2 : J ≤ 45) (hn1 : 171 ≤ n) (hn2 : n ≤ 173) (he : extra ≤ 2) :
    fullExactQ J n extra ≤
      fullSimpleQ J n * ((columns n (J + 2) (J + 2) : ℕ) : ℚ) /
        ((columns n (J + 2) (J + 2 + extra) : ℕ) : ℚ) := by
  unfold fullExactQ fullSimpleQ
  have hle : J + 2 + extra ≤ n := by omega
  rw [dite_eq_left hle]
  have hw_pos : 0 < columns n (J + 2) (J + 2) := by
    unfold columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2); omega
  have hwa_pos : 0 < columns n (J + 2) (J + 2 + extra) := by
    unfold columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2 + extra); omega
  have hsup : (Finset.Icc (J + 2 + extra) n).sup' (Finset.nonempty_Icc.mpr hle)
      (fun x => ((columns n (J + 2) (J + 2) * (x - (J + 2) - extra + 1) : ℕ) : ℚ) /
        (columns n (J + 2) x : ℚ)) ≤
      ((columns n (J + 2) (J + 2) : ℕ) : ℚ) /
        ((columns n (J + 2) (J + 2 + extra) : ℕ) : ℚ) := by
    refine Finset.sup'_le _ _ fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    have hlin := columns_lin_lb_direct hJ1 hJ2 hn1 hn2 he hx.1 hx.2
    have hx_pos : 0 < columns n (J + 2) x :=
      lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hwa_pos) hlin
    rw [div_le_div_iff₀ (by exact_mod_cast hx_pos) (by exact_mod_cast hwa_pos)]
    have hnat : columns n (J + 2) (J + 2) * (x - (J + 2) - extra + 1) *
        columns n (J + 2) (J + 2 + extra) ≤
        columns n (J + 2) (J + 2) * columns n (J + 2) x := by
      have hlin' : (x - (J + 2) - extra + 1) * columns n (J + 2) (J + 2 + extra) ≤
          columns n (J + 2) x := by
        simpa [Nat.sub_sub] using hlin
      calc _ = columns n (J + 2) (J + 2) *
              ((x - (J + 2) - extra + 1) * columns n (J + 2) (J + 2 + extra)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hlin'
    exact_mod_cast hnat
  have hbn : (0 : ℚ) ≤ ((Nat.choose n (J + 2 - 1) *
      (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
      ((columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2) : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsup hbn

lemma fullExactQ_le_simple {J n extra : ℕ}
    (hJ1 : 44 ≤ J) (hJ2 : J ≤ 45) (hn1 : 171 ≤ n) (hn2 : n ≤ 173) (he : extra ≤ 2) :
    fullExactQ J n extra ≤ fullSimpleQ J n := by
  have h1 := fullExactQ_le_sharp hJ1 hJ2 hn1 hn2 he
  have hwa_pos : 0 < columns n (J + 2) (J + 2 + extra) := by
    unfold columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2 + extra); omega
  have hmono : columns n (J + 2) (J + 2) ≤ columns n (J + 2) (J + 2 + extra) := by
    clear h1 hwa_pos
    induction extra with
    | zero => simp
    | succ e' ih =>
      have hs := columns_succ (n := n) (t := J + 2) (x := J + 2 + e') (by omega) (by omega)
      exact (ih (by omega)).trans (by
        rw [show J + 2 + (e' + 1) = (J + 2 + e') + 1 by omega, hs]; omega)
  have hbn : 0 ≤ fullSimpleQ J n := by
    unfold fullSimpleQ; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ fullSimpleQ J n * (((columns n (J + 2) (J + 2) : ℕ) : ℚ) /
          ((columns n (J + 2) (J + 2 + extra) : ℕ) : ℚ)) := by rwa [mul_div_assoc] at h1
    _ ≤ fullSimpleQ J n * 1 := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (by exact_mod_cast hwa_pos)).mpr
            (by rw [one_mul]; exact_mod_cast hmono)) hbn
    _ = fullSimpleQ J n := mul_one _

/-- Helper to bound `fullSimpleQ J n ≤ B`. -/
private lemma fullSimpleQ_le_of_check {J n B : ℕ} (hJn : J + 1 ≤ n)
    (hchk : checkRatioProdLE (n - (J + 1) + 1) 1 B (J + 1)
      (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2)
      (columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2))) :
    fullSimpleQ J n ≤ (B : ℚ) := by
  unfold fullSimpleQ; dsimp only
  set w := columns n (J + 2) (J + 2)
  have hw_pos : 0 < w := by
    unfold w columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2); omega
  have hww_pos : (0 : ℚ) < ((w * w : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hw_pos hw_pos
  rw [show J + 2 - 1 = J + 1 by omega, Nat.cast_mul, div_le_iff₀ hww_pos]
  have hch : (Nat.choose n (J + 1) : ℚ) =
      ∏ k ∈ Finset.range (J + 1), (((n - (J + 1) + 1 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
    have := choose_add_eq_prod (n - (J + 1)) (J + 1)
    rwa [show n - (J + 1) + (J + 1) = n by omega] at this
  rw [hch, mul_comm]
  exact checkRatioProdLE_sound'' (n - (J + 1) + 1) 1 B (by omega) (J + 1)
    (w + 36 * Nat.choose (n - (J + 2)) 2) (w * w) (Nat.mul_pos hw_pos hw_pos) hchk

/-- Helper to bound `fullExactQ J n extra ≤ B` using the sharp `x = t + extra` factor. -/
private lemma fullExactQ_le_of_check {J n extra B : ℕ}
    (hJ1 : 44 ≤ J) (hJ2 : J ≤ 45) (hn1 : 171 ≤ n) (hn2 : n ≤ 173) (he : extra ≤ 2)
    (hchk : checkRatioProdLE (n - (J + 1) + 1) 1 B (J + 1)
      (columns n (J + 2) (J + 2) + 36 * Nat.choose (n - (J + 2)) 2)
      (columns n (J + 2) (J + 2) * columns n (J + 2) (J + 2 + extra))) :
    fullExactQ J n extra ≤ (B : ℚ) := by
  have h1 := fullExactQ_le_sharp hJ1 hJ2 hn1 hn2 he
  refine h1.trans ?_
  unfold fullSimpleQ; dsimp only
  set w := columns n (J + 2) (J + 2)
  set wa := columns n (J + 2) (J + 2 + extra)
  have hw_pos : 0 < w := by
    unfold w columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2); omega
  have hwa_pos : 0 < wa := by
    unfold wa columns; have := Nat.choose_pos (by omega : J + 2 - 1 ≤ J + 2 + extra); omega
  have hwwa_pos : (0 : ℚ) < ((w * wa : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hw_pos hwa_pos
  have hsimp : ((Nat.choose n (J + 2 - 1) * (w + 36 * Nat.choose (n - (J + 2)) 2) : ℕ) : ℚ) /
        ((w * w : ℕ) : ℚ) * (w : ℚ) / (wa : ℚ) =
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
  exact checkRatioProdLE_sound'' (n - (J + 1) + 1) 1 B (by omega) (J + 1)
    (w + 36 * Nat.choose (n - (J + 2)) 2) (w * wa) (Nat.mul_pos hw_pos hwa_pos) hchk

/-- Helper to bound `ordinaryExactQ J 1 n ex ≤ B` (`E = 1`). -/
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
    have hsnd := checkRatioProdLE_sound'' (n - J + 1) 1
      (B * Nat.choose (J + 3 + ex) J * (Nat.choose (J + 3) 3 - 252)) (by omega) J
      (Nat.choose (J + 3) 3) 1 Nat.one_pos hchk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one] at hsnd
    exact hsnd
  have hrew : (B : ℚ) * ((Nat.choose (J + 3 + ex) J : ℚ) *
      ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) / (Nat.choose (J + 3) 3 : ℚ)) =
      (B : ℚ) * (Nat.choose (J + 3 + ex) J : ℚ) *
        ((Nat.choose (J + 3) 3 - 252 : ℕ) : ℚ) / (Nat.choose (J + 3) 3 : ℚ) := by ring
  rw [hrew, le_div_iff₀ hc3_pos]
  exact hmul

/-- Helper to bound `ordinaryExactQ J 2 n ex ≤ B` (`E = 2`). -/
private lemma ord2_le_of_check {J n ex B : ℕ} (hJn : J ≤ n)
    (hchk : checkRatioProdLE (n - J + 1) 1
      (B * Nat.choose (J + 4 + ex) J * Nat.choose (4 + ex) 2) J
      (Nat.choose (6 + ex) 2) 1) :
    ordinaryExactQ J 2 n ex ≤ (B : ℚ) := by
  unfold ordinaryExactQ basesQ
  rw [ite_eq_right (by omega : ¬(2 : ℕ) = 0), ite_eq_right (by omega : ¬(2 : ℕ) = 1)]
  rw [show J + 2 + 2 + ex = J + 4 + ex by omega,
    show J + 4 + ex - J = 4 + ex by omega,
    show 4 + ex + 2 = 6 + ex by omega]
  have ha_pos : (0 : ℚ) < (Nat.choose (J + 4 + ex) J : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : J ≤ J + 4 + ex)
  have h4_pos : (0 : ℚ) < (Nat.choose (4 + ex) 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 4 + ex)
  have h6_pos : (0 : ℚ) < (Nat.choose (6 + ex) 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 6 + ex)
  have hden_pos : (0 : ℚ) < (Nat.choose (J + 4 + ex) J : ℚ) *
      (Nat.choose (4 + ex) 2 : ℚ) / (Nat.choose (6 + ex) 2 : ℚ) :=
    div_pos (mul_pos ha_pos h4_pos) h6_pos
  rw [div_le_iff₀ hden_pos]
  have hmul : (Nat.choose n J : ℚ) * (Nat.choose (6 + ex) 2 : ℚ) ≤
      (B : ℚ) * (Nat.choose (J + 4 + ex) J : ℚ) * (Nat.choose (4 + ex) 2 : ℚ) := by
    have hch : (Nat.choose n J : ℚ) =
        ∏ k ∈ Finset.range J, (((n - J + 1 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
      have := choose_add_eq_prod (n - J) J
      rwa [show n - J + J = n by omega] at this
    rw [hch, mul_comm]
    have hsnd := checkRatioProdLE_sound'' (n - J + 1) 1
      (B * Nat.choose (J + 4 + ex) J * Nat.choose (4 + ex) 2) (by omega) J
      (Nat.choose (6 + ex) 2) 1 Nat.one_pos hchk
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one] at hsnd
    exact hsnd
  have hrew : (B : ℚ) * ((Nat.choose (J + 4 + ex) J : ℚ) *
      (Nat.choose (4 + ex) 2 : ℚ) / (Nat.choose (6 + ex) 2 : ℚ)) =
      (B : ℚ) * (Nat.choose (J + 4 + ex) J : ℚ) *
        (Nat.choose (4 + ex) 2 : ℚ) / (Nat.choose (6 + ex) 2 : ℚ) := by ring
  rw [hrew, le_div_iff₀ h6_pos]
  exact hmul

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

end Helpers

section Direct46

private lemma d1_ord_45_0_172_0 :
    ordinaryExactQ 45 0 172 0 ≤ (37067876915952530167368712733270737797 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 172 - (45 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d1_ord_45_0_172_1 :
    ordinaryExactQ 45 0 172 1 ≤ (2335009944153659469978807118908503634 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 172 (45 + 2) (45 + 2 + 1) = 2145832 := by
    unfold columns
    rw [show 45 + 2 - 2 = 45 by omega, show 45 + 2 - 1 = 46 by omega,
      show 45 + 2 + 1 = 48 by omega, choose_add_symm_eq 45 3,
      show 48 = 46 + 2 by omega, choose_add_symm_eq 46 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 172 - (45 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma d1_ord_45_0_173_1 :
    ordinaryExactQ 45 0 173 1 ≤ (3172476071304669696402190927942061178 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine fullExactQ_le_of_check (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  have hwa : columns 173 (45 + 2) (45 + 2 + 1) = 2163128 := by
    unfold columns
    rw [show 45 + 2 - 2 = 45 by omega, show 45 + 2 - 1 = 46 by omega,
      show 45 + 2 + 1 = 48 by omega, choose_add_symm_eq 45 3,
      show 48 = 46 + 2 by omega, choose_add_symm_eq 46 2]
    norm_num [Nat.descFactorial, Nat.factorial]
  rw [show 173 - (45 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq, hwa]
  simp only [checkRatioProdLE]; norm_num

private lemma d1_ord_46_1_172_0 :
    ordinaryExactQ 46 1 172 0 ≤ (89988648264687702864502725450707286971 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 46 + 3 + 0 = 46 + 3 by omega, choose_add_symm_eq 46 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d1_ord_46_1_173_0 :
    ordinaryExactQ 46 1 173 0 ≤ (122582961809377736972905287424979217685 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 46 + 3 + 0 = 46 + 3 by omega, choose_add_symm_eq 46 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

/-- Exact `direct(46, 1)` bound: `directExactQ 46 1 ≤ BLS_COUPLED_CAP + 1`. -/
theorem direct_46_1_le_cap : directExactQ 46 1 ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
  have hcap : (BLS_COUPLED_CAP : ℚ) = 127087769625448625860633526064761504594 := by
    unfold BLS_COUPLED_CAP; norm_num
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]; linarith [d1_ord_46_1_172_0, d1_ord_45_0_172_0, hcap]
  · simp [Finset.sum_range_succ]; linarith [d1_ord_46_1_172_0, d1_ord_45_0_172_1, hcap]
  · simp [Finset.sum_range_succ]; linarith [d1_ord_46_1_173_0, d1_ord_45_0_173_1, hcap]

private lemma d2_ord_44_0_171_0 :
    ordinaryExactQ 44 0 171 0 ≤ (10663957440737489042963026996614552970 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 171 - (44 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d2_ord_44_0_171_1 :
    ordinaryExactQ 44 0 171 1 ≤ (10663957440737489042963026996614552970 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 171 - (44 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d2_ord_44_0_171_2 :
    ordinaryExactQ 44 0 171 2 ≤ (10663957440737489042963026996614552970 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 171 - (44 + 2) = 125 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d2_ord_44_0_172_1 :
    ordinaryExactQ 44 0 172 1 ≤ (14406903012360819196460487787314390622 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 172 - (44 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d2_ord_44_0_172_2 :
    ordinaryExactQ 44 0 172 2 ≤ (14406903012360819196460487787314390622 : ℚ) := by
  unfold ordinaryExactQ; rw [ite_eq_left rfl]
  refine (fullExactQ_le_simple (by omega) (by omega) (by omega) (by omega) (by omega)).trans ?_
  refine fullSimpleQ_le_of_check (by omega) ?_
  rw [show 172 - (44 + 2) = 126 by omega, Nat.choose_two_right, columns_diag_eq]
  simp only [checkRatioProdLE]; norm_num

private lemma d2_ord_45_1_171_0 :
    ordinaryExactQ 45 1 171 0 ≤ (25659507454110437512236524016141406124 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 45 + 3 + 0 = 45 + 3 by omega, choose_add_symm_eq 45 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d2_ord_45_1_171_1 :
    ordinaryExactQ 45 1 171 1 ≤ (2094653669723301021407063184991135194 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 45 + 3 + 1 = 45 + 4 by omega, choose_add_symm_eq 45 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d2_ord_45_1_172_0 :
    ordinaryExactQ 45 1 172 0 ≤ (34751458914228309071690410478553715380 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 45 + 3 + 0 = 45 + 3 by omega, choose_add_symm_eq 45 3,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d2_ord_45_1_172_1 :
    ordinaryExactQ 45 1 172 1 ≤ (2836853788916596658913502896208466562 : ℚ) := by
  refine ord1_le_of_check (by omega) (by omega) ?_
  rw [show 45 + 3 + 1 = 45 + 4 by omega, choose_add_symm_eq 45 4,
    Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d2_ord_46_2_171_0 :
    ordinaryExactQ 46 2 171 0 ≤ (13004049839535894914190015323047532489 : ℚ) := by
  refine ord2_le_of_check (by omega) ?_
  rw [show 46 + 4 + 0 = 46 + 4 by omega, choose_add_symm_eq 46 4,
    Nat.choose_two_right, Nat.choose_two_right]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

private lemma d2_ord_46_2_172_0 :
    ordinaryExactQ 46 2 172 0 ≤ (17751560098414078771751449488604568160 : ℚ) := by
  refine ord2_le_of_check (by omega) ?_
  rw [show 46 + 4 + 0 = 46 + 4 by omega, choose_add_symm_eq 46 4,
    Nat.choose_two_right, Nat.choose_two_right]
  norm_num [Nat.descFactorial, Nat.factorial, checkRatioProdLE]

/-- Exact `direct(46, 2)` bound: `directExactQ 46 2 ≤ BLS_COUPLED_CAP + 1`. -/
theorem direct_46_2_le_cap : directExactQ 46 2 ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
  have hcap : (BLS_COUPLED_CAP : ℚ) = 127087769625448625860633526064761504594 := by
    unfold BLS_COUPLED_CAP; norm_num
  unfold directExactQ
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  refine Finset.sup'_le _ _ fun v hv => ?_
  rw [Finset.mem_range] at hv
  interval_cases b <;> interval_cases v
  · simp [Finset.sum_range_succ]
    linarith [d2_ord_46_2_171_0, d2_ord_45_1_171_0, d2_ord_44_0_171_0, hcap]
  · simp [Finset.sum_range_succ]
    linarith [d2_ord_46_2_171_0, d2_ord_45_1_171_0, d2_ord_45_1_171_1, d2_ord_44_0_171_1, hcap]
  · simp [Finset.sum_range_succ]
    linarith [d2_ord_46_2_171_0, d2_ord_45_1_171_1, d2_ord_44_0_171_2, hcap]
  · simp [Finset.sum_range_succ]
    linarith [d2_ord_46_2_172_0, d2_ord_45_1_172_0, d2_ord_45_1_172_1, d2_ord_44_0_172_1, hcap]
  · simp [Finset.sum_range_succ]
    linarith [d2_ord_46_2_172_0, d2_ord_45_1_172_1, d2_ord_44_0_172_2, hcap]

end Direct46

section EnvTable

/-- Ceiling table for `env0 i d` (`0 ≤ i ≤ 46`, `0 ≤ d ≤ 21`). -/
def envTable : List (List ℕ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [43, 33, 26, 22, 19, 17, 15, 14, 13, 12, 11, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 7],
  [1377, 862, 573, 419, 319, 256, 205, 175, 150, 129, 111, 95, 89, 77, 72, 63, 58, 56, 49, 46, 44,
    42],
  [35777, 18992, 10971, 7082, 4839, 3519, 2591, 2033, 1624, 1308, 1060, 860, 752, 630, 554, 471,
    411, 378, 327, 291, 268, 248],
  [781110, 362931, 186404, 108036, 67121, 44708, 30509, 22182, 16592, 12588, 9652, 7443, 6119,
    4942, 4123, 3394, 2834, 2482, 2107, 1801, 1592, 1428],
  [14729491, 6138273, 2853805, 1505507, 859616, 529094, 336972, 228563, 160822, 115437, 84077,
    61831, 48048, 37360, 29757, 23673, 19016, 15908, 13182, 10907, 9272, 8049],
  [244877777, 93301225, 39840155, 19348977, 10244544, 5870784, 3510327, 2234437, 1484985, 1012294,
    702790, 494373, 364888, 272974, 208508, 160267, 124267, 99675, 80332, 64605, 53001, 44515],
  [3645957999, 1289881848, 512009579, 231146410, 114352503, 61412613, 34651418, 20807380, 13109359,
    8514805, 5652203, 3813463, 2684824, 1932589, 1420184, 1055293, 791682, 611041, 478031, 374364,
    297460, 241875],
  [49220432977, 16376007603, 6104733450, 2583337200, 1202096370, 608477648, 325436518, 185203794,
    110989260, 68885995, 43841074, 28438947, 19170749, 13286143, 9414782, 6769628, 4922290,
    3667409, 2783111, 2123842, 1639416, 1292487],
  [608543534977, 192433491030, 67964485594, 27158017736, 11956227896, 5733220975, 2918145831,
    1580411149, 903678210, 537316403, 328652154, 205426001, 133030766, 88859795, 60824617,
    42368018, 29900108, 21563555, 15877029, 11808258, 8875031, 6796609],
  [6947538690977, 2106772450003, 710352822808, 269797419346, 112965153254, 51549849863,
    25059764198, 12963552159, 7093053374, 4049652732, 2385688710, 1439740153, 898294574, 579096580,
    383442391, 259023582, 177631773, 124283803, 88855148, 64409728, 47209655, 35186605],
  [73750795334977, 21608778788027, 7002338246794, 2542798034285, 1017394699460, 443654531352,
    206657214342, 102453101581, 53786370151, 29549098326, 16798313458, 9805506294, 5909555200,
    3682412748, 2361539287, 1548684726, 1033097619, 702594015, 488284990, 345039165, 246882680,
    179401127],
  [732240039397262, 208634204227846, 65359715935181, 22813797773149, 8760592705633, 3664402852409,
    1640463194186, 781762400452, 394784732504, 209110323700, 114915183442, 64986708069,
    37917140826, 22875275610, 14224998851, 9064933953, 5887630613, 3898122222, 2636745886,
    1816955437, 1270017810, 901097302],
  [6834240367707777, 1904039654154070, 579657506821551, 195424921696250, 72313210007963,
    29115015606578, 12561662011897, 5770040180851, 2809555786860, 1437482399574, 764847212859,
    419669976025, 237521297015, 138964487999, 83891640425, 51995556989, 32907873630, 21239014818,
    14000466609, 9413175046, 6430867277, 4460314638],
  [60226743240424777, 16484354842175610, 4899364003600660, 1602451801842727, 573515457233047,
    222989248694012, 92963843585684, 41262984886983, 19416315106084, 9612787236290, 4959408956770,
    2643842058006, 1454011669270, 826310627113, 484841466599, 292522238496, 180541938357,
    113712289117, 73137115482, 48012145336, 32073942844, 21765788708],
  [503070443537665777, 135819306623756143, 39570967361726045, 12606849223887151, 4379273691090586,
    1649303711064097, 666041465738312, 286333198747596, 130479759296280, 62615168243696,
    31366582482202, 16266082380276, 8705990565423, 4813279143287, 2748271138189, 1615486508968,
    972999874693, 598601824817, 376075563657, 241241785129, 157662347039, 104757000872],
  [3996615190327011443, 1068025390928879151, 306139181224919846, 95351652167359877,
    32253356220576758, 11799854305989185, 4626638555788247, 1930635822000377, 853696103267667,
    397743267110678, 193716386964529, 97834058234651, 51029024706568, 27486517526720,
    15290587276201, 8764557796775, 5154898599206, 3100166447615, 1904419754182, 1194725750675,
    764266844499, 497491607232],
  [30290136179320507777, 8036043064174187074, 2273517395126387369, 694609911043057352,
    229490569053027180, 81779721280761013, 31202974894825933, 12664232592118735, 5444179377644769,
    2466495389955698, 1169409006740016, 575789675280941, 293027376093504, 153984013699097,
    83557540504676, 46745458060883, 26865510577005, 15805213645004, 9501699490300, 5834438670877,
    3655336378074, 2332266878963],
  [219603487300073681377, 57989070171415426391, 16238961807262279185, 4881552684298802966,
    1579793730200887134, 549762666793472545, 204560390990382187, 80907620231109204,
    33874296293258326, 14946158683847613, 6906670790300538, 3318800472126660, 1649737288349332,
    846806108688240, 448752652637861, 245246736087288, 137819597843942, 79364721788614,
    46729040170744, 28107791106716, 17257364852359, 10798176118794],
  [1526767102181464641948, 402164643157062917703, 111755077431801300357, 33145658529095937469,
    10535325246516655871, 3589018204611096161, 1305022471858339879, 503928738785340357,
    205833614212668837, 88578702432192429, 39942916166381466, 18749525660115967, 9112606302116677,
    4574070057429958, 2369883462613383, 1266386166849183, 696336304716370, 392734616774349,
    226626849390907, 133634824926031, 80457063796729, 49394793777342],
  [5254892003354418604735, 2685633569795396316024, 742214366676643342608, 217740211711224911908,
    68142953018640357281, 22777549537775637540, 8109870963834252746, 3062770277102220976,
    1222457739870880469, 513834386821632074, 226367298857440920, 103899383195035266,
    49417366665545136, 24281518615732800, 12313012837100522, 6439445348716045, 3466958243605746,
    1916177808744153, 1084332744382590, 627245801643572, 370558097600615, 223324202218784],
  [29735750912979680213449, 16887413281943003986042, 4764233272558860531395,
    1385600649930287395474, 427944701050889286805, 140664968360297133609, 49135595562681777256,
    18179626752169756536, 7101561548888993590, 2919600596433834586, 1258041666023014802,
    565126355075986226, 263267058948428140, 126746015178558376, 62968276794918604,
    32258858328743412, 17017967674740306, 9222396830701986, 5120625802061615, 2907603635679982,
    1686541129270270, 998309404113896],
  [163376615847851086681258, 102352346702140958014445, 29534305545920173617663,
    8551225723154634182503, 2612028101850758776805, 846041463944540693371, 290478992859568658364,
    105464688280182268055, 40381068950877006274, 16259763375173900808, 6860582456055169095,
    3018981532942640710, 1378628322159953462, 650875718836299211, 317094889271411739,
    159275264612799368, 82391829181506248, 43804080063264209, 23876387285127216, 13315633793412536,
    7587907979615094, 4413740692354001],
  [872585422721495774364233, 599125111165950189135186, 177055059540916649165627,
    51222714806401866661926, 15509169263980960512882, 4959876443015532943562,
    1676821694810076616932, 598379885128125798406, 224895357682043975146, 88808408147509003732,
    36733623181462905414, 15849201308673354967, 7100169331045863644, 3289850259387678472,
    1573062181239189088, 775375185021756672, 393593014095888220, 205411067632984577,
    109968139625914048, 60264789631179010, 33756741979699193, 19305754009945654],
  [4535361162585762695832054, 3393108797049463700703940, 1027775154152156481507828,
    298044556848033660722718, 89654320008547204289636, 28362375913550884351254,
    9458051970738984524309, 3322491126842157200228, 1227473950311244153541, 475968868434944859503,
    193211361987123603834, 81811564681255503095, 35981693905882514888, 16374454830838258562,
    7690633152315597557, 3722997331710599513, 1855882448181931505, 951331291676282159,
    500467295568954845, 269638700824452515, 148537495317125102, 83564493285963854],
  [22964164042819225386665331, 18622505381415733721355681, 5784093390035218173413447,
    1685842996508998477891065, 504941800517717920020900, 158306639355545376329085,
    52158306020924313720127, 18063939440660546393335, 6569031624979819237531,
    2504391091438875268686, 998794345158660782014, 415423173257203821599, 179510633312145747657,
    80289331575986583181, 37068100250805456162, 17637372119376668096, 8640370408546089979,
    4352948354874630969, 2251345424590802377, 1193037053071140622, 646648881166779023,
    358031737995427483],
  [113382435606323267567376914, 99191349864166550911013593, 31596270780699362635695108,
    9276806768276163894327111, 2772596007787873684570082, 862993958478724087785260,
    281380901686541724494344, 96215755503696576157392, 34487017129795625881538,
    12942564497752291485577, 5076721399643842031625, 2075988876820858458241, 882028886379636053451,
    387994704554973441084, 176203981404513874657, 82465124651119625166, 39730151222519720596,
    19683857114522597135, 10013864632505326865, 5221661515871985823, 2785953819125567395,
    1518764131110227485],
  [546378474633991344144182749, 513434713347670960817327786, 167722534132999010460313252,
    49699232709184278870548888, 14851631979223950419397855, 4597413526212018409579546,
    1485722884324367550816744, 502306907851527245501596, 177690718621873151276293,
    65722056855536935033589, 25382030038557925186296, 10213857004438682105606,
    4270044753892900550923, 1848571533050518871014, 826335095910958111683, 380653903832751003132,
    180480996834301098835, 87989425353375354517, 44053286088160381926, 22613565847456677229,
    11881311681585825793, 6380113796818681722],
  [2571976831541004995393068480, 2585861380800300343682478857, 866102705491860388865538710,
    259412684139212256093494258, 77652655604008551302749036, 23946524249258350446597442,
    7681713113302082944073595, 2571393047096410217450558, 898880162185257609622122,
    328047518874413057381469, 124870887317540946317118, 49492684621644989690385,
    20374975426505074983727, 8686472588241606837396, 3824392078383173230357,
    1735146653642530750866, 810169206143823583442, 388912650875149708165, 191727489724989272635,
    96927955644983726864, 50170394218247071425, 26548045870594275178],
  [11836348766464148199410565893, 12686882399551473561192161893, 4355250368755990947273420509,
    1320198732536783456338172169, 396528717854942795621880216, 122012547713280456401769559,
    38908520486119260728924556, 12912672305357744305714829, 4466065455306684351366231,
    1610070704846833910206854, 604685364045103397803137, 236276161693438674382915,
    95856299821772338377348, 40270794118356402893740, 17472997946692790892396,
    7812770445980261582236, 3594646420780772036375, 1700096072511162734833, 825698959460283859543,
    411295490658247258810, 209809643911391191929, 109445052878780849017],
  [53293892272623845087376342688, 60743255125125237050556411488, 21347392257511308560945553720,
    6555488772091445655991972488, 1978624547002792093912584734, 608410660296433981872642572,
    193140451735878259128653755, 63631285451521315283645337, 21801162743160496931125143,
    7772674207630530171590404, 2883099109799211373361863, 1111613898051960958408712,
    444767985336352664770578, 184250181075764506989103, 78830890036761921274725,
    34757517909148529179775, 15767787491697025578343, 7351661805267531267620,
    3519512279507626298610, 1728143885692723693695, 869148862349816993206, 447104381807408028818],
  [234941404653648198087340920307, 284064046026320961501131453724, 102090463219207573820278057894,
    31782919811645609112345251610, 9652759200409771559742535918, 2970344118299534741201056865,
    939955809933607773590437991, 307807260687050355890789962, 104592072651180867907490167,
    36917842531281855722076733, 13538422148904508992775903, 5155350532482293434091856,
    2035885764718990045740300, 832179214668065712988152, 351290494370534528920326,
    152817745043981193978117, 68393191773749603385256, 31453781785208415567962,
    14850814590601937400779, 7191412821780353707131, 3567326385509126279439,
    1810325046783466919680],
  [1014753665169115969558070655425, 1298578496120324395433743788453,
    476790525264468692660782802896, 150558872160323255795879124285, 46064237751491564859443554742,
    14204117595441693993394567087, 4486434208485910156343742376, 1462099633256150315260151369,
    493293312888598017816277491, 172565899707291487922007744, 62626857973009294417389642,
    23574159246295080579703657, 9195730873766664763957145, 3711302026047475218840809,
    1546627910300694722023241, 664172859539782200009360, 293407885301071829827828,
    133172657525629049524497, 62044250029661079499163, 29643938669662700759018,
    14509534823277457428283, 7266410266318213430042],
  [4296961462400895036549381665551, 5807531607649228546245354165026,
    2176411269628847324922666432740, 697328581072567455682045245530,
    215140822218340260626672500873, 66557015120209455439264836148, 21008787298832451024333442219,
    6821698162071279533895608399, 2287771574213146598889223269, 794016601995358613566276459,
    285452148668827198245524471, 106311752241395032251269936, 40994638111245708914437133,
    16346883344727336271510098, 6729063910882259909039507, 2854078038845785213241089,
    1245181705659360272460917, 558068425507719159541332, 256688663681783378712511,
    121064386176843737555366, 58492589491733674005825, 28918419457069372835067],
  [17849592460818194937513589705986, 25427570822680406067344523641466,
    9717882060567990495991720512257, 3159907267365095947366644804877,
    983893443421499014096098615033, 305714697096001894019318035313, 96548719351465318429591942327,
    31271268352154217733967253129, 10435823214721634140281383967, 3597120263091803289824000903,
    1282252314976088678399994007, 472908725679222408491319761, 180410065257689404214200236,
    71126516855347636733854285, 28937702571041152444621806, 12128770803881420360870279,
    5228497010839853198664382, 2315057193689241664860812, 1051795226384683572210686,
    489914764673083256798862, 233750545810860670304214, 114127499695482921143054],
  [72780308397864332842229277443880, 109070895897287004973083088251552,
    42476190076451284708411625039154, 14018313696861454965181171176225,
    4408156639012624678197969258884, 1377050997102078273856998040345,
    435585501953037497749957195972, 140880196943282231972254805173, 46832379304479980918817981800,
    16047917785174680823220370643, 5677548024217054147091044833, 2075391010563261137645607335,
    783904473570505070120851218, 305770254162934447658269893, 123025930440467144908861712,
    50981930486573141661280485, 21726060930317434312317900, 9508373915805463891840866,
    4269101301312856987878692, 1964750534836944311897203, 926125756001149920265840,
    446715523812400690240476],
  [291446173735310104921590962462271, 458657100696283815784246832647552,
    181873754647445121448665099607751, 60921642242842451284864808254413,
    19358176551854737227498249561247, 6085014510052432884915939138683,
    1929807631178450600750619460267, 623900172233212292359358896680,
    206806563984498103347236175256, 70518343965905117091801292584, 24783816737681310436861193174,
    8987050819150834370574189822, 3363579195253290657834862200, 1298961851711241156311423836,
    517162129849841713958691387, 212001955192959232323308739, 89354680228277840316142719,
    38671066606152554451410456, 17166449101060017202655028, 7809647832744009586887501,
    3638379387959348466791436, 1734421798871342282462931],
  [1146806434280867010647928602872840, 1891960540372170740110018184671152,
    763370162333444998483432523586485, 259514926880531080608457731585881,
    83364683400918548062293916182206, 26388615286747368204014018605979,
    8398439552151653100835314319698, 2716731171241579093715826504837,
    898813334836448953189757142273, 305267947217422062697488573024, 106674992998388247941074481643,
    38405254871181329766175945852, 14253985438002356958523129611, 5453774974711210994360219547,
    2149910402365868103217425953, 872280652208262537683958218, 363791913453814832747909129,
    155762605694033429912610527, 68394034501337797751551062, 30771103475657966272406530,
    14174788901286551910058760, 6680570858881576366623991],
  [4436358805347981839674399851152585, 7660132919555618118494219967205152,
    3142789967186671850315227954363850, 1084224165782481512778389480428643,
    352223487331639429156749599045960, 112351672886416986517004047528416,
    35913375483327853510456156523995, 11634503803963673196144574217873,
    3845445673108078148963439487797, 1302049791693345366086200937810,
    452799657181972393696326322303, 161985472473067965464602632498, 59665113248513702481581952518,
    22633536180078591548384051718, 8839669815725185026442916042, 3551625634585734977256663842,
    1466392428130050201523662915, 621434924563976349833250323, 270023739253135512867792847,
    120195837601642362547971081, 54769808828547811297579690, 25530218648081675033054470],
  [16880109580340557364162426700617720, 30458147561090195852107969869601438,
    12699025262717131533155215450802140, 4445119973310557220108383023546635,
    1460755517199676436124901130863882, 469801178435424546104459731359448,
    150943833020626817018660289663409, 49014028366600291402778614416203,
    16198621983969288136215033195060, 5472796788236012583137509160331,
    1895642006946168641928449510500, 674410397910171679006395906305,
    246718467540089459496492148448, 92855999629877421693035012562, 35952160455135067043165030664,
    14312242237396455934982923597, 5852822535548264026329169828, 2456054246835416947878600643,
    1056528316843511940651361915, 465494836984342946392131285, 209905337590715982809270131,
    96809897980175015391794277],
  [63202410722893446794820767988732771, 118999274192166346584979975304489340,
    50390267240742897417705509746835429, 17893196159982981628815691301476911,
    5949219762826776453244042359112736, 1930113746351820017663223144444030,
    623741067865541918609537987752547, 203172616345812695157261680854699,
    67196106986334429522052962173476, 22672099769661513227207785193008,
    7828302516447475547029168391445, 2771927287298160227309880200276,
    1007911333676999750335366384459, 376627347255335434320657959895,
    144654438201289876160879107917, 57088169012952865147585180819, 23133930249387490653364796537,
    9617018698880568119948845265, 4097344534929304821344709142, 1787562490389118193619462016,
    797998033954983344010450979, 364289988633581325796687460],
  [232964961057690943013816401993383487, 457065394056275285746854905146788602,
    196461810194044141281756322648725302, 70754760213948898983930915722276150,
    23804630008158621092820180368219234, 7793765380908633904407204086156339,
    2534845264294686347483751668351857, 828863323635868615617053248922844,
    274551744693068859726365898851595, 92584495944811544894672907015594,
    31892713075319460395750269994500, 11248430360512141068931349926947,
    4068371326341232845595532377859, 1510409526788910461221812674637,
    575830687827158475258838692918, 225415913879663528489774239704, 90562352649515089220918217964,
    37312057533502341138777978622, 15751054973755675008522373785, 6807191990246648291296754642,
    3009622359379400994576590882, 1360414777425714927196124965],
  [845719942079555658540592209748313082, 1726691488657039968377007419443423608,
    752986606057184189935667945715745214, 274980022482548554872831275442344526,
    93620875688703409837224522636132976, 30943343317359227984713944363506775,
    10134099253018749629854759419504576, 3328699845669339697935983327106407,
    1105089309110730466650341571112929, 372744353880095974683438703807996,
    128196875886518983348476871656248, 45070757902144480319957440515212,
    16226725480140445400229481813761, 5989500713402492735720817878381,
    2268021092470673389298806074003, 881169006309880299071023622068,
    351155819992084026041221050317, 143451684183210965354188068219, 60026506003922438827143317290,
    25708236310154172920926403177, 11261272049334323122559097299, 5042238863891394630726820183],
  [3024921488880392834038742543939878844, 6418787925225083360705831928800552978,
    2838479058983725612397877543787635966, 1050824653977681537570350639024291816,
    362059296820105193305345325737486332, 120837208085026134317000920926798953,
    39868870535360503433583291709035917, 13162605084353170491952536811373239,
    4382710671823542844610020146301831, 1479693491457196302291477399872595,
    508479767626271942353183155293811, 178331817427578392938209361042075,
    63956505535327331595004152612971, 23487008180824878274381636794201,
    8839276447469404158149095731172, 3410363812535860800582880727344,
    1348777122634378845583947502541, 546571057415518299751488550779,
    226798246717330245309151661651, 96296107984098949788927077137, 41808003997020236695706472646,
    18549500254422111683723913543],
  [10663957440737489042963026996614552970, 23490032407206688043434108335185002388,
    10528710680607290873709679846152347712, 3950396249431690856861350461608302876,
    1377409996015580391651109490207091040, 464305284515988043719129531984774305,
    154392502602976859198947195829086803, 51260970213754094504724190962107812,
    17129324460312744658197664311651302, 5792711594707083130439994571141698,
    1990341293160244799369500642852777, 696835889055974133366377669880629,
    249121517213429778519356636732280, 91081634516760023539362823413916,
    34090043855263217408534897667194, 13068771281634039502219709268866,
    5132130580798004301357484615627, 2063974047802519030342594474705,
    849635778354846661302403000948, 357774489059101379840995059501, 154012923074454753524375158410,
    67736734418480099907138192278],
  [37067876915952530167368712733270737797, 84661991800974104823210432124729279441,
    38445733578205432667436367493604880013, 14615784604751990001036526141774345447,
    5157020575021000640240729373483484662, 1756020816813957831107802437375542680,
    588694695212943682106694130027277377, 196658428179835215223421337969537116,
    65988813362024647927636436409173428, 22366782682551499180522804869746790,
    7689289848878970528186999922192699, 2689277354957538294105445155061076,
    959042442228680402777798744988134, 349318988928566966404366024630866,
    130106765501653590322142178475514, 49588683981845818130718407826255,
    19346238914552030715599972962564, 7725131518070665561707134695479,
    3156107316731339552813899434391, 1318570551568586124926720577874,
    562999162234047428796191439678, 245541024504670510794141524812],
  [127087769625448625860633526064761504595, 300636460681010086515073779381691726995,
    138257368181540508108489211398107032000, 53242309495628841101584855863985647178,
    19008899115703173619403374485632762913, 6539277414621790981670152890828792771,
    2210819701894983127502065721538182114, 743400451106070132301484725878637174,
    250619447421632684850620596696896598, 85192122814998061900056067614098163,
    29322239638246589305257535943316306, 10251310308109467038393154464544639,
    3649141495296641065095938027742590, 1325018716828137788474120185420165,
    491417861367141869686175081730177, 186320873558432491655837679219266,
    72253084328183359414565387586918, 28659886767904505722410955280337,
    11625778314301539256175928202544, 4820775268318703973815569365664,
    2042377851243422082395384020378, 883597109254201589132602206347]
]

/-- Check columns `d = 1..21` of row transition `prev → cur` at dimension `i`. -/
def checkEnvCols (i d p0 : ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | p1 :: ps, c1 :: cs =>
      cdiv ((i + 127 - d) * p1 + 2 * d * max p1 p0) (i + 2 + d) ≤ c1 ∧
      checkEnvCols i (d + 1) p1 ps cs
  | _, _ => False

/-- Check all row transitions `i = 1..46` of `envTable`, including the `d = 21` tail dominator. -/
def checkEnvRows : ℕ → List ℕ → List (List ℕ) → Prop
  | _, _, [] => True
  | prevI, prev, cur :: rest =>
      let i := prevI + 1
      i ≤ 46 ∧
      prev.length = 22 ∧
      cur.length = 22 ∧
      (match prev, cur with
       | p0 :: ps, c0 :: cs =>
           (if i < 20 then checkRatioProdLE 128 3 c0 i 1 1
            else checkRatioProdLE 127 1 c0 (i + 1) (wNat i + 279000) (wNat i * wNat i)) ∧
           checkEnvCols i 1 p0 ps cs ∧
           2 * (i + 2) * max (prev.getD 21 0) (prev.getD 20 0) ≤
             (125 + 2 * (i + 2)) * prev.getD 21 0 ∧
           cur.getD 21 0 ≤ cur.getD 20 0
       | _, _ => False) ∧
      checkEnvRows i cur rest

private lemma getLastD_ne_nil_irrel {α : Type*} :
    ∀ (ys : List α) (d₁ d₂ : α), ys ≠ [] → ys.getLastD d₁ = ys.getLastD d₂
  | [], _, _, h => (h rfl).elim
  | [_], _, _, _ => rfl
  | _ :: y :: ys', d₁, d₂, _ => getLastD_ne_nil_irrel (y :: ys') d₁ d₂ (by simp)

private lemma getLastD_append_of_ne_nil {α : Type*} :
    ∀ (xs ys : List α) (d : α), ys ≠ [] → (xs ++ ys).getLastD d = ys.getLastD d
  | [], _, _, _ => rfl
  | x :: xs', ys, d, hys => by
    have hne : xs' ++ ys ≠ [] := by intro h; exact hys (List.append_eq_nil_iff.mp h).2
    have h1 : (x :: (xs' ++ ys)).getLastD d = (xs' ++ ys).getLastD x := by
      cases hxs : xs' ++ ys with | nil => exact (hne hxs).elim | cons _ _ => rfl
    rw [List.cons_append, h1, getLastD_append_of_ne_nil xs' ys x hys]
    exact getLastD_ne_nil_irrel ys x d hys

private lemma checkEnvRows_append :
    ∀ (xs ys : List (List ℕ)) (prevI : ℕ) (prev : List ℕ),
      checkEnvRows prevI prev xs → checkEnvRows (prevI + xs.length) (xs.getLastD prev) ys →
      checkEnvRows prevI prev (xs ++ ys) := by
  intro xs; induction xs with
  | nil => intro ys prevI prev _ hys; simpa using hys
  | cons x xs' ih =>
    intro ys prevI prev hxs hys
    cases prev with
    | nil => simp [checkEnvRows] at hxs
    | cons p0 ps =>
      cases x with
      | nil => simp [checkEnvRows] at hxs
      | cons c0 cs =>
        rw [List.cons_append, checkEnvRows.eq_2]
        obtain ⟨hi, hplen, hclen, hstep, hrest⟩ := hxs
        refine ⟨hi, hplen, hclen, hstep, ih ys (prevI + 1) (c0 :: cs) hrest ?_⟩
        have h1 : prevI + ((c0 :: cs) :: xs').length = prevI + 1 + xs'.length := by simp; omega
        have h2 : ((c0 :: cs) :: xs').getLastD (p0 :: ps) = xs'.getLastD (c0 :: cs) := by
          cases xs' <;> simp [List.getLastD]
        rwa [h1, h2] at hys

private lemma envTable_valid_1 :
    checkEnvRows 0 (envTable.headD []) (envTable.tail.take 16) := by
  dsimp only [envTable, List.headD_cons, List.tail_cons, List.take]
  repeat' (first
    | exact True.intro
    | (rw [checkEnvRows.eq_2]; refine ⟨by norm_num, rfl, rfl,
        ⟨by simp only [checkRatioProdLE, wNat]; norm_num,
         by simp only [checkEnvCols, cdiv]; norm_num,
         by simp only [List.getD]; norm_num, by simp only [List.getD]; norm_num⟩, ?_⟩))

private lemma envTable_valid_2 :
    checkEnvRows 16 (envTable.getD 16 []) ((envTable.tail.drop 16).take 15) := by
  simp only [envTable, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.tail_cons, List.take, List.drop]
  repeat' (first
    | exact True.intro
    | (rw [checkEnvRows.eq_2]; refine ⟨by norm_num, rfl, rfl,
        ⟨by simp only [checkRatioProdLE, wNat]; norm_num,
         by simp only [checkEnvCols, cdiv]; norm_num,
         by simp only [List.getD]; norm_num, by simp only [List.getD]; norm_num⟩, ?_⟩))

private lemma envTable_valid_3 :
    checkEnvRows 31 (envTable.getD 31 []) (envTable.tail.drop 31) := by
  simp only [envTable, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.tail_cons, List.drop]
  repeat' (first
    | exact True.intro
    | (rw [checkEnvRows.eq_2]; refine ⟨by norm_num, rfl, rfl,
        ⟨by simp only [checkRatioProdLE, wNat]; norm_num,
         by simp only [checkEnvCols, cdiv]; norm_num,
         by simp only [List.getD]; norm_num, by simp only [List.getD]; norm_num⟩, ?_⟩))

theorem envTable_valid : checkEnvRows 0 (envTable.headD []) envTable.tail := by
  have h12 := checkEnvRows_append (envTable.tail.take 16) ((envTable.tail.drop 16).take 15) 0
    (envTable.headD []) envTable_valid_1 (by
      rw [show 0 + (envTable.tail.take 16).length = 16 by rfl,
        show (envTable.tail.take 16).getLastD (envTable.headD []) = envTable.getD 16 [] by rfl]
      exact envTable_valid_2)
  have h123 := checkEnvRows_append _ (envTable.tail.drop 31) 0 (envTable.headD []) h12 (by
    rw [show 0 + (envTable.tail.take 16 ++ (envTable.tail.drop 16).take 15).length = 31 by rfl,
      getLastD_append_of_ne_nil _ _ _ (by decide),
      show ((envTable.tail.drop 16).take 15).getLastD (envTable.headD []) =
        envTable.getD 31 [] by rfl]
    exact envTable_valid_3)
  have heq : envTable.tail.take 16 ++ (envTable.tail.drop 16).take 15 ++ envTable.tail.drop 31 =
      envTable.tail := by
    rw [List.append_assoc, show envTable.tail.drop 31 = (envTable.tail.drop 16).drop 15 by
        rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  rwa [heq] at h123

private lemma env_tail_step_anti_mono {i d : ℕ} {oc pc : ℚ}
    (hd : 21 ≤ d) (hd_ub : d ≤ i + 127) (_hoc : 0 ≤ oc) (_hpc : oc ≤ pc)
    (hdom : 2 * ((i : ℚ) + 2) * pc ≤ (125 + 2 * ((i : ℚ) + 2)) * oc) :
    (((i + 127 - d : ℕ) : ℚ) * oc + ((2 * d : ℕ) : ℚ) * pc) / ((i + 2 + d : ℕ) : ℚ) ≤
      (((i + 127 - 21 : ℕ) : ℚ) * oc + (42 : ℚ) * pc) / ((i + 23 : ℕ) : ℚ) := by
  have hd1 : (0 : ℚ) < ((i + 2 + d : ℕ) : ℚ) := by positivity
  have hd2 : (0 : ℚ) < ((i + 23 : ℕ) : ℚ) := by positivity
  by_cases h127 : d ≤ i + 127
  · rw [div_le_div_iff₀ hd1 hd2]
    have hsub1 : ((i + 127 - d : ℕ) : ℚ) = (i : ℚ) + 127 - (d : ℚ) := by
      rw [Nat.cast_sub h127]; push_cast; ring
    have hsub2 : ((i + 127 - 21 : ℕ) : ℚ) = (i : ℚ) + 106 := by
      rw [Nat.cast_sub (by omega : 21 ≤ i + 127)]; push_cast; ring
    rw [hsub1, hsub2]; push_cast
    have hdiff : ((i : ℚ) + 106) * oc + 42 * pc * 1 - 0 = ((i : ℚ) + 106) * oc + 42 * pc := by ring
    have hid : (((i : ℚ) + 106) * oc + 42 * pc) * ((i : ℚ) + 2 + (d : ℚ)) -
        (((i : ℚ) + 127 - (d : ℚ)) * oc + 2 * (d : ℚ) * pc) * ((i : ℚ) + 23) =
        ((d : ℚ) - 21) * ((125 + 2 * ((i : ℚ) + 2)) * oc - 2 * ((i : ℚ) + 2) * pc) := by ring
    have hnn : 0 ≤ ((d : ℚ) - 21) *
        ((125 + 2 * ((i : ℚ) + 2)) * oc - 2 * ((i : ℚ) + 2) * pc) :=
      mul_nonneg (by
        have hdq : (21 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        linarith) (by linarith)
    linarith
  · -- Impossible for d ≤ 127, and even for d > i + 127: 0 + 2*d*pc / (i+2+d) < 2*pc,
    -- wait: env0 uses Nat subtraction (i + 127 - d = 0), so handle d ≤ i + 127!
    exfalso; exact h127 hd_ub

private lemma cdiv_le_of_mul_le {a b c : ℕ} (hb : 0 < b) (h : cdiv a b ≤ c) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  have hmul : a ≤ c * b := by
    unfold cdiv at h
    have h1 := Nat.mul_le_mul_right b h
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hml := Nat.mod_lt (a + b - 1) hb
    have hmc : b * ((a + b - 1) / b) = (a + b - 1) / b * b := mul_comm _ _
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast hmul

private lemma checkEnvCols_sound :
    ∀ (ps cs : List ℕ) (i d p0 : ℕ) (f : ℕ → ℚ),
      checkEnvCols i d p0 ps cs →
      (∀ k, k < ps.length → f (d + k) ≤ (ps.getD k 0 : ℚ)) →
      f (d - 1) ≤ (p0 : ℚ) →
      1 ≤ d →
      d + ps.length ≤ i + 128 →
      ∀ k, k < cs.length →
        (((i + 127 - (d + k) : ℕ) : ℚ) * f (d + k) +
          ((2 * (d + k) : ℕ) : ℚ) * max (f (d + k)) (f (d + k - 1))) /
          ((i + 2 + (d + k) : ℕ) : ℚ) ≤ (cs.getD k 0 : ℚ) := by
  intro ps
  induction ps with
  | nil =>
    intro cs _ _ _ _ h _ _ _ _ k hk
    cases cs with
    | nil => simp at hk
    | cons _ _ => simp [checkEnvCols] at h
  | cons p1 ps' ih =>
    intro cs i d p0 f h hps hp0 hd hbd k hk
    cases cs with
    | nil => simp [checkEnvCols] at h
    | cons c1 cs' =>
      obtain ⟨hc, hrest⟩ := h
      cases k with
      | zero =>
        simp only [List.getD_cons_zero, add_zero]
        have hf1 : f d ≤ (p1 : ℚ) := by simpa using hps 0 (by simp)
        have hmx : max (f d) (f (d - 1)) ≤ ((max p1 p0 : ℕ) : ℚ) := by
          rw [Nat.cast_max]
          exact max_le (hf1.trans (le_max_left _ _)) (hp0.trans (le_max_right _ _))
        have hnum : ((i + 127 - d : ℕ) : ℚ) * f d +
            ((2 * d : ℕ) : ℚ) * max (f d) (f (d - 1)) ≤
            (((i + 127 - d) * p1 + 2 * d * max p1 p0 : ℕ) : ℚ) := by
          have hm1 : ((i + 127 - d : ℕ) : ℚ) * f d ≤ ((i + 127 - d : ℕ) : ℚ) * (p1 : ℚ) :=
            mul_le_mul_of_nonneg_left hf1 (Nat.cast_nonneg _)
          have hm2 : ((2 * d : ℕ) : ℚ) * max (f d) (f (d - 1)) ≤
              ((2 * d : ℕ) : ℚ) * ((max p1 p0 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hmx (Nat.cast_nonneg _)
          have hadd := add_le_add hm1 hm2
          simpa [Nat.cast_add, Nat.cast_mul] using hadd
        have hden : (0 : ℚ) < ((i + 2 + d : ℕ) : ℚ) := by positivity
        exact (div_le_div_of_nonneg_right hnum hden.le).trans (cdiv_le_of_mul_le (by omega) hc)
      | succ k' =>
        have hih := ih cs' i (d + 1) p1 f hrest
          (fun j hj => by
            have := hps (j + 1) (by simp; omega)
            simpa [show d + (j + 1) = d + 1 + j by omega] using this)
          (by simpa using hps 0 (by simp))
          (by omega) (by simp at hbd; omega) k' (by simp at hk; omega)
        simpa [List.getD_cons_succ, show d + (k' + 1) = d + 1 + k' by omega] using hih

private lemma checkEnvRows_sound :
    ∀ (rows : List (List ℕ)) (prevI : ℕ) (prev : List ℕ),
      prev.length = 22 →
      (∀ d, d ≤ 127 → env0 prevI d ≤ (prev.getD (min d 21) 0 : ℚ)) →
      checkEnvRows prevI prev rows →
      ∀ r, rows.getLast? = some r →
        ∀ d, d ≤ 127 →
          env0 (prevI + rows.length) d ≤ (r.getD (min d 21) 0 : ℚ) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ _ _ r hr; simp at hr
  | cons cur rest ih =>
    intro prevI prev hplen hprev hchk r hr d hd
    obtain ⟨hi46, _, hclen, hstep, hrest⟩ := hchk
    cases prev with
    | nil => simp at hplen
    | cons p0 ps =>
      cases cur with
      | nil => simp at hclen
      | cons c0 cs =>
        obtain ⟨hc0, hcols, hdom, h21_20⟩ := hstep
        have hcur : ∀ j, j ≤ 127 →
            env0 (prevI + 1) j ≤ ((c0 :: cs).getD (min j 21) 0 : ℚ) := by
          intro j hj
          cases j with
          | zero =>
            simp only [Nat.zero_min, List.getD_cons_zero]
            unfold env0
            by_cases h20 : prevI + 1 < 20
            · rw [ite_eq_left h20, basicQ_eq_prod]
              rw [ite_eq_left h20] at hc0
              simpa using
                checkRatioProdLE_sound'' 128 3 c0 (by omega) (prevI + 1) 1 1 Nat.one_pos hc0
            · rw [ite_eq_right h20]
              rw [ite_eq_right h20] at hc0
              unfold fullQ; dsimp only
              have hw_eq := columns_eq_wNat (prevI + 1)
              have hch125 : 36 * Nat.choose (127 + (prevI + 1) - (prevI + 1 + 2)) 2 = 279000 := by
                rw [show 127 + (prevI + 1) - (prevI + 1 + 2) = 125 by omega, Nat.choose_two_right]
              have hw_pos : 0 < wNat (prevI + 1) := by unfold wNat; omega
              have hww_pos : (0 : ℚ) < ((wNat (prevI + 1) * wNat (prevI + 1) : ℕ) : ℚ) := by
                exact_mod_cast Nat.mul_pos hw_pos hw_pos
              rw [show prevI + 1 + 2 - 1 = prevI + 1 + 1 by omega, hw_eq, hch125, Nat.cast_mul,
                div_le_iff₀ hww_pos]
              have hch : (Nat.choose (127 + (prevI + 1)) (prevI + 1 + 1) : ℚ) =
                  ∏ k ∈ Finset.range (prevI + 1 + 1),
                    (((127 + k : ℕ) : ℚ) / ((1 + k : ℕ) : ℚ)) := by
                have := choose_add_eq_prod 126 (prevI + 1 + 1)
                rwa [show 126 + (prevI + 1 + 1) = 127 + (prevI + 1) by omega] at this
              rw [hch, mul_comm]
              exact checkRatioProdLE_sound'' 127 1 c0 (by omega) (prevI + 1 + 1)
                (wNat (prevI + 1) + 279000) (wNat (prevI + 1) * wNat (prevI + 1))
                (Nat.mul_pos hw_pos hw_pos) hc0
          | succ j' =>
            by_cases h21 : j' + 1 ≤ 21
            · rw [Nat.min_eq_left h21]
              have hcol_bnd := checkEnvCols_sound ps cs (prevI + 1) 1 p0 (env0 prevI) hcols
                (fun k hk => by
                  have h := hprev (1 + k) (by simp only [List.length_cons] at hplen; omega)
                  simp only [List.length_cons] at hplen
                  rw [Nat.min_eq_left (by omega : 1 + k ≤ 21)] at h
                  simpa [show 1 + k = k + 1 by omega, List.getD_cons_succ] using h)
                (by simpa using hprev 0 (by omega))
                (by omega) (by simp at hplen; omega) j' (by simp at hclen; omega)
              have hres : env0 (prevI + 1) (j' + 1) ≤ ((c0 :: cs).getD (j' + 1) 0 : ℚ) := by
                unfold env0
                simpa [List.getD_cons_succ, show 1 + j' = j' + 1 by omega] using hcol_bnd
              exact hres
            · rw [Nat.min_eq_right (by omega : 21 ≤ j' + 1)]
              have hp21 : env0 prevI (j' + 1) ≤ ((p0 :: ps).getD 21 0 : ℚ) := by
                simpa [Nat.min_eq_right (by omega : 21 ≤ j' + 1)] using
                  hprev (j' + 1) (by omega)
              have hp20 : max (env0 prevI (j' + 1)) (env0 prevI j') ≤
                  ((max ((p0 :: ps).getD 21 0) ((p0 :: ps).getD 20 0) : ℕ) : ℚ) := by
                rw [Nat.cast_max]
                refine max_le (hp21.trans (le_max_left _ _)) ?_
                have := hprev j' (by omega)
                by_cases h20 : j' ≤ 20
                · rw [Nat.min_eq_left (by omega)] at this
                  exact this.trans (by
                    have : j' = 20 := by omega
                    subst this; exact le_max_right _ _)
                · rw [Nat.min_eq_right (by omega : 21 ≤ j')] at this
                  exact this.trans (le_max_left _ _)
              have hden_pos : (0 : ℚ) < ((prevI + 1 + 2 + (j' + 1) : ℕ) : ℚ) := by positivity
              have hstep1 : env0 (prevI + 1) (j' + 1) ≤
                  (((prevI + 1 + 127 - (j' + 1) : ℕ) : ℚ) * ((p0 :: ps).getD 21 0 : ℚ) +
                    ((2 * (j' + 1) : ℕ) : ℚ) *
                      ((max ((p0 :: ps).getD 21 0) ((p0 :: ps).getD 20 0) : ℕ) : ℚ)) /
                  ((prevI + 1 + 2 + (j' + 1) : ℕ) : ℚ) := by
                unfold env0
                refine div_le_div_of_nonneg_right ?_ hden_pos.le
                exact add_le_add (mul_le_mul_of_nonneg_left hp21 (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left hp20 (Nat.cast_nonneg _))
              have hdomQ : 2 * (((prevI + 1 : ℕ) : ℚ) + 2) *
                  ((max ((p0 :: ps).getD 21 0) ((p0 :: ps).getD 20 0) : ℕ) : ℚ) ≤
                  (125 + 2 * (((prevI + 1 : ℕ) : ℚ) + 2)) * ((p0 :: ps).getD 21 0 : ℚ) := by
                exact_mod_cast hdom
              have hstep2 := env_tail_step_anti_mono (i := prevI + 1) (d := j' + 1) (by omega)
                (by omega) (Nat.cast_nonneg _) (by exact_mod_cast le_max_left _ _) hdomQ
              have hstep3 : (((prevI + 1 + 127 - 21 : ℕ) : ℚ) * ((p0 :: ps).getD 21 0 : ℚ) +
                    (42 : ℚ) * ((max ((p0 :: ps).getD 21 0) ((p0 :: ps).getD 20 0) : ℕ) : ℚ)) /
                  ((prevI + 1 + 23 : ℕ) : ℚ) ≤ ((c0 :: cs).getD 21 0 : ℚ) := by
                have h21_cdiv : cdiv ((prevI + 1 + 127 - 21) * (p0 :: ps).getD 21 0 +
                    42 * max ((p0 :: ps).getD 21 0) ((p0 :: ps).getD 20 0))
                    (prevI + 1 + 23) ≤ (c0 :: cs).getD 21 0 := by
                  have hget : ∀ (xs ys : List ℕ) (i0 d0 q0 : ℕ),
                      checkEnvCols i0 d0 q0 xs ys →
                      ∀ k, k < xs.length → k < ys.length →
                        cdiv ((i0 + 127 - (d0 + k)) * xs.getD k 0 +
                          2 * (d0 + k) * max (xs.getD k 0)
                            (if k = 0 then q0 else xs.getD (k - 1) 0))
                          (i0 + 2 + (d0 + k)) ≤ ys.getD k 0 := by
                    intro xs
                    induction xs with
                    | nil => intro ys _ _ _ _ k hk; simp at hk
                    | cons x xs' ihx =>
                      intro ys i0 d0 q0 hxc k hkx hky
                      cases ys with
                      | nil => simp at hky
                      | cons y ys' =>
                        obtain ⟨hxy, hxr⟩ := hxc
                        cases k with
                        | zero => simpa using hxy
                        | succ k' =>
                          have := ihx ys' i0 (d0 + 1) x hxr k' (by simp at hkx; omega)
                            (by simp at hky; omega)
                          cases k' with
                          | zero => simpa [show d0 + 1 = d0 + 1 by rfl] using this
                          | succ k'' =>
                            simpa [List.getD_cons_succ,
                              show d0 + (k'' + 2) = d0 + 1 + (k'' + 1) by omega]
                              using this
                  have := hget ps cs (prevI + 1) 1 p0 hcols 20 (by simp at hplen; omega)
                    (by simp at hclen; omega)
                  simpa [List.getD_cons_succ] using this
                have hcd := cdiv_le_of_mul_le (by omega) h21_cdiv
                simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcd
              exact hstep1.trans (hstep2.trans hstep3)
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hr
          subst hr; simpa using hcur d hd
        | cons r2 rs2 =>
          rw [List.getLast?_cons_cons] at hr
          have hlen_eq : prevI + ((c0 :: cs) :: r2 :: rs2).length =
              prevI + 1 + (r2 :: rs2).length := by simp; omega
          rw [hlen_eq]
          exact ih (prevI + 1) (c0 :: cs) hclen hcur hrest r hr d hd

/-- Exact `env0 46 d ≤ BLS_COUPLED_CAP + 1` for ALL `3 ≤ d ≤ 127` (covers `d = 3..82`). -/
theorem env0_46_ge_3_le_cap {d : ℕ} (hd3 : 3 ≤ d) (hd127 : d ≤ 127) :
    env0 46 d ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
  have hlast : ∃ r, envTable.tail.getLast? = some r ∧
      ∀ j, 3 ≤ j → j ≤ 21 → r.getD j 0 ≤ BLS_COUPLED_CAP + 1 := by
    refine ⟨envTable.getD 46 [], by decide, ?_⟩
    intro j hj1 hj2
    interval_cases j <;> (unfold BLS_COUPLED_CAP; norm_num [envTable, List.getD])
  obtain ⟨r, hr, hrb⟩ := hlast
  have hlen : envTable.tail.length = 46 := by decide
  have hres := checkEnvRows_sound envTable.tail 0 (envTable.headD [])
    (by decide) (by
      intro j _
      have hj : min j 21 ≤ 21 := Nat.min_le_right j 21
      have h1 : (envTable.headD []).getD (min j 21) 0 = 1 := by
        set k := min j 21
        interval_cases k <;> decide
      rw [show env0 0 j = 1 by rfl, h1]; norm_num)
    envTable_valid r hr d hd127
  have hmin_ge : 3 ≤ min d 21 := by omega
  have hmin_le : min d 21 ≤ 21 := Nat.min_le_right d 21
  have hcap_r : (r.getD (min d 21) 0 : ℚ) ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
    exact_mod_cast hrb (min d 21) hmin_ge hmin_le
  simpa [hlen] using hres.trans hcap_r

private lemma coupled0_le_env0 {i : ℕ} (hi : i ≤ 46) (d : ℕ) : coupled0 i d ≤ env0 i d := by
  induction i generalizing d with
  | zero => simp [coupled0, env0]
  | succ i' ih =>
    cases d with
    | zero =>
      unfold coupled0 env0 polyQ
      by_cases h20 : i' + 1 < 20
      · simp [ite_eq_left h20]
      · rw [ite_eq_right h20, ite_eq_right h20]
        refine (min_le_left _ _).trans ?_
        by_cases h45 : i' + 1 ≤ 45
        · exact fullExactQ_le_fullQ (by omega) h45
        · have heq46 : i' + 1 = 46 := by omega
          rw [heq46]
          unfold fullExactQ fullQ
          have hle : 46 + 2 + 0 ≤ 127 + 46 := by omega
          rw [dite_eq_left hle]
          have hsup : (Finset.Icc (46 + 2 + 0) (127 + 46)).sup' (Finset.nonempty_Icc.mpr hle)
              (fun x => ((columns (127 + 46) (46 + 2) (46 + 2) *
                (x - (46 + 2) - 0 + 1) : ℕ) : ℚ) / (columns (127 + 46) (46 + 2) x : ℚ)) ≤ 1 := by
            refine Finset.sup'_le _ _ fun x hx => ?_
            rw [Finset.mem_Icc] at hx
            have hlin := columns_linear_lower_bound_46_50 (i := 46) (by omega) (by omega)
              (by omega) hx.2
            have hw_pos : 0 < columns (127 + 46) (46 + 2) (46 + 2) := by
              rw [columns_eq_wNat]; unfold wNat; omega
            have hpos_x : 0 < columns (127 + 46) (46 + 2) x :=
              lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hw_pos) hlin
            rw [div_le_iff₀ (by exact_mod_cast hpos_x), one_mul]
            exact_mod_cast (by simpa [Nat.sub_zero, mul_comm] using hlin)
          have hbn : (0 : ℚ) ≤
              ((Nat.choose (127 + 46) (46 + 2 - 1) *
                (columns (127 + 46) (46 + 2) (46 + 2) +
                  36 * Nat.choose (127 + 46 - (46 + 2)) 2) : ℕ) : ℚ) /
              ((columns (127 + 46) (46 + 2) (46 + 2) *
                columns (127 + 46) (46 + 2) (46 + 2) : ℕ) : ℚ) :=
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hsup hbn
            _ = _ := mul_one _
    | succ d' =>
      unfold coupled0 env0
      have hoc := ih (by omega) (d' + 1)
      have hpc : max (coupled0 i' (d' + 1)) (coupled0 i' d') ≤
          max (env0 i' (d' + 1)) (env0 i' d') := max_le_max hoc (ih (by omega) d')
      have hr : (((i' + 1 + 127 - (d' + 1) : ℕ) : ℚ) * coupled0 i' (d' + 1) +
            ((2 * (d' + 1) : ℕ) : ℚ) * max (coupled0 i' (d' + 1)) (coupled0 i' d')) /
          ((i' + 1 + 2 + (d' + 1) : ℕ) : ℚ) ≤
          (((i' + 1 + 127 - (d' + 1) : ℕ) : ℚ) * env0 i' (d' + 1) +
            ((2 * (d' + 1) : ℕ) : ℚ) * max (env0 i' (d' + 1)) (env0 i' d')) /
          ((i' + 1 + 2 + (d' + 1) : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hoc (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hpc (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)
      split_ifs
      · exact (min_le_left _ _).trans hr
      · exact hr

end EnvTable

section Headline

/-- Complete `s = 0, i = 46` bound: `coupled0 46 d ≤ BLS_COUPLED_CAP + 1` for ALL `d ≤ 127`
(in particular ALL `0 ≤ d ≤ 82`). -/
theorem coupled_46_0_le_cap {d : ℕ} (hd : d ≤ 127) :
    coupled0 46 d ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
  by_cases h0 : d = 0
  · subst h0
    unfold coupled0 polyQ
    rw [ite_eq_right (by omega : ¬(46 : ℕ) < 20)]
    exact (min_le_left _ _).trans full_46_173_le_cap
  by_cases h1 : d = 1
  · subst h1
    unfold coupled0
    exact (min_le_right _ _).trans direct_46_1_le_cap
  by_cases h2 : d = 2
  · subst h2
    unfold coupled0
    exact (min_le_right _ _).trans direct_46_2_le_cap
  exact (coupled0_le_env0 (by omega) d).trans (env0_46_ge_3_le_cap (by omega) hd)

/-- Combined `coupled-half-fibres.md` `q ≥ 78 ∧ q + z ≥ 82` cap:
`max (famPair 45).2 (coupled0 46 d) ≤ BLS_COUPLED_CAP + 1 < B_BLS` for ALL `d ≤ 127`,
with `1000 * (BLS_COUPLED_CAP + 1) < (1000 - 2 * 82) * B_BLS`. -/
theorem bls_q78_qz82_summary {d : ℕ} (hd : d ≤ 127) :
    max (famPair 45).2 (coupled0 46 d) ≤ (BLS_COUPLED_CAP + 1 : ℚ) ∧
    BLS_COUPLED_CAP + 1 < B_BLS ∧
    1000 * (BLS_COUPLED_CAP + 1) < (1000 - 2 * 82) * B_BLS := by
  refine ⟨max_le ?_ (coupled_46_0_le_cap hd), bls_cap_margin.1, bls_cap_margin.2⟩
  have h45 := famPair_45_le.2
  have hlt : (104641070123269020984722412748969591795 : ℚ) ≤ (BLS_COUPLED_CAP + 1 : ℚ) := by
    unfold BLS_COUPLED_CAP; norm_num
  exact h45.trans hlt

end Headline

end ProximityGap.CoupledDirect
