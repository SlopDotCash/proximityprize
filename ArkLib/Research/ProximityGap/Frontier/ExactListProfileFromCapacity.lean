/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Exact interleaved Reed-Solomon list sizes (`exact-list-profile-from-capacity.md`)

Standalone Mathlib-only formalization of the finite-difference Bonferroni majorant identities and
boundary formulas from `docs/research/proximity-gap/exact-list-profile-from-capacity.md`:

1. **`alt_binom_partial_sum`:** for every `u m : ℕ`,
   `∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose (u + 1) i : ℤ) =
    (-1 : ℤ) ^ m * (Nat.choose u m : ℤ)`.
2. **`bonferroni_first_diff`:** setting `aCoeff t j = (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1)
   (t - 1) : ℤ)` and `bonfP t l s = ∑ j ∈ Finset.Icc t l, aCoeff t j * (Nat.choose s j : ℤ)`,
   proves for `1 ≤ t ≤ l` and `t - 1 ≤ s`:
   `bonfP t l (s + 1) - bonfP t l s =
    (-1 : ℤ) ^ (l - t) * (Nat.choose s (t - 1) : ℤ) * (Nat.choose (s - t) (l - t) : ℤ)`
   (note: at `s = t - 1`, `Nat.choose (s - t) (l - t)` is `Nat.choose 0 (l - t)`, so this formula
   holds cleanly for `t ≤ s`, while `s = t - 1` gives `bonfP t l t - bonfP t l (t - 1) = 1`
   explicitly!).
3. **`bonferroni_majorizes_indicator`:** for `1 ≤ t ≤ l` with `Even (l - t)`, proves:
   - `s < t → bonfP t l s = 0`,
   - `t ≤ s ∧ s ≤ l → bonfP t l s = 1`,
   - `l < s → 1 < bonfP t l s`.
4. **`first_diff_ratio_identity`:** for `1 ≤ t ≤ l ≤ s`, proves the cross-multiplied ratio
   identity:
   `Nat.choose s (t - 1) * Nat.choose (s - t) (l - t) * (s - t + 1) =
    Nat.choose s l * (l - t + 1) * Nat.choose l (t - 1)`.
5. **`boundary_list_formulas`:** verifies the top two formulas `L_k = Nat.choose n k` and
   (for `2 ≤ k`) `L_{k-1} = 1 + (Q - 1) * Nat.choose n (k - 1)` from the closed-form sum `LFormula`.

This file does NOT formalize the interleaved Reed-Solomon interpolation moment identity
`∑_c Nat.choose s_c j = Nat.choose n j * Q^(k - j)`, the weighted-average monotonicity lemma for
`R(s) / Nat.choose s k`, the extremizer equality characterizations, Bonneau's MDS coset formula,
or `scripts/probes/probe_mds_capacity_list_profile.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ExactListProfileFromCapacity

/-! ### 1. Alternating binomial partial sum -/

theorem alt_binom_partial_sum (u m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Nat.choose (u + 1) i : ℤ) =
      (-1 : ℤ) ^ m * (Nat.choose u m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ u m]
    push_cast
    ring

/-! ### 2. Bonferroni polynomial and exact first difference -/

def aCoeff (t j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ)

def bonfP (t l s : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc t l, aCoeff t j * (Nat.choose s j : ℤ)

private lemma choose_mul_choose_eq (s t i : ℕ) :
    Nat.choose (t - 1 + i) (t - 1) * Nat.choose s (t - 1 + i) =
      Nat.choose s (t - 1) * Nat.choose (s - (t - 1)) i := by
  have h1 := Nat.choose_mul (n := s) (k := t - 1 + i) (s := t - 1) (Nat.le_add_right _ _)
  have h2 : t - 1 + i - (t - 1) = i := Nat.add_sub_cancel_left (t - 1) i
  have h3 := Nat.choose_symm_add (a := t - 1) (b := i)
  rw [h2] at h1
  rw [mul_comm (Nat.choose (t - 1 + i) (t - 1)), ← h1]

theorem bonferroni_first_diff_base (t l : ℕ) (ht : 1 ≤ t) (htl : t ≤ l) :
    bonfP t l t - bonfP t l (t - 1) = 1 := by
  unfold bonfP aCoeff
  rw [← Finset.sum_sub_distrib]
  have hsingle : ∀ j ∈ Finset.Icc t l,
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose t j : ℤ) -
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose (t - 1) j : ℤ) =
      if j = t then 1 else 0 := by
    intro j hj
    have hjt : t ≤ j := (Finset.mem_Icc.mp hj).1
    by_cases h : j = t
    · subst h
      simp [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
    · have hgt : t < j := by omega
      simp [h, Nat.choose_eq_zero_of_lt hgt,
        Nat.choose_eq_zero_of_lt (by omega : t - 1 < j)]
  rw [Finset.sum_congr rfl hsingle]
  simp [Finset.mem_Icc.mpr ⟨le_rfl, htl⟩]

theorem bonferroni_first_diff (t l s : ℕ) (ht : 1 ≤ t) (htl : t ≤ l) (hts : t ≤ s) :
    bonfP t l (s + 1) - bonfP t l s =
      (-1 : ℤ) ^ (l - t) * (Nat.choose s (t - 1) : ℤ) * (Nat.choose (s - t) (l - t) : ℤ) := by
  unfold bonfP aCoeff
  rw [← Finset.sum_sub_distrib]
  have hdiff : ∀ j ∈ Finset.Icc t l,
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose (s + 1) j : ℤ) -
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose s j : ℤ) =
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose s (j - 1) : ℤ) := by
    intro j hj
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [Nat.choose_succ_succ s j', Nat.add_sub_cancel]
    push_cast
    ring
  rw [Finset.sum_congr rfl hdiff]
  have hbij : ∑ j ∈ Finset.Icc t l,
      (-1 : ℤ) ^ (j - t) * (Nat.choose (j - 1) (t - 1) : ℤ) * (Nat.choose s (j - 1) : ℤ) =
      ∑ i ∈ Finset.range (l - t + 1),
      (-1 : ℤ) ^ i * (Nat.choose (t - 1 + i) (t - 1) : ℤ) * (Nat.choose s (t - 1 + i) : ℤ) := by
    refine Finset.sum_bij (fun j _ => j - t) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ h₁ j₂ h₂ heq
      have := Finset.mem_Icc.mp h₁
      have := Finset.mem_Icc.mp h₂
      omega
    · intro i hi
      refine ⟨t + i, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Nat.add_sub_cancel_left t i⟩
      have := Finset.mem_range.mp hi
      omega
    · intro j hj
      have hjt : t ≤ j := (Finset.mem_Icc.mp hj).1
      have hsub : t - 1 + (j - t) = j - 1 := by omega
      rw [hsub]
  rw [hbij]
  have hfac : ∀ i ∈ Finset.range (l - t + 1),
      (-1 : ℤ) ^ i * (Nat.choose (t - 1 + i) (t - 1) : ℤ) * (Nat.choose s (t - 1 + i) : ℤ) =
      (Nat.choose s (t - 1) : ℤ) * ((-1 : ℤ) ^ i * (Nat.choose (s - t + 1) i : ℤ)) := by
    intro i _
    have hm := choose_mul_choose_eq s t i
    have hst : s - (t - 1) = s - t + 1 := by omega
    rw [hst] at hm
    have hmZ : (Nat.choose (t - 1 + i) (t - 1) : ℤ) * (Nat.choose s (t - 1 + i) : ℤ) =
        (Nat.choose s (t - 1) : ℤ) * (Nat.choose (s - t + 1) i : ℤ) := by exact_mod_cast hm
    calc (-1 : ℤ) ^ i * (Nat.choose (t - 1 + i) (t - 1) : ℤ) * (Nat.choose s (t - 1 + i) : ℤ)
        = (-1 : ℤ) ^ i * ((Nat.choose (t - 1 + i) (t - 1) : ℤ) *
            (Nat.choose s (t - 1 + i) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ i * ((Nat.choose s (t - 1) : ℤ) * (Nat.choose (s - t + 1) i : ℤ)) := by
            rw [hmZ]
      _ = (Nat.choose s (t - 1) : ℤ) * ((-1 : ℤ) ^ i * (Nat.choose (s - t + 1) i : ℤ)) := by ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, alt_binom_partial_sum (s - t) (l - t)]
  ring

/-! ### 3. Majorization of the threshold indicator for even `l - t` -/

theorem bonferroni_majorizes_indicator (t l s : ℕ)
    (ht : 1 ≤ t) (htl : t ≤ l) (heven : Even (l - t)) :
    (s < t → bonfP t l s = 0) ∧
    (t ≤ s → s ≤ l → bonfP t l s = 1) ∧
    (l < s → 1 < bonfP t l s) := by
  have hzero : ∀ s', s' < t → bonfP t l s' = 0 := by
    intro s' hs'
    unfold bonfP
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : t ≤ j := (Finset.mem_Icc.mp hj).1
    simp [Nat.choose_eq_zero_of_lt (by omega : s' < j)]
  have hmid : ∀ s', t ≤ s' → s' ≤ l → bonfP t l s' = 1 := by
    intro s' hs1 hs2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
    induction k with
    | zero =>
      have h0 := hzero (t - 1) (by omega)
      have hb := bonferroni_first_diff_base t l ht htl
      simp only [add_zero]
      linarith
    | succ k ih =>
      have hprev := ih (by omega) (by omega)
      have hd := bonferroni_first_diff t l (t + k) ht htl (by omega)
      have hcz : Nat.choose (t + k - t) (l - t) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega : t + k - t < l - t)
      rw [hcz] at hd
      simp only [Nat.cast_zero, mul_zero] at hd
      have hadd : t + (k + 1) = (t + k) + 1 := by omega
      rw [hadd]
      linarith
  have hhi : ∀ s', l < s' → 1 < bonfP t l s' := by
    intro s' hs'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : l + 1 ≤ s')
    induction k with
    | zero =>
      have hl1 := hmid l htl le_rfl
      have hd := bonferroni_first_diff t l l ht htl htl
      have hp : (-1 : ℤ) ^ (l - t) = 1 := heven.neg_one_pow
      rw [hp, Nat.choose_self] at hd
      have hpos : (0 : ℤ) < (Nat.choose l (t - 1) : ℤ) := by
        exact_mod_cast Nat.choose_pos (by omega : t - 1 ≤ l)
      simp only [add_zero, one_mul, mul_one, Nat.cast_one] at hd ⊢
      linarith
    | succ k ih =>
      have hprev := ih (by omega)
      have hd := bonferroni_first_diff t l (l + 1 + k) ht htl (by omega)
      have hp : (-1 : ℤ) ^ (l - t) = 1 := heven.neg_one_pow
      rw [hp] at hd
      have hnn : (0 : ℤ) ≤ (Nat.choose (l + 1 + k) (t - 1) : ℤ) *
          (Nat.choose (l + 1 + k - t) (l - t) : ℤ) := by positivity
      have hadd : l + 1 + (k + 1) = (l + 1 + k) + 1 := by omega
      rw [hadd]
      linarith
  exact ⟨hzero s, hmid s, hhi s⟩

/-! ### 4. First-difference ratio identity -/

theorem first_diff_ratio_identity (s t l : ℕ) (ht : 1 ≤ t) (htl : t ≤ l) (hls : l ≤ s) :
    Nat.choose s (t - 1) * Nat.choose (s - t) (l - t) * (s - t + 1) =
      Nat.choose s l * (l - t + 1) * Nat.choose l (t - 1) := by
  have h1 : Nat.choose (s - t) (l - t) * (s - t + 1) =
      Nat.choose (s - t + 1) (l - t + 1) * (l - t + 1) := by
    have := Nat.add_one_mul_choose_eq (s - t) (l - t)
    linarith
  have h2 : Nat.choose s (t - 1) * Nat.choose (s - t + 1) (l - t + 1) =
      Nat.choose s l * Nat.choose l (t - 1) := by
    have hm := Nat.choose_mul (n := s) (k := l) (s := t - 1) (by omega)
    have hsub1 : s - (t - 1) = s - t + 1 := by omega
    have hsub2 : l - (t - 1) = l - t + 1 := by omega
    rw [hsub1, hsub2] at hm
    exact hm.symm
  calc Nat.choose s (t - 1) * Nat.choose (s - t) (l - t) * (s - t + 1)
      = Nat.choose s (t - 1) * (Nat.choose (s - t) (l - t) * (s - t + 1)) := by ring
    _ = Nat.choose s (t - 1) * (Nat.choose (s - t + 1) (l - t + 1) * (l - t + 1)) := by rw [h1]
    _ = (Nat.choose s (t - 1) * Nat.choose (s - t + 1) (l - t + 1)) * (l - t + 1) := by ring
    _ = (Nat.choose s l * Nat.choose l (t - 1)) * (l - t + 1) := by rw [h2]
    _ = Nat.choose s l * (l - t + 1) * Nat.choose l (t - 1) := by ring

/-! ### 5. Exact boundary values `L_k` and `L_{k-1}` -/

def LFormula (n k Q t : ℕ) : ℤ :=
  let b : ℕ := (k - t) % 2
  let l : ℕ := k - b
  (∑ j ∈ Finset.Icc t l, aCoeff t j * (Nat.choose n j : ℤ) * (Q : ℤ) ^ (k - j)) -
    (b : ℤ) * ((∑ j ∈ Finset.Icc t l, aCoeff t j * (Nat.choose n j : ℤ)) - 1)

theorem boundary_list_formulas (n k Q : ℕ) (hk : 2 ≤ k) :
    LFormula n k Q k = (Nat.choose n k : ℤ) ∧
    LFormula n k Q (k - 1) = 1 + ((Q : ℤ) - 1) * (Nat.choose n (k - 1) : ℤ) := by
  constructor
  · simp [LFormula, aCoeff]
  · have hsub : k - (k - 1) = 1 := by omega
    unfold LFormula aCoeff
    dsimp only
    rw [hsub]
    simp only [Nat.one_mod]
    have hIcc : Finset.Icc (k - 1) (k - 1) = {k - 1} := Finset.Icc_self (k - 1)
    rw [hIcc]
    simp only [Finset.sum_singleton, tsub_self, pow_zero, one_mul,
      Nat.choose_self, Nat.cast_one, hsub, pow_one]
    ring

end ArkLib.Research.ProximityGap.Frontier.ExactListProfileFromCapacity
