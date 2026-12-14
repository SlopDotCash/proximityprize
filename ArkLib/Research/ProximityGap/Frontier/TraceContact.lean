/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceCentre

/-! # Trace penalty in the half-rate grade-57 test

The input is a marked non-trace word, the local contact ceilings, and
the hit and height inequalities. The output is the strict lower bound
on the second moment at either production schedule. This does not prove
the separate interpolation, quotient and population bounds.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceCentre

/-- Third local length bound at six positive slots, with the extra
one-unit loss if the specialized primitive part is not a ninth power. -/
def ceiling (h : ℕ) : ℕ :=
  match h with
  | 0 => 9
  | 1 => 13
  | 2 => 15
  | 3 => 17
  | _ => h + 15

/-- Integer-scaled site inequality. The indicator of a missed trace
contributes 1770 on the left, regardless of the marking frequency. -/
theorem site {p : ℝ} {g b h : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : b ≤ 1) (hg : g + b ≤ ceiling h) :
    3000 * (p * g) + 1770 * (b : ℝ) ≤
      33489 + (-82800) * p + 90000 * p^2 + 7720 * (h : ℝ) := by
  by_cases hz : h = 0
  · subst h
    simp only [ceiling] at hg
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · have u : (g : ℝ) ≤ 9 := by exact_mod_cast (show g ≤ 9 by omega)
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_left u hp, sq_nonneg (300*p-183)]
    · have u : (g : ℝ) ≤ 8 := by exact_mod_cast (show g ≤ 8 by omega)
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_left u hp, sq_nonneg (300*p-178)]
  by_cases ho : h = 1
  · subst h
    simp only [ceiling] at hg
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · have u : (g : ℝ) ≤ 13 := by exact_mod_cast (show g ≤ 13 by omega)
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_left u hp, sq_nonneg (300*p-203)]
    · have u : (g : ℝ) ≤ 12 := by exact_mod_cast (show g ≤ 12 by omega)
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_left u hp, sq_nonneg (300*p-198)]
  have hv : 2 ≤ (h : ℝ) := by exact_mod_cast (show 2 ≤ h by omega)
  have hv' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hcut : ceiling h ≤ 2 * h + 11 := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    rcases k with _ | _ | k <;> simp only [ceiling] <;> omega
  have u : (g : ℝ) ≤ 2 * (h : ℝ) + 11 := by
    exact_mod_cast (show g ≤ 2 * h + 11 by omega)
  nlinarith only [mul_le_mul_of_nonneg_left u hp, sq_nonneg (300*p-213),
    mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hv), hv, hv']

variable {K : Type*} [Field K] [DecidableEq K]

omit [Field K] in
/-- The sum of the local inequalities over an arbitrary grid. -/
theorem sum_sites {S B : Finset K} {p : K → ℝ} {g h : K → ℕ}
    (hB : B ⊆ S) (hp : ∀ a ∈ S, 0 ≤ p a ∧ p a ≤ 1)
    (hg : ∀ a ∈ S, g a + (if a ∈ B then 1 else 0) ≤ ceiling (h a)) :
    3000 * (∑ a ∈ S, p a * g a) + 1770 * (B.card : ℝ) ≤
      33489 * (S.card : ℝ) + (-82800) * (∑ a ∈ S, p a) +
      90000 * (∑ a ∈ S, (p a)^2) + 7720 * (∑ a ∈ S, (h a : ℝ)) := by
  have hf : S.filter (fun a => a ∈ B) = B := by
    ext a
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun ha => hB ha)
  have ht := sum_le_sum (s := S) fun a ha =>
    site (hp a ha).1 (hp a ha).2
      (show (if a ∈ B then 1 else 0 : ℕ) ≤ 1 by split <;> decide) (hg a ha)
  simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_add_distrib,
    ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, hf] at ht
  linarith only [ht]

/-- Grade-57 moment test at both half-rate schedules. All contact and
height assumptions are explicit. The trace penalty follows from the marked
word and specializations, without assuming a lower bound on missing sites. -/
theorem second_moment {S B I : Finset K} {P : K[X][X]} {f : K[X]} {y : K → K}
    {p : K → ℝ} {g h : K → ℕ} {F : ℕ} {E U : ℝ}
    (hn : S.card = 1073741824)
    (hsched : (I.card = 723236450 ∧ U = 4200000) ∨
      (I.card = 723235525 ∧ U = 5000000))
    (hB : B ⊆ S) (hI : I ⊆ S) (hf : f.natDegree ≤ 536870911)
    (h9 : (P.coeff 9).natDegree ≤ F) (h8 : (P.coeff 8).natDegree ≤ 536870911 + F)
    (hne : discrepancy P f ≠ 0) (hhit : ∀ a ∈ I, f.eval a = y a)
    (hs : ∀ a ∈ S, a ∉ B → ∃ c : K, P.map (evalRingHom a) = C c * (X - C (y a))^9)
    (hp : ∀ a ∈ S, 0 ≤ p a ∧ p a ≤ 1)
    (hg : ∀ a ∈ S, g a + (if a ∈ B then 1 else 0) ≤ ceiling (h a))
    (hm : ∑ a ∈ S, p a = (I.card : ℝ))
    (hheight : (∑ a ∈ S, (h a : ℝ)) + F ≤ E) (hE : E ≤ 536870911 + 536000000)
    (htight : 14 * 536870911 + (I.card : ℝ) - 4 - U + E ≤ ∑ a ∈ S, p a * g a) :
    453960 / 1000000 * (S.card : ℝ) < ∑ a ∈ S, (p a)^2 := by
  have hsum := sum_sites hB hp hg
  rw [hm, hn] at hsum
  rw [hn]
  have hmiss : (I.card : ℝ) ≤ 536870911 + (F : ℝ) + B.card := by
    exact_mod_cast (marks_le hI hf h9 h8 hne hhit hs)
  have hF : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  rcases hsched with ⟨ht, hu⟩ | ⟨ht, hu⟩ <;>
    rw [ht] at hmiss hsum htight <;>
    norm_num at hmiss hsum htight ⊢ <;>
    linarith only [hmiss, hsum, htight, hheight, hE, hu, hF]

#print axioms site
#print axioms sum_sites
#print axioms second_moment


end ProximityGap.TraceCentre
