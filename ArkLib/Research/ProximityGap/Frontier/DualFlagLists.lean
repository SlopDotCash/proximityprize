/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# DualFlagLists

Standalone parameter and incidence-algebra checks from `dual-flag-lists.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DualFlagLists

/-- Half-rate degree `D = 2^29 - 1`, `N = 2^30 - D`, `A = 549320000`, `g = A - D`. -/
def D : ℕ := 2 ^ 29 - 1
def N : ℕ := 2 ^ 30 - D
def A : ℕ := 549320000
def g : ℕ := A - D

/-- Exact values of `N` and `g`, and the line population floor `N / g = 43`. -/
theorem parameter_identities :
    N = 536870913 ∧ g = 12449089 ∧ N / g = 43 := by
  decide

/-- The lifted flag polynomial space dimension `(d + 1) * (e + 1) * (d + e + 2) / 2` equals
the ambient monomial count minus the kernel multiple count. -/
theorem flag_space_dimension (d e : ℕ) :
    (d + 2) * (d + 1) / 2 * ((e + 2) * (e + 1) / 2)
      - (d + 1) * d / 2 * ((e + 1) * e / 2)
    = (d + 1) * (e + 1) * (d + e + 2) / 2 := by
  have hd2 : 2 ∣ (d + 2) * (d + 1) := Nat.even_mul_pred_self (d + 2) |>.two_dvd
  have he2 : 2 ∣ (e + 2) * (e + 1) := Nat.even_mul_pred_self (e + 2) |>.two_dvd
  have hd1 : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
  have he1 : 2 ∣ (e + 1) * e := Nat.even_mul_pred_self (e + 1) |>.two_dvd
  have hdim : 2 ∣ (d + 1) * (e + 1) * (d + e + 2) := by
    have hpar : Even ((d + 1) * (e + 1) * (d + e + 2)) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(2 * k + 1) * (2 * m + 1) * (k + m + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (m + 1) * (2 * k + 2 * m + 3), by ring⟩
      · exact ⟨(k + 1) * (e + 1) * (2 * k + e + 3), by ring⟩
    exact hpar.two_dvd
  have h4a : 4 * ((d + 2) * (d + 1) / 2 * ((e + 2) * (e + 1) / 2))
      = (d + 2) * (d + 1) * ((e + 2) * (e + 1)) := by
    calc 4 * ((d + 2) * (d + 1) / 2 * ((e + 2) * (e + 1) / 2))
        = (2 * ((d + 2) * (d + 1) / 2)) * (2 * ((e + 2) * (e + 1) / 2)) := by ring
      _ = (d + 2) * (d + 1) * ((e + 2) * (e + 1)) := by
          rw [Nat.mul_div_cancel' hd2, Nat.mul_div_cancel' he2]
  have h4b : 4 * ((d + 1) * d / 2 * ((e + 1) * e / 2))
      = (d + 1) * d * ((e + 1) * e) := by
    calc 4 * ((d + 1) * d / 2 * ((e + 1) * e / 2))
        = (2 * ((d + 1) * d / 2)) * (2 * ((e + 1) * e / 2)) := by ring
      _ = (d + 1) * d * ((e + 1) * e) := by
          rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' he1]
  have h4c : 4 * ((d + 1) * (e + 1) * (d + e + 2) / 2)
      = 2 * ((d + 1) * (e + 1) * (d + e + 2)) := by
    calc 4 * ((d + 1) * (e + 1) * (d + e + 2) / 2)
        = 2 * (2 * ((d + 1) * (e + 1) * (d + e + 2) / 2)) := by ring
      _ = 2 * ((d + 1) * (e + 1) * (d + e + 2)) := by rw [Nat.mul_div_cancel' hdim]
  have hmul : 4 * ((d + 2) * (d + 1) / 2 * ((e + 2) * (e + 1) / 2)
      - (d + 1) * d / 2 * ((e + 1) * e / 2))
      = 4 * ((d + 1) * (e + 1) * (d + e + 2) / 2) := by
    rw [Nat.mul_sub_left_distrib, h4a, h4b, h4c]
    have hle : (d + 1) * d * ((e + 1) * e) ≤ (d + 2) * (d + 1) * ((e + 2) * (e + 1)) := by
      apply Nat.mul_le_mul <;> nlinarith
    zify [hle]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hmul

/-- Incidence ratio `I(E) = (N + E) / (g + E)` decreases strictly whenever `g < N`. -/
theorem incidence_ratio_antitone (n0 g0 e1 e2 : ℚ)
    (hg : 0 < g0) (hgn : g0 < n0) (he1 : 0 ≤ e1) (h12 : e1 < e2) :
    (n0 + e2) / (g0 + e2) < (n0 + e1) / (g0 + e1) := by
  have hd1 : 0 < g0 + e1 := by linarith
  have hd2 : 0 < g0 + e2 := by linarith
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

/-- Affine cost endpoint check at `b = 0`: `d * (e + 1) / e <= 2 * (d - 1)` when `d >= 5`
and `e >= 2`. -/
theorem line_cost_at_zero (d e : ℚ) (hd : 5 ≤ d) (he : 2 ≤ e) :
    d * (e + 1) / e ≤ 2 * (d - 1) := by
  have hepos : 0 < e := by linarith
  rw [div_le_iff₀ hepos]
  nlinarith

/-- Affine cost endpoint check at `b = e`: `d / e + e * s <= 2 * (d - 1)` under the stated
upper bound `s <= (d * (2 * e - 1) - 2 * e) / e ^ 2`. -/
theorem line_cost_at_e (d e s : ℚ) (he : 0 < e)
    (hs : s ≤ (d * (2 * e - 1) - 2 * e) / e ^ 2) :
    d / e + e * s ≤ 2 * (d - 1) := by
  have hs' : e ^ 2 * s ≤ d * (2 * e - 1) - 2 * e := by
    rwa [le_div_iff₀ (sq_pos_of_pos he), mul_comm] at hs
  have hmul : e * (d / e + e * s) ≤ e * (2 * (d - 1)) := by
    have : e * (d / e) = d := mul_div_cancel₀ d (ne_of_gt he)
    nlinarith
  exact le_of_mul_le_mul_left hmul he

end ArkLib.Research.ProximityGap.Frontier.DualFlagLists
