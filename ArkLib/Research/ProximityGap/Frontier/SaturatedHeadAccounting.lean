/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra

/-! # Accounting for two and three rich heads

See [the written proof](../../../../docs/research/proximity-gap/saturated-all-dimensions.md).
The inputs describe populations assigned disjointly, with one outside label per
pair. No assumptions about the number of outsiders beyond one are needed.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SaturatedHeadAccounting

variable {n d t e a b c x y z : ℕ}

/-- Population a, core size x. Every label needs at least one fresh hit. -/
def Occupancy (n t a x : ℕ) : Prop :=
  a * max 1 (t - x) + x ≤ n

/-- Geometry of a pair with at least one selected point outside both heads.
Here h counts common core sites and u counts sites outside the union.
For constant direction there is at most one exceptional scalar shared across
both heads. Otherwise, when h = d - 1, each label has at most one fresh
hit on the opposite core. Only the second head needs that latter estimate. -/
def Pair (n d t a b x y : ℕ) : Prop :=
  ∃ h u : ℕ, x + y + u = n + h ∧ h ≤ d ∧ t ≤ u + 2 * d ∧
    (d ≤ h → a + b ≤ 2 * u + 1) ∧
    (d ≤ h + 1 → (b - 1) * (t - y) ≤ u ∨ h < d ∧ b * (t - y - 1) ≤ u)

theorem population_le (hn : n = e + t) (ha : Occupancy n t a x) :
    a ≤ e + 1 := by
  unfold Occupancy at ha
  by_cases h : a = 0
  · omega
  have h₁ : a - 1 ≤ (a - 1) * max 1 (t - x) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h₂ := Nat.succ_mul (a - 1) (max 1 (t - x))
  rw [show (a - 1).succ = a by omega] at h₂
  omega

theorem core_leak (hn : n = e + t) (ha : Occupancy n t a x)
    {r : ℕ} (hr : e < (a - 1) * (r + 1)) : t ≤ x + r := by
  unfold Occupancy at ha
  by_contra! h
  have hp : 0 < a := by
    by_contra! h'
    rw [show a - 1 = 0 by omega, Nat.zero_mul] at hr
    omega
  have h₁ := Nat.mul_le_mul_left (a - 1) (show r + 1 ≤ max 1 (t - x) by omega)
  have h₂ := Nat.succ_mul (a - 1) (max 1 (t - x))
  rw [show (a - 1).succ = a by omega] at h₂
  omega

/-- A head strictly above the half threshold forces its partner strictly below.
The equality case for the second head is where the degree-one direction matters. -/
theorem partner_lt (hn : n = e + t) (hd : 1 ≤ d) (he : 4 ≤ e)
    (hm : n + 3 * d + 2 ≤ 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y)
    (hab : Pair n d t a b x y) (hl : e + 2 < 2 * a) :
    2 * b < e + 2 := by
  by_contra! hl'
  have hx : t ≤ x + 1 := core_leak hn ha (by omega)
  have hy : t ≤ y + 2 := core_leak hn hb (by omega)
  obtain ⟨h, u, hu, hh, hout, hs, hnear⟩ := hab
  by_cases hy' : t ≤ y + 1
  · have := hs (by omega)
    omega
  have hb' : 2 * b = e + 2 := by
    by_contra h'
    have : t ≤ y + 1 := core_leak hn hb (by omega)
    omega
  rcases hnear (by omega) with h₁ | h₂
  · rw [show t - y = 2 by omega] at h₁
    omega
  · obtain ⟨_, h₂⟩ := h₂
    rw [show t - y - 1 = 1 by omega, Nat.mul_one] at h₂
    omega

/-- With exactly two rich heads an overrun supplies the required outsider
by the ordinary population caps applied to the *whole* heads. -/
theorem outsider (hn : n = e + t) (ha : Occupancy n t a x)
    (hb : Occupancy n t b y) {total : ℕ} (hover : 2 * (e + 1) < total) :
    a + b < total := by
  have h₁ := population_le hn ha
  have h₂ := population_le hn hb
  omega

theorem two_heads (hn : n = e + t) (hd : 1 ≤ d) (he : 4 ≤ e)
    (hm : n + 3 * d + 2 ≤ 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y)
    (hab : Pair n d t a b x y) {r : ℕ} (hr : 2 * r ≤ e + 1) :
    a + b + r ≤ 2 * (e + 1) := by
  have h₁ := population_le hn ha
  have h₂ := population_le hn hb
  by_contra! hover
  have h₃ := partner_lt hn hd he hm ha hb hab (by omega)
  omega

/-- Three rich heads account for at most twice the ordinary one-head cap.
The Pair assumptions may come from any three witnesses, one off each pair. -/
theorem three_heads (hn : n = e + t) (hd : 1 ≤ d) (he : 4 ≤ e)
    (hm : n + 3 * d + 2 ≤ 3 * t)
    (ha : Occupancy n t a x) (hb : Occupancy n t b y) (hc : Occupancy n t c z)
    (hab : Pair n d t a b x y) (hac : Pair n d t a c x z)
    (hbc : Pair n d t b c y z) (hca : Pair n d t c a z x) :
    a + b + c ≤ 2 * (e + 1) := by
  have h₁ := population_le hn ha
  have h₂ := population_le hn hb
  have h₃ := population_le hn hc
  by_cases hl : e + 2 < 2 * a
  · have h₄ := partner_lt hn hd he hm ha hb hab hl
    have h₅ := partner_lt hn hd he hm ha hc hac hl
    omega
  by_cases hl' : e + 2 < 2 * b
  · have h₆ := partner_lt hn hd he hm hb hc hbc hl'
    omega
  by_cases hl'' : e + 2 < 2 * c
  · have h₇ := partner_lt hn hd he hm hc ha hca hl''
    omega
  omega

#print axioms two_heads
#print axioms three_heads

end ArkLib.ProximityGap.Frontier.SaturatedHeadAccounting
