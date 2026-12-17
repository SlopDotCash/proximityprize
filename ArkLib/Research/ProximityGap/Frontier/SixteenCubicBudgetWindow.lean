/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import Mathlib.FieldTheory.Finite.Basic

/-! # Small characteristics on smooth sixteen-site grids

The two-outside-decoder certificate needs a good primitive sixteenth root.
At budgets 16 through 34 the characteristic already exceeds every complete
specialization failure. Through budget 28 there are just three possibilities
below 449, the cutoff used for the seven-error upper bound.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.SixteenCubicBudgetWindow

private abbrev lo := 16 * 2 ^ 128
private abbrev hi := 35 * 2 ^ 128

/-- Candidate for the last exponent before the window. The certificate checks
both endpoints, so no rounding property of the table is assumed. -/
private def before (p : ℕ) : ℕ :=
  if 446 ≤ p then 14 else if 305 ≤ p then 15 else if 218 ≤ p then 16
  else if 162 ≤ p then 17 else if 124 ≤ p then 18 else if 98 ≤ p then 19
  else if 79 ≤ p then 20 else if 64 ≤ p then 21 else if 54 ≤ p then 22
  else if 46 ≤ p then 23 else if 39 ≤ p then 24 else if 34 ≤ p then 25
  else if 30 ≤ p then 26 else if 27 ≤ p then 27 else if 24 ≤ p then 28
  else if 22 ≤ p then 29 else if 20 ≤ p then 30 else if 18 ≤ p then 31
  else if 16 ≤ p then 32
  else #[0, 0, 0, 83, 65, 56, 51, 47, 43, 41, 39, 38, 36, 35, 34, 33][p]?.getD 0

private def divisor (p : ℕ) : ℕ :=
  if p % 3 = 0 then 3 else if p % 5 = 0 then 5 else 11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Check the prime-power window by kernel reduction for all 446 possible bases.
private theorem table : ∀ i : Fin 446,
    let p := i.val + 3
    let m := before p
    let q := p ^ (m + 1)
    let d := divisor p
    p ^ m < lo ∧ hi ≤ p ^ (m + 2) ∧
      (hi ≤ q ∨ ¬16 ∣ q - 1 ∨ (2 ≤ d ∧ d < p ∧ d ∣ p) ∨
       (p = 307 ∨ p = 311 ∨ p = 313) ∨ ((p = 167 ∨ p = 317) ∧ 29 * 2 ^ 128 ≤ q)) := by
  decide

/-- All eligible small bases. The last two can only enter above budget 28. -/
theorem prime_power_cases {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hd : 16 ∣ p ^ e - 1)
    (hl : 16 ≤ p ^ e / 2 ^ 128) (hu : p ^ e / 2 ^ 128 < 35) :
    449 ≤ p ∨ (p = 307 ∨ p = 311 ∨ p = 313) ∨
      ((p = 167 ∨ p = 317) ∧ 29 ≤ p ^ e / 2 ^ 128) := by
  have h₁ : lo ≤ p ^ e := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 128)).mp hl
  have h₂ : p ^ e < hi := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mp hu
  by_cases hbig : 449 ≤ p
  · exact Or.inl hbig
  have h₃ : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    have htwo : p = 2 := by omega
    subst p
    have hdiv := dvd_pow_self 2 he.ne'
    have hpos := Nat.pow_pos (by decide : 0 < 2) (n := e)
    omega
  let i : Fin 446 := ⟨p - 3, by omega⟩
  have hi' : i.val + 3 = p := by dsimp [i]; omega
  have cert := table i
  dsimp only at cert
  rw [hi'] at cert
  obtain ⟨hsmall, hlarge, hs⟩ := cert
  have low : before p < e := by
    by_contra! h
    exact hsmall.not_ge (h₁.trans (Nat.pow_le_pow_right hp.pos h))
  have high : e < before p + 2 := by
    by_contra! h
    exact h₂.not_ge (hlarge.trans (Nat.pow_le_pow_right hp.pos h))
  rw [show before p + 1 = e by omega] at hs
  rcases hs with h | h | h | h | h
  · exact (h₂.not_ge h).elim
  · exact (h hd).elim
  · exact (Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1 hp).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.1, (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 128)).mpr h.2⟩)

/-- Apply the arithmetic certificate to an arbitrary smooth coset, including
extension-field grids whose roots are outside the prime subfield. -/
theorem characteristic {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (hl : 16 ≤ Fintype.card F / 2 ^ 128) (hu : Fintype.card F / 2 ^ 128 < 35) :
    167 ≤ ringChar F ∧ (Fintype.card F / 2 ^ 128 < 29 →
      449 ≤ ringChar F ∨ ringChar F = 307 ∨ ringChar F = 311 ∨ ringChar F = 313) := by
  classical
  obtain ⟨equiv, _⟩ := _root_.ProximityGap.SmoothDomainMcaEquivalence.coset_equiv D
  let H := ReedSolomon.Smooth.H D
  let _ : Fintype H := Fintype.ofEquiv I equiv
  have hd : 16 ∣ Fintype.card F - 1 := by
    rw [← hn, Fintype.card_congr equiv]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using
      Subgroup.card_subgroup_dvd_card H
  obtain ⟨e, hp, hq⟩ := FiniteField.card F (ringChar F)
  rw [hq] at hd hl hu ⊢
  rcases prime_power_cases hp e.pos hd hl hu with h | h | h <;> omega

#print axioms prime_power_cases
#print axioms characteristic

end ArkLib.ProximityGap.Frontier.SixteenCubicBudgetWindow
