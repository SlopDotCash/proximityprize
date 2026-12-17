/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PoleCollisionBudget
import Mathlib.Tactic.Linarith

/-! # Quarter-rate evaluation at a point outside the grid

The [anchor argument](../../../../docs/research/proximity-gap/quarter-interval.md)
provides a large common product class. This module only uses the size of
that class and the maximum of 64 coincidences per distinct pair.
-/

set_option autoImplicit false
namespace ProximityGap.QuarterLabelInterval
open Finset

def M : ℕ := 183949763710312581288511557076813258547

theorem admissible {q b : ℕ} (hb : b = q / 2^128)
    (hu : q < (M-17)*2^128) : b + 18 ≤ M := by
  have h : b < M - 17 := by
    rw [hb]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hu
  omega

theorem budget {q b t : ℕ} (hb : b = q / 2^128) (ht : t + 256 = q)
    (hl : 2^255 ≤ q) (hu : q < (M-17)*2^128) :
    (b+18).choose 2 * 64 < t * ((b+18)-b) := by
  have h1 := admissible hb hu
  have h2 : 2^127 ≤ b := by
    rw [hb]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact le_trans (show (2:ℕ)^127 * 2^128 ≤ 2^255 by decide) hl
  have h3 : b * 2^128 ≤ q := by rw [hb]; exact Nat.div_mul_le_self _ _
  have h4 : (b+18).choose 2 * 64 ≤ (b+18)*(b+17)*32 := by
    rw [Nat.choose_two_right]
    have aux := Nat.div_mul_le_self ((b+18)*(b+17)) 2
    rw [show b+18-1 = b+17 by omega]
    nlinarith
  apply h4.trans_lt
  have h5 := Nat.mul_le_mul_right (b+17) h1
  rw [show (b+18)-b = 18 by omega]
  unfold M at h5
  omega

/-- Some evaluation distinguishes more labels than the entire budget. -/
theorem many {A B I : Type*} [LinearOrder A] [DecidableEq B]
    (S : Finset A) (T : Finset I) (f : I → A → B) {q : ℕ}
    (hs : M ≤ S.card) (ht : T.card + 256 = q)
    (hl : 2^255 ≤ q) (hu : q < (M-17)*2^128)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ 64) :
    ∃ i ∈ T, q / 2^128 < (S.image (f i)).card := by
  obtain ⟨U, hsub, hcard⟩ := exists_subset_card_eq ((admissible rfl hu).trans hs)
  by_contra! bad
  have h := PoleCollisionBudget.count U T f
    (fun x hx y hy hne => hpair x (hsub hx) y (hsub hy) hne)
    (fun i hi => (card_le_card (image_mono (f i) hsub)).trans (bad i hi))
  rw [hcard] at h
  exact (budget rfl ht hl hu).not_ge h

#print axioms admissible
#print axioms budget
#print axioms many
end ProximityGap.QuarterLabelInterval
