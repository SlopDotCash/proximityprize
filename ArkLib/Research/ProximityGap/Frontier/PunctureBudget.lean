/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An explicit loss for transfer from punctured lists to line MCA -/

set_option autoImplicit false
namespace ProximityGap.Puncture

/-- A strict integer criterion for more than B evaluation labels on a
single external point. The term (R*u)^2 accounts for hits on T. -/
def room (n q m d u R B : ℕ) : Prop :=
  m * (R*m + R*(R-1)*d + 2*B*(q-n)) < (R*u)^2 + m*(2*R*(q-n))

/-- Extra list members sufficient to find a point with more than B images. -/
def extra (B : ℕ) := (B + (2^101-1)) / 2^101

theorem extra_eq_one {q : ℕ} (hlo : 2^128 ≤ q) (hhi : q ≤ 2^229) :
    extra (q/2^128) = 1 := by
  unfold extra
  omega

private theorem budget_slack {B a q : ℕ} (hB : 1 ≤ B) (hb : B < 2^128)
    (hc : B * 2^128 ≤ q) (ha : a = extra B) :
    2^30 * (4*(B+a) + (B+a)^2) + 8 * 2^30 * a <
    4 * (B+a)^2 + 8 * a * q := by
  unfold extra at ha
  have h₁ : 1 ≤ a := by omega
  have h₂ : a ≤ B := by omega
  have h₃ : a ≤ 2^27 := by omega
  have h₄ : B ≤ 2^101 * a := by omega
  have h₅ : B ≤ a*B := Nat.le_mul_of_pos_left B h₁
  have h₆ : a ≤ a*B := Nat.le_mul_of_pos_right a hB
  have he : 2^30 * (4*(B+a) + (B+a)^2) + 8 * 2^30 * a ≤
      2^30 * B^2 + 19 * 2^30 * (a*B) := by
    linarith only [h₅,h₆,Nat.mul_le_mul_left a h₂]
  apply lt_of_le_of_lt he
  by_cases small : B ≤ 2^100
  · have hh : a = 1 := by omega
    rw [hh]
    linarith only [Nat.mul_le_mul_left B small, hc, hB, Nat.zero_le (B^2)]
  · have hl : 19 * 2^30 * a < 4 * B := by omega
    have hu := Nat.mul_lt_mul_of_pos_right hl hB
    have hbb := Nat.mul_le_mul_left B h₄
    have hq := Nat.mul_le_mul_left a hc
    linarith only [hu,hbb,hq,Nat.zero_le (a*B),Nat.zero_le (a*a)]

/-- The loss is at most ceiling(B / 2^101) on domains of size at most 2^30.
This needs one more agreement than the maximum source polynomial degree. -/
theorem room_extra {n q m d u : ℕ} (hn : n ≤ 2^30) (hm : 0 < m) (hmn : m ≤ n)
    (hu : d < u) (hlo : 2^128 ≤ q) (hhi : q < 2^256) :
    let B := q/2^128
    room n q m d u (B + extra B) B := by
  intro B
  let a := extra B
  let R := B+a
  have hB : 1 ≤ B := by omega
  have hb : B < 2^128 := by omega
  have hs := budget_slack hB hb (Nat.div_mul_le_self q (2^128)) (show a = extra B from rfl)
  have hq : n ≤ q := by omega
  have hcost : m*(4*R + R^2) < 4*R^2 + 8*a*(q-n) := by
    have he := Nat.mul_le_mul_right (4*R + R^2) (hmn.trans hn)
    have hh := Nat.mul_le_mul_right a hn
    have hsub := congrArg (fun z => a*z) (Nat.sub_add_cancel hq)
    dsimp only [R] at *
    linarith only [he,hh,hsub,hs]
  have ham : 4*m*d + 4*m ≤ m^2 + 4*u^2 := by
    linarith only [Nat.mul_le_mul_left m (show d+1 ≤ u from hu), two_mul_le_add_sq m (2*u)]
  have hdiag := Nat.mul_le_mul_left (R^2) ham
  have hs' := Nat.mul_lt_mul_of_pos_left hcost hm
  have htop : m*(R*(R-1)*d) ≤ m*(R*R*d) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  change m * (R*m + R*(R-1)*d + 2*B*(q-n)) < (R*u)^2 + m*(2*R*(q-n))
  dsimp only [R] at *
  linarith only [hdiag,hs',htop]

theorem room_exact {n q m d u : ℕ} (hn : n ≤ 2^30) (hm : 0 < m) (hmn : m ≤ n)
    (hu : d < u) (hlo : 2^128 ≤ q) (hhi : q ≤ 2^229) :
    room n q m d u (q/2^128 + 1) (q/2^128) := by
  simpa only [extra_eq_one hlo hhi] using room_extra hn hm hmn hu hlo
    (hhi.trans_lt (by decide : 2^229 < 2^256))

/-- Scalar projection can keep all chosen elements distinct even after adding the loss. -/
theorem project_extra {q : ℕ} (hlo : 2^128 ≤ q) (hhi : q < 2^256) :
    let B := q/2^128
    (B + extra B).choose 2 ≤ q := by
  intro B
  let a := extra B
  have hB : 1 ≤ B := by omega
  have hb : B < 2^128 := by omega
  have ha : a ≤ 2^27 := by dsimp only [a,extra]; omega
  have hsq : (B+a)*(B+a) ≤ 2*q := by
    have hp : B * 2^128 ≤ q := Nat.div_mul_le_self _ _
    have h₁ := Nat.mul_le_mul_left B hb.le
    have h₂ := Nat.mul_le_mul_left B ha
    have h₃ := Nat.mul_le_mul ha ha
    linarith only [h₁,h₂,h₃,hB,hp]
  rw [Nat.choose_two_right]
  have h := (Nat.mul_le_mul_left (B+a) (Nat.sub_le (B+a) 1)).trans hsq
  change (B+a)*(B+a-1)/2 ≤ q
  omega

#print axioms project_extra

#print axioms room_extra
#print axioms room_exact

end ProximityGap.Puncture
