/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Basic

/-! # Pricing an active factor by a sequence of interpolation orders

See [the half-rate allocation](../../../../docs/research/proximity-gap/mca-half-layers.md).
The resultant alternative and the local charge for a divisor are inputs.
The arithmetic proof permits empty ranges and termination when the value
degree is larger than the next value cap.
-/

set_option autoImplicit false

namespace ProximityGap.McaHalfLayers

/-- An affine upper bound on a scaled count, with a positive denominator
required only when the bound is actually used. -/
structure Estimate where
  scale : ℕ
  slope : ℕ
  offset : ℕ

/-- The two degree caps of an interpolation equation. -/
structure Board where
  plane : ℕ
  value : ℕ

/-- An affine inequality valid at both endpoints holds at every integer between them. -/
theorem endpoints {p q a c l m h : ℕ} (hl : l ≤ m) (hh : m ≤ h)
    (left : p*l+q ≤ a*l+c) (right : p*h+q ≤ a*h+c) : p*m+q ≤ a*m+c := by
  rcases le_total p a with hp | hp
  · have ht := Nat.mul_le_mul_right (m-l) hp
    rw [Nat.mul_sub, Nat.mul_sub] at ht
    have hleft := Nat.mul_le_mul_left p hl
    have := Nat.mul_le_mul_left a hl
    omega
  · have ht := Nat.mul_le_mul_right (h-m) hp
    rw [Nat.mul_sub, Nat.mul_sub] at ht
    have hleft := Nat.mul_le_mul_left p hh
    have := Nat.mul_le_mul_left a hh
    omega

/-- Once the resultant fits, its price continues to fit for all larger
plane degrees. -/
theorem affordable {B : Board} {a c b l m : ℕ} (hs : B.value ≤ a) (hl : l ≤ m)
    (fit : B.value*l + B.plane*b ≤ a*l+c*b) :
    B.value*m+B.plane*b ≤ a*m+c*b := by
  have ht := Nat.mul_le_mul_right (m-l) hs
  rw [Nat.mul_sub,Nat.mul_sub] at ht
  have hleft := Nat.mul_le_mul_left B.value hl
  have := Nat.mul_le_mul_left a hl
  omega

/-- All estimates allowed on this range are tested at its two endpoints. -/
def Tested (tests : Board → ℕ → ℕ → Estimate → Prop)
    (a c b : ℕ) (B : Board) (l h : ℕ) : Prop :=
  ∀ w, tests B l h w →
    w.slope*l+w.offset ≤ w.scale*(a*l+c*b) ∧
    w.slope*h+w.offset ≤ w.scale*(a*h+c*b)

/-- Start with a known divisor. Every later order must have its resultant
affordable at the switch, with no test needed below an immediate switch. -/
inductive Schedule (valid : Board → Prop) (tests : Board → ℕ → ℕ → Estimate → Prop)
    (a c b S : ℕ) : Board → ℕ → Prop where
  | stop {B l} (small : B.value < b) : Schedule valid tests a c b S B l
  | last {B l} (done : Tested tests a c b B l S) : Schedule valid tests a c b S B l
  | switch {B B' : Board} {l cut : ℕ}
      (ordered : l ≤ cut) (within : cut ≤ S+1)
      (first : l < cut → Tested tests a c b B l (cut-1))
      (hvalid : valid B') (slope : B'.value ≤ a)
      (fit : B'.value*cut+B'.plane*b ≤ a*cut+c*b)
      (tail : Schedule valid tests a c b S B' cut) :
      Schedule valid tests a c b S B l

/-- A tested interval suffices as soon as one of its estimates applies. -/
theorem tested_price {tests : Board → ℕ → ℕ → Estimate → Prop}
    {B : Board} {a c b m l h n : ℕ}
    (hl : l ≤ m) (hh : m ≤ h) (ht : Tested tests a c b B l h)
    (actual : ∃ w, tests B l h w ∧ 0 < w.scale ∧ w.scale*n ≤ w.slope*m+w.offset) :
    n ≤ a*m+c*b := by
  obtain ⟨w, hw, hp, hn⟩ := actual
  obtain ⟨h₁, h₂⟩ := ht w hw
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h₁ h₂
  apply Nat.le_of_mul_le_mul_left _ hp
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.le_trans hn (endpoints hl hh h₁ h₂)

/-- The same assigned labels are used at each order. The proper resultant
bounds their number, while divisibility supplies a test on the relevant range. -/
theorem price {valid divides : Board → Prop} {tests : Board → ℕ → ℕ → Estimate → Prop}
    {a c b S m n : ℕ} {B : Board} {l : ℕ}
    (schedule : Schedule valid tests a c b S B l)
    (resultant : ∀ Q, valid Q → n ≤ Q.value*m+Q.plane*b ∨ divides Q)
    (degree : ∀ Q, divides Q → b ≤ Q.value)
    (bound : ∀ Q, divides Q → ∀ i j : ℕ, i ≤ m → m ≤ j → j ≤ S →
      ∃ w, tests Q i j w ∧ 0 < w.scale ∧ w.scale*n ≤ w.slope*m+w.offset)
    (start : divides B) (hl : l ≤ m) (hm : m ≤ S) :
    n ≤ a*m+c*b := by
  induction schedule with
  | stop small => exact False.elim ((Nat.not_lt_of_ge (degree _ start)) small)
  | last done => exact tested_price hl hm done (bound _ start _ _ hl hm le_rfl)
  | @switch B Q l cut ordered within first hvalid slope fit tail ih =>
    by_cases hc : m < cut
    · have hu : m ≤ cut-1 := by omega
      exact tested_price hl hu (first (by omega)) (bound _ start _ _ hl hu (by omega))
    · have hu : cut ≤ m := by omega
      rcases resultant Q hvalid with hres | hdiv
      · exact Nat.le_trans hres (affordable slope hu fit)
      · exact ih hdiv hu

#print axioms endpoints
#print axioms affordable
#print axioms tested_price
#print axioms price

end ProximityGap.McaHalfLayers
