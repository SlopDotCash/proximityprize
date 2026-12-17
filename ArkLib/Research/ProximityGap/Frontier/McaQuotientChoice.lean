/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quotient choices and the rotation test

Counting inequalities in mca-quotient-choice.md. The two lattice
certificates and the polynomial reduction are separate inputs.
-/

set_option autoImplicit false

namespace ProximityGap.McaQuotientChoice

open Finset

/-- Number of eligible masks before phase and fibre exclusions. -/
def masks : ℕ := 45676856203697653225156028504558348032

/-- Maximum number of labels per regular group. -/
def pool : ℕ := 90140802657788561460829600967711568 + 109

def bls : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem shift_room :
    masks*(3419*pool+1613+pool*(3419+2773))+3419 < bls ∧
    1356*904*masks+1356+904^2 < bls ∧
    5*(1613+2773*masks)+9*1613*masks < bls ∧
    1710*(pool-109) - (pool-109)/2 - 3419*21 > bls/2^128 := by decide

/-- An entire missing ordinary fibre cannot be replaced at exceptional sites. -/
theorem whole_fibres {r e : ℕ} (he : e ≤ 2*2452+2448+2773)
    (h : 553650579 ≤ (2^22-1) + r*2^22 + e) (hr : r ≤ 131) : r = 131 := by
  omega

/-- Count ordered pairs in all ordinary fibres using the rotation bound. -/
theorem rotations {ι : Type*} (s : Finset ι) (f : ι → ℤ) {S d r : ℤ}
    (hs : ∑ i ∈ s, f i = S)
    (h : ∑ i ∈ s, f i ^ 2 ≤ d*S+8388608*r) :
    S^2 ≤ (s.card : ℤ)*(d*S+8388608*r) := by
  have hi := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  rw [hs] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- A run of length L has L+6 padded windows. The per-distance pair
bounds give a total of at most 42r pair incidences across all windows. -/
theorem seven {ι : Type*} (s : Finset ι) (f : ι → ℕ) {h r : ℕ}
    (hc : s.card ≤ 8385836 + 3420*6)
    (hp : ∑ i ∈ s, f i * (f i - 1) / 2 ≤ 42*r)
    (hs : 7*h ≤ ∑ i ∈ s, f i) : h ≤ (8385836+3420*6)/7 + 6*r := by
  have hf : ∀ i ∈ s, f i ≤ 1 + f i * (f i - 1) / 2 := by
    intro i _
    by_cases h : 2 ≤ f i
    · have := Nat.mul_le_mul_right (f i - 1) h
      omega
    · omega
  have ht := Finset.sum_le_sum hf
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at ht
  omega

/-- Tangent line to the quadratic collision inequality at the lower
endpoint of the possible hit count. -/
theorem exclude {S F d r t : ℤ} (ht : t ≤ S) (hs : F*d ≤ 2*t)
    (gap : F*(d*t + 8388608*r) < t^2) (h : S^2 ≤ F*(d*S + 8388608*r)) :
    False := by
  have hx := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ S+t-F*d by linarith)
  linarith only [gap,h,hx]

/-- Under the rotation and window hypotheses a competing rational
function has degree at least 196608. F is the number of remaining
ordinary fibres and r is the rational degree. -/
theorem degree_floor {S F d r h : ℤ}
    (fibres : (F = 125 ∧ 16779668 ≤ S+h) ∨ (F = 126 ∧ 16779668+r ≤ S+h))
    (hcap : S ≤ F*r) (hrot : S^2 ≤ F*(d*S+8388608*r))
    (small : d ≤ 8 → h ≤ (8385836+3420*6)/7+6*r+2773)
    (medium : 16 ≤ d → h ≤ 534413)
    (large : 32768 ≤ d → h ≤ 10381)
    (period : d ≤ 8 ∨ 16 ≤ d ∧ d ≤ 16384 ∨ d = 32768 ∨ 65536 ≤ d ∧ 65536 ∣ r) :
    196608 ≤ r := by
  by_contra! bad
  rcases period with h₁ | ⟨h₁,h₂⟩ | hd' | ⟨hd, hdiv⟩
  · have hw := small h₁
    rcases fibres with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · exact exclude (t := 14396345) (by omega) (by omega) (by omega) hrot
    · exact exclude (t := 14592952) (by omega) (by omega) (by omega) hrot
  · have hw := medium h₁
    rcases fibres with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;>
      exact exclude (t := 16245255) (by omega) (by omega) (by omega) hrot
  · have hw := large hd'.ge
    rcases fibres with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;>
      exact exclude (t := 16769287) (by omega) (by omega) (by omega) hrot
  · have hw := large (by omega)
    rcases fibres with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;> omega

#print axioms shift_room
#print axioms whole_fibres
#print axioms rotations
#print axioms seven
#print axioms exclude
#print axioms degree_floor

end ProximityGap.McaQuotientChoice
