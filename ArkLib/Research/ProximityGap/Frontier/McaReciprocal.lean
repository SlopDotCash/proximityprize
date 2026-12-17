/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic

/-! # The two complementary locator spaces

The statements here verify the arithmetic of the two projections, the
improved Pascal bound and the cutoff for the half-rate BLS parameters.
The geometric argument supplying the dimensions and the existence of
a splitting site for incompatible progressions are external.
-/

set_option autoImplicit false
namespace ProximityGap.McaReciprocal
open Nat

/-- Maximal binomial count when the two projective dimensions are `r,s`. -/
def cap (r s : ℕ) := (r+s).choose r

/-- The discount for incompatible systems. The arguments are one less
than the two projective dimensions, so minimal pencils start at zero. -/
def reduced (a b : ℕ) := cap (a+1) (b+1) - cap a b

theorem branch (a b : ℕ) :
    cap (a+1) (b+1) = cap a (b+1) + cap (a+1) b := by
  unfold cap
  rw [show a+1+(b+1) = (a+1+b)+1 by omega, choose_succ_succ',
    show a+1+b = a+(b+1) by omega]

theorem swap (a b : ℕ) : cap a b = cap b a := by
  unfold cap
  rw [choose_symm_add, Nat.add_comm]

private theorem grow (a b : ℕ) : cap a b ≤ cap a (b+1) :=
  choose_le_choose _ (by omega)

/-- Even an ordinary binomial estimate suffices when a second
dimension is lost on either side of a cut. -/
theorem smaller (a b : ℕ) :
    cap a (b+1) ≤ reduced a b ∧ cap (a+1) b ≤ reduced a b := by
  have h := grow a b
  have k := grow b a
  rw [swap b a, swap b (a+1)] at k
  unfold reduced
  rw [branch]
  omega

/-- The two discounts add to the required discount at the parent. -/
theorem split (a b : ℕ) :
    reduced (a+1) (b+1) = reduced a (b+1) + reduced (a+1) b := by
  have h := (grow a (b+1)).trans (smaller a (b+1)).1
  have k := (grow b (a+1))
  rw [swap b (a+1), swap b (a+1+1)] at k
  have j := k.trans (smaller (a+1) b).2
  unfold reduced at *
  rw [branch (a+1) (b+1), branch a b]
  omega

theorem pencil (b : ℕ) : reduced 0 b = b+1 := by
  simp [reduced, cap, choose_one_right]

/-- The two projected products bound the total original dimension.
Neither projected product is required to have full rank. -/
theorem outside {u v a b : ℕ}
    (cross : a + (v-b) ≤ 64) (opp : b + (u-a) ≤ 64) :
    u+v ≤ 128 := by omega

/-- A valuation level of period 256 spends at least 127 dimensions
on odd monomials. Two different multipliers then detect both parts. -/
theorem odd {u v e w : ℕ} (big : 128 ≤ w) (small : w ≤ 129)
    (even : 127+e ≤ w) (left : u ≤ 2*e) (right : v ≤ 2*e)
    (prod : w ≤ u*v) : False := by
  have hu : u ≤ 4 := by omega
  have hv : v ≤ 4 := by omega
  have := Nat.mul_le_mul hu hv
  omega

/-- The primitive Fourier directions already fill the rank budget
when a valuation level has period at least 256. -/
theorem period {l z w : ℕ} (hz : 508*z ≤ 29*l)
    (small : l = 128 → 508*z ≤ 7*l)
    (dyadic : l = 128 ∨ 256 ≤ l) (rank : 1+l ≤ w+z) :
    128 ≤ w := by omega

private theorem increasing {n i j : ℕ} (hi : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (choose_le_succ_of_lt_half_left (by omega))

def budget : ℕ := 154095187621958656428822154526901524485

theorem room {r n : ℕ} (h : n ≤ 130) : n.choose r < budget := by
  apply lt_of_le_of_lt ((choose_le_choose r h).trans (choose_le_middle r 130))
  simp only [budget, choose_eq_descFactorial_div_factorial]
  decide

/-- A five-coordinate lift can only exceed the budget in this window. -/
theorem window {u v M : ℕ} (pos : 0 < v) (size : u+v ≤ 128)
    (lifted : M ≤ cap (u+4) (v-1)) (large : budget < M) :
    u+v = 128 ∧ 58 ≤ u ∧ u ≤ 65 := by
  unfold cap at lifted
  have h : 131 ≤ u+4+(v-1) := by
    by_contra! bad
    exact (not_lt_of_ge (large.le.trans lifted)) (room (by omega))
  rw [show u+4+(v-1) = 131 by omega] at lifted
  have low : (131 : ℕ).choose 61 < budget := by
    simp only [budget, choose_eq_descFactorial_div_factorial]
    decide
  have lo : 61 < u+4 := by
    by_contra! h'
    exact (not_lt_of_ge (large.le.trans lifted))
      (lt_of_le_of_lt (increasing h' (by decide)) low)
  have hi : 61 < 131-(u+4) := by
    by_contra! h'
    have aux := (increasing h' (n := 131) (by decide)).trans_lt low
    rw [choose_symm (show u+4 ≤ 131 by omega)] at aux
    omega
  omega

/-- In the entire window the improved estimate is below the budget. -/
theorem discounted {u v : ℕ} (hs : u+v = 128) (hl : 58 ≤ u) (hh : u ≤ 65) :
    reduced (u+3) (v-2) < budget := by
  unfold reduced cap
  rw [show u+3+1+(v-2+1) = 131 by omega, show u+3+(v-2) = 129 by omega]
  have lo : (129 : ℕ).choose 61 ≤ (129 : ℕ).choose (u+3) := by
    by_cases h : u+3 ≤ 64
    · apply increasing (by omega) h
    · rw [← choose_symm (show u+3 ≤ 129 by omega)]
      apply increasing <;> omega
  have hi := choose_le_middle (u+3+1) 131
  have h : (131 : ℕ).choose (131/2) - (129 : ℕ).choose 61 < budget := by
    simp only [budget, choose_eq_descFactorial_div_factorial]
    decide
  omega

/-- The same tight window covers two possible fiber sizes. -/
theorem lift {u v c M : ℕ} (shape : c = 3 ∨ c = 5) (pos : 0 < v)
    (size : u+v+c ≤ 133) (count : M ≤ cap (u+c-1) (v-1)) (large : budget < M) :
    u+v+c = 133 ∧ u ≤ 67 ∧ v ≤ 70 := by
  have h : u+c-1 = (u+c-5)+4 ∨ u+c-1 ≤ 3 := by omega
  rcases h with h | h
  · rw [h] at count
    have := window pos (by omega) count large
    omega
  · have hi : (131 : ℕ).choose 3 < budget := by
      simp only [budget, choose_eq_descFactorial_div_factorial]
      decide
    unfold cap at count
    have le := choose_le_choose (u+c-1) (show u+c-1+(v-1) ≤ 131 by omega)
    have lt := (le.trans (increasing h (by decide))).trans_lt hi
    omega

/-- The remaining classes have fixed factors of degree 2452. The
three terms pay for small losses, one large class and the rest. -/
theorem families {l m s : ℕ} (low : l ≤ (130 : ℕ).choose 65)
    (main : m ≤ (129 : ℕ).choose 64) (rest : s ≤ 2^55 * (67 : ℕ).choose 33) :
    l+m+s < budget := by
  have h : (130 : ℕ).choose 65 + (129 : ℕ).choose 64 +
      2^55 * (67 : ℕ).choose 33 < budget := by
    simp only [budget, choose_eq_descFactorial_div_factorial]
    decide
  omega

/-- In the stabilizer case, a single class may use all the available
quotient sites. All other classes pay for two disjoint spans. -/
theorem stabilizer {d : ℕ}
    (h : d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) :
    (127 : ℕ).choose 66 +
      2^(128/d - 1) * (65+d/2).choose ((65+d/2)/2) < budget := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [budget, choose_eq_descFactorial_div_factorial] <;> decide

#print axioms branch
#print axioms smaller
#print axioms split
#print axioms pencil
#print axioms outside
#print axioms odd
#print axioms period
#print axioms room
#print axioms window
#print axioms discounted
#print axioms lift
#print axioms families
#print axioms stabilizer

end ProximityGap.McaReciprocal
