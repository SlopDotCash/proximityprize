/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the degree-ten exceptional polynomial in the Paley clique calculation

The shorter remainder becomes strictly positive and smaller than the modulus
when the residual excess has sufficiently small cube. No primality is needed.
-/

namespace ProximityGap.PaleyCliqueRemainder

/-- The degree-ten factor of the two-by-two determinant. -/
def W (n : ℤ) : ℤ :=
  32*n^10 - 96*n^9 - 48*n^8 + 384*n^7 + 36*n^6 - 804*n^5 +
    394*n^4 + 48*n^3 - 54*n^2 - 252*n + 135

private def quartic (s : ℤ) : ℤ :=
  16*s^4 + 640*s^3 + 9276*s^2 + 55692*s + 121905

private def cubic (s : ℤ) : ℤ :=
  1224*s^3 + 30510*s^2 + 227646*s + 554850

private def quotient (n s : ℤ) : ℤ :=
  -256*n^8 + 640*n^7 + n^6*(128*s + 1472) + n^5*(-256*s - 4256) +
    n^4*(-64*s^2 - 1248*s - 6832) + n^3*(96*s^2 + 2272*s + 15784) +
    n^2*(32*s^3 + 864*s^2 + 8296*s + 25236) +
    n*(-32*s^3 - 992*s^2 - 10560*s - 35118) -
    16*s^4 - 544*s^3 - 7236*s^2 - 42786*s - 92835

private def remShort (n s : ℤ) : ℤ :=
  cubic s * (2*n-1-2*s) - quartic s * (2*s^2+2*s+6)

private theorem transport (n s p : ℤ) (hp : p = 2*n^2-n+6+s)
    (hd : p ∣ W n) : p ∣ remShort n s := by
  have he : -16 * W n = p * quotient n s + quartic s * (n+s) + cubic s := by
    rw [hp]
    unfold W quotient quartic cubic
    ring
  obtain ⟨k, hk⟩ := hd
  refine ⟨(-16*k - quotient n s)*(2*n-1-2*s) - quartic s, ?_⟩
  rw [hk] at he
  have hq : (n+s)*(2*n-1-2*s) + (2*s^2+2*s+6) = p := by rw [hp]; ring
  unfold remShort
  linear_combination -(2*n-1-2*s) * he - quartic s * hq

private theorem size (n s : ℤ) (hs : 1 ≤ s) (hn : 2100000*s^3 ≤ n) :
    0 < remShort n s ∧ remShort n s < 2*n^2-n+6+s := by
  have hs2 : s ≤ s^2 := by nlinarith
  have hs3 : s^2 ≤ s^3 := by nlinarith [mul_le_mul_of_nonneg_left hs2 (by linarith : 0 ≤ s)]
  have hs4 : s^3 ≤ s^4 := by nlinarith [mul_le_mul_of_nonneg_left hs3 (by linarith : 0 ≤ s)]
  have hn1 : 1 ≤ n := by linarith
  have hq : 0 ≤ quartic s := by unfold quartic; positivity
  have hq' : quartic s ≤ 200000*s^4 := by unfold quartic; linarith
  have hc : s^3 ≤ cubic s := by unfold cubic; linarith
  have hc' : cubic s ≤ 900000*s^3 := by unfold cubic; linarith
  have hpos : 0 < s^3 := by positivity
  have hsmall : quartic s * (2*s^2+2*s+6) < s^3 * n := by
    calc
      _ ≤ 200000*s^4 * (10*s^2) := mul_le_mul hq' (by linarith) (by positivity) (by positivity)
      _ = s^3 * (2000000*s^3) := by ring
      _ < s^3 * n := mul_lt_mul_of_pos_left (by linarith) hpos
  have hlo := mul_le_mul hc (show n ≤ 2*n-1-2*s by linarith) (by linarith) (by linarith)
  have hhi : cubic s * (2*n-1-2*s) < n^2 := by
    calc
      _ ≤ 900000*s^3 * (2*n) :=
        mul_le_mul hc' (by linarith) (by linarith) (by positivity)
      _ = (1800000*s^3)*n := by ring
      _ < n^2 := by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  unfold remShort
  exact ⟨sub_pos.mpr (hsmall.trans_le hlo), by
    have ht : 0 ≤ quartic s * (2*s^2+2*s+6) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn1 (show 0 ≤ n by linarith)]⟩

/-- Divisibility by the last exceptional factor requires a large residual excess. -/
theorem large_excess {n s p : ℤ} (hp : p = 2*n^2-n+6+s)
    (hs : 1 ≤ s) (hd : p ∣ W n) : n < 2100000*s^3 := by
  by_contra! hn
  obtain ⟨hpos, hlt⟩ := size n s hs hn
  have hle := Int.le_of_dvd hpos (transport n s p hp hd)
  exact (not_lt_of_ge hle) (hp.symm ▸ hlt)

#print axioms large_excess

end ProximityGap.PaleyCliqueRemainder
