/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # A fixed mixture of two full-grid estimates in the half-rate determinant

One bound is a global degree floor. The other uses a local order and a finite
set of contact bounds with a linear continuation. The geometric estimates,
the two ranks and the arithmetic choices are external inputs. See
docs/research/proximity-gap/mca-mixed-credit.md.
-/
set_option autoImplicit false
namespace ProximityGap.McaMixedDegreeCredit
open Finset

variable {Y : Type*}

/-- The same rational parameter r is used at every site. -/
def mix (r floor score : ℚ) := (1-r)*score + r*floor

/-- A cap increased by h at cost n*h cannot improve this lower envelope. -/
theorem extend (n g x c h : ℚ) (hn : 0 ≤ n) (hh : 0 ≤ h) (hg : g ≤ x+h) :
    c + n*max 0 (g-x) ≤ c+n*h := by
  have he : g-x ≤ h := by linarith only [hg]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (max_le hh he) hn) _

/-- In particular, a minimum over the finite options bounds the actual
credit even if the actual content exceeded the final tabulated cap. -/
theorem envelope {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    (n g score : ℚ) (x c : ι → ℚ) (hn : 0 ≤ n)
    (i : ι) (hi : i ∈ s) (h : ℚ) (hh : 0 ≤ h)
    (hg : g ≤ x i+h) (hc : c i+n*h ≤ score) :
    s.inf' hne (fun j => c j + n*max 0 (g-x j)) ≤ score := by
  exact (inf'_le _ hi).trans ((extend n g (x i) (c i) h hn hh hg).trans hc)

/-- Sum the local lower bounds before interpolating with the common floor. -/
theorem sum_mix (sites : Finset Y) (credit score : Y → ℚ) (r floor δ : ℚ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : floor ≤ δ)
    (hscore : ∀ y ∈ sites, score y ≤ credit y)
    (hcredit : ∑ y ∈ sites, credit y ≤ sites.card * δ) :
    ∑ y ∈ sites, mix r floor (score y) ≤ sites.card * δ := by
  have hb := (sum_le_sum hscore).trans hcredit
  have hn : (0:ℚ) ≤ sites.card := Nat.cast_nonneg _
  simp only [mix, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left hf (mul_nonneg hn hr)]

/-- The total marked order exceeds the complementary degree bound. The
rank loss is evaluated at each actual order before taking any grid sum. -/
theorem determinant (sites : Finset Y) (hits credit score loss : Y → ℚ)
    (M K b A r floor δ debit : ℚ)
    (hne : sites.Nonempty) (hK : 0 ≤ K)
    (hmarks : ∑ y ∈ sites, hits y = M*A)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : floor ≤ δ)
    (hscore : ∀ y ∈ sites, score y ≤ credit y)
    (hcredit : ∑ y ∈ sites, credit y ≤ sites.card * δ)
    (hlocal : ∀ y ∈ sites, 0 < M*b*A - debit +
      K*mix r floor (score y) - sites.card * loss y) :
    debit - K*δ < ∑ y ∈ sites, (hits y*b - loss y) := by
  have hn : 0 < (sites.card:ℚ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hb := sum_mix sites credit score r floor δ hr hr' hf hscore hcredit
  have hs := sum_lt_sum_of_nonempty hne hlocal
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    mul_zero] at hs
  rw [sum_sub_distrib, ← sum_mul, hmarks]
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [hs, mul_le_mul_of_nonneg_left hb hK]

#print axioms extend
#print axioms envelope
#print axioms sum_mix
#print axioms determinant

end ProximityGap.McaMixedDegreeCredit
