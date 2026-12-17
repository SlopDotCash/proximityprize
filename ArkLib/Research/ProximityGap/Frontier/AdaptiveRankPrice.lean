/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging two kinds of contact at different rank slopes

The normalized cost of a marked site is bounded by two secants of the
rank function. Primitive factors have bounded multiplicity, so only
vertical factors need the larger slope. The global bound includes
the separate debit for linear factors charged only on the hit set.
-/

namespace ProximityGap.AdaptiveRankPrice

open Finset

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The first U units of contact cost at most ρ each, later ones at most σ.
Truncation of the total mark w is harmless. -/
theorem site {x y U w cost ρ σ : R} (hy : 0 ≤ y) (hx : x ≤ U)
    (hw : w ≤ x + y) (hr : 0 ≤ ρ) (hs : ρ ≤ σ)
    (h₁ : w ≤ U → cost ≤ ρ * w)
    (h₂ : U ≤ w → cost ≤ ρ * U + σ * (w - U)) :
    cost ≤ ρ * x + σ * y := by
  rcases le_total w U with h | h
  · calc
      cost ≤ ρ * w := h₁ h
      _ ≤ ρ * (x + y) := mul_le_mul_of_nonneg_left hw hr
      _ ≤ _ := by rw [mul_add]; exact add_le_add_right (mul_le_mul_of_nonneg_right hs hy) _
  · have hcost := mul_le_mul_of_nonneg_left hw (hr.trans hs)
    have hcap := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)
    linarith only [h₂ h, hcost, hcap]

/-- A single height budget suffices for all three contributions. The
costs are normalized by the number of early quotient steps. -/
theorem aggregate {ι : Type*} (I : Finset ι) (cost x v : ι → R)
    {ρ σ lam a Z h V H : R} (hr : 0 ≤ ρ) (hv : 0 ≤ σ * lam)
    (hh : 0 ≤ h) (hV : 0 ≤ V)
    (hsite : ∀ i ∈ I, cost i ≤ ρ * x i + σ * (lam * v i))
    (hx : ∑ i ∈ I, x i ≤ a * (H - h - V)) (hy : ∑ i ∈ I, v i ≤ V)
    (hZ : Z ≤ ρ * a) (hσ : σ * lam ≤ ρ * a) :
    h * Z + ∑ i ∈ I, cost i ≤ ρ * a * H := by
  have hs := sum_le_sum hsite
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  have hx' := mul_le_mul_of_nonneg_left hx hr
  have hy' := mul_le_mul_of_nonneg_left hy hv
  have hp := mul_le_mul_of_nonneg_left hZ hh
  have hq := mul_le_mul_of_nonneg_right hσ hV
  linarith only [hs, hx', hy', hp, hq]

/-- Check the adaptive margin over the full excess interval. -/
theorem affine_margin {B s E e : R} (h₀ : 0 < B) (hE : 0 < B + s * E)
    (he : 0 ≤ e) (he' : e ≤ E) : 0 < B + s * e := by
  rcases le_total 0 s with h | h
  · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg h he)
  · exact hE.trans_le (by
      linarith only [mul_le_mul_of_nonneg_left he' (neg_nonneg.mpr h)])

#print axioms site
#print axioms aggregate
#print axioms affine_margin

end ProximityGap.AdaptiveRankPrice
