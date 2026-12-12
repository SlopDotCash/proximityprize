/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank price after shifting a contribution to the hits

In `shifted_quarter.py`, the hit allowance is `fixed + h + c * u` for
linear height `h`, charge per degree `c`, and nonlinear degree `u ≤ b`.
The numerical comparison instead uses `fixed + c * b`. The loss envelope
depends on this allowance through its offset, so the effective price
of one unit on the hits is the average early count minus the offset slope.

Here `ρ` and `σ` are rank secants. The script calls `B` and `a` base and
slope, `η` eff, `P` excess and `J` debit. Its local variable `h = d - r`
is the degree cap `b` here. The rank, height and affine loss bounds are
inputs to these arithmetic lemmas.
-/

namespace ProximityGap.ShiftedRankPrice

open Finset

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum the two normalized rank charges over the interpolation sites. -/
theorem sum_cost {ι : Type*} (I : Finset ι) (cost x v : ι → R) {ρ σ lam : R}
    (hsite : ∀ i ∈ I, cost i ≤ ρ * x i + σ * (lam * v i)) :
    ∑ i ∈ I, cost i ≤ ρ * (∑ i ∈ I, x i) + σ * lam * (∑ i ∈ I, v i) := by
  have hs := sum_le_sum hsite
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_assoc] at hs
  exact hs

/-- Bound all prices using one height budget. Here X and Y are the sums of
primitive marks and vertical valuations. J need not be nonnegative. -/
theorem aggregate {cost X Y ρ σ lam B a T V h u D b e P J c η : R}
    (hr : 0 ≤ ρ) (hv : 0 ≤ σ * lam)
    (hcost : cost ≤ ρ * X + σ * lam * Y)
    (hx : X ≤ B * u + a * T) (hy : Y ≤ V)
    (hbudget : h + V + T + D * u ≤ D * b + e)
    (hh : 0 ≤ h) (hV : 0 ≤ V) (hT : 0 ≤ T) (hu : 0 ≤ u) (hub : u ≤ b)
    (hP : 0 ≤ P) (ha : ρ * a ≤ P) (hl : σ * lam ≤ P) (hη : η ≤ P)
    (hB : ρ * B ≤ J) (hJ : D * P - c * η ≤ J) :
    η * (h + c * u) + cost ≤ (J + c * η) * b + P * e := by
  have hused : η * h + cost ≤ P * (h + V + T) + J * u := by
    linarith only [hcost, mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy hv,
      mul_le_mul_of_nonneg_right hη hh, mul_le_mul_of_nonneg_right hl hV,
      mul_le_mul_of_nonneg_right ha hT, mul_le_mul_of_nonneg_right hB hu]
  have hunused := mul_le_mul_of_nonneg_right hJ (sub_nonneg.mpr hub)
  linarith only [hused, hunused, mul_le_mul_of_nonneg_left hbudget hP]

/-- Recover the effective price from the two offset samples used by the
script. The division is expressed by a cross product so the identity also
works over an ordered ring. -/
theorem effective_price {loss : R → R → R} {D Z η slope : R}
    (hD : 0 < D) (hstep : loss 0 D = loss 0 0 + slope * D)
    (hsample : D * (Z - η) = loss 0 D - loss 0 0) :
    η = Z - slope := by
  apply mul_left_cancel₀ (ne_of_gt hD)
  linarith only [hstep, hsample]

/-- The margin at a given allowance, with rank charges normalized by L.
The amount G before subtracting the allowance is dD - 12 + γ + e. -/
def margin (loss : R → R → R) (S L G Z e allowance cost : R) : R :=
  S - loss e (L * (G - allowance)) + L * ((G - allowance) * Z - cost)

/-- Exact difference between the actual margin and the conservative one.
It suffices for the envelope to have the stated slope at the two offsets
in question, without any assumption on its intercept as a function of e. -/
theorem margin_difference {loss : R → R → R}
    {S L G Z e fixed h c u b cost J P slope η : R}
    (hη : η = Z - slope)
    (hoff : loss e (L * (G - (fixed + h + c * u))) =
      loss e (L * (G - (fixed + c * b))) + slope * (L * (c * b - (h + c * u)))) :
    margin loss S L G Z e (fixed + h + c * u) cost =
      margin loss S L G Z e (fixed + c * b) (J * b + P * e) +
      L * ((J + c * η) * b + P * e - (η * (h + c * u) + cost)) := by
  unfold margin
  rw [hoff, hη]
  ring

/-- A positive comparison at the fixed degree cap suffices for the true
allowance. There is no required order between the two allowances. -/
theorem transfer {loss : R → R → R}
    {S L G Z e fixed h c u b cost J P slope η : R}
    (hL : 0 ≤ L) (hη : η = Z - slope)
    (hoff : loss e (L * (G - (fixed + h + c * u))) =
      loss e (L * (G - (fixed + c * b))) + slope * (L * (c * b - (h + c * u))))
    (hprice : η * (h + c * u) + cost ≤ (J + c * η) * b + P * e)
    (hcheck : 0 < margin loss S L G Z e (fixed + c * b) (J * b + P * e)) :
    0 < margin loss S L G Z e (fixed + h + c * u) cost := by
  rw [margin_difference (J := J) (P := P) hη hoff]
  exact add_pos_of_pos_of_nonneg hcheck (mul_nonneg hL (sub_nonneg.mpr hprice))

#print axioms sum_cost
#print axioms aggregate
#print axioms effective_price
#print axioms margin_difference
#print axioms transfer

end ProximityGap.ShiftedRankPrice
