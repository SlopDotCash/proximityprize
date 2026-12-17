/- Copyright (c) 2026 Proximity Prize Contributors.
SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic

/-!
# Weighted interpolation on low-contact sites at rate one eighth

The two hypotheses of `dimension_surplus` are a root count on a single witness
and a determinant bound on all sites. They imply a strict dimension inequality
for a single common interpolant. The geometric hypotheses and the application
of coefficient descent to that interpolant are in `weighted-contact-eighth.md`.
-/
set_option autoImplicit false
namespace ProximityGap.EighthWeightedContact

def n : ℕ := 1073741824
def D : ℕ := 134217727
def A : ℕ := 321904953
def r : ℕ := 1000000
def b : ℕ := 4 * r
def J : ℕ := 10000000000000

/-- Sum of the scalar coefficient counts over the Y layers. -/
def layers : ℕ := (b+1)*(J+1) - b*(b+1)/2

/-- First moment of those layer counts. -/
def moment : ℕ := (J+1)*b*(b+1)/2 - b*(b+1)*(2*b+1)/6

def single : ℕ := (J+1)*(r*(r+1)/2)
def extra : ℕ := (J+1)*(4*r*(4*r+1)/2)-single

/-- Lower bounds in agreement units, rounded down for each site. -/
def cost : ℕ → ℕ
  | 0 => 13780000
  | 1 => 9117000
  | 2 => 5424000
  | 3 => 2686000
  | 4 => 886694
  | _ => 0

def low (g : ℕ) : ℕ := if g < 5 then 1 else 0
def markedLow (g : ℕ) (hit : Bool) : ℕ := if hit then low g else 0
def lost (g : ℕ) (hit : Bool) : ℕ := if hit then 4 - (g-1) else 0

/-- Integer scales clearing the denominator of the slope and of both multipliers. -/
def scale : ℕ := 100000000
def slope : ℕ := n * 123977
def gap : ℕ := slope - scale * cost 4
def gain : ℕ := 3 * layers * r - extra

/-- A miss pays the same interpolation cost as a hit but contributes no roots. -/
theorem local_price (g : ℕ) (hit : Bool) :
    gap*extra*low g + gain*slope*lost g hit ≤
      gap*layers*(3*r)*markedLow g hit + gain*scale*cost g := by
  by_cases h : g < 5
  · interval_cases g <;> cases hit <;> decide
  · have hz : 4 - (g-1) = 0 := by omega
    simp [lost, low, markedLow, h, hz]

/-- Summing both states does not require witnesses to have a common support. -/
theorem total_price {ι : Type*} (S : Finset ι) (order : ι → ℕ) (hit : ι → Bool) :
    gap*extra*(∑ i ∈ S, low (order i)) + gain*slope*(∑ i ∈ S, lost (order i) (hit i)) ≤
      gap*layers*(3*r)*(∑ i ∈ S, markedLow (order i) (hit i)) +
        gain*scale*(∑ i ∈ S, cost (order i)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => local_price (order i) (hit i)

/-- Exact numerical elimination of excess and of the two contact sums. -/
theorem eliminate (excess l m z c : ℕ)
    (hroot : 4*A ≤ 9*D + excess + z)
    (hbudget : scale*c + slope*excess ≤ scale*n*(321974000-A))
    (hprice : gap*extra*l + gain*slope*z ≤ gap*layers*(3*r)*m + gain*scale*c) :
    D*moment + n*single + extra*l < layers*(r*A + 3*r*m) := by
  have h₁ := Nat.mul_le_mul_left (gain*slope) hroot
  have h₂ := Nat.mul_le_mul_left gain hbudget
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le gap)
  rw [Nat.mul_add layers]
  have h₃ : gap*(D*moment + n*single) + gain*slope*(9*D) + gain*(scale*n*(321974000-A))
      < gap*(layers*(r*A)) + gain*slope*(4*A) := by decide
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h₁ h₂ h₃ hprice ⊢
  omega

/-- A clipped monomial count suffices, since negative layer sizes can be replaced by zero. -/
theorem dimension_surplus {ι : Type*} (S : Finset ι) (order : ι → ℕ) (hit : ι → Bool)
    (excess source : ℕ)
    (hroot : 4*A ≤ 9*D + excess + ∑ i ∈ S, lost (order i) (hit i))
    (hbudget : scale*(∑ i ∈ S, cost (order i)) + slope*excess ≤ scale*n*(321974000-A))
    (hsource : layers*(r*A + 3*r*(∑ i ∈ S, markedLow (order i) (hit i))) ≤
      D*moment + source) :
    n*single + extra*(∑ i ∈ S, low (order i)) < source := by
  have h := eliminate excess _ _ _ _ hroot hbudget (total_price S order hit)
  omega

/-- Only the weighted interpolation charge for this choice of caps changes sign here. -/
theorem fixed_schedule (a : ℕ) :
    gap*(D*moment + n*single) + gain*slope*(9*D) + gain*(scale*n*321974000)
      < gap*(layers*(r*a)) + gain*slope*(4*a) + gain*(scale*n*a) ↔ A ≤ a := by
  let lhs := gap*(D*moment + n*single) + gain*slope*(9*D) + gain*(scale*n*321974000)
  let rhs := fun x => gap*(layers*(r*x)) + gain*slope*(4*x) + gain*(scale*n*x)
  have hm : Monotone rhs := by
    intro x y h
    dsimp [rhs]
    gcongr
  have hprev : rhs (A-1) ≤ lhs := by decide
  have hnext : lhs < rhs A := by decide
  constructor
  · intro h
    by_contra! h'
    exact (not_le_of_gt h) ((hm (Nat.le_pred_of_lt h')).trans hprev)
  · exact fun h => hnext.trans_le (hm h)

/-- Exact section fees and final budget comparison. -/
theorem endpoint_numbers :
    let on := 558*((4*D+2)*9-2*D)+9*(n-A+1)
    let off := J*((4*D+2)*b-2*D)+b*(n-A+1)
    on + off = 21474833715648469900633258536 ∧
    154079670539224009268939627684183409292 + 15517082734647159882526842718115193 =
      (154095187621958656428822154526901524485 : ℕ) ∧
    n-A = 751836871 := by decide

end ProximityGap.EighthWeightedContact
