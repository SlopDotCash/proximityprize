/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Costs of Sylvester terms for the half-rate separant

The discriminant estimate uses a pointwise inequality for an arbitrary
assignment of the shifted polynomial and derivative rows to columns.
See mca-separant-discriminant.md for the geometric inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaSeparantDiscriminant

open Finset

/-- With enough rows, the sum of deficits is a triangular number. -/
theorem staircase (k m : ℕ) (hm : k ≤ m) :
    2 * (∑ j ∈ range m, (k-j)) = k*(k+1) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [sum_range_succ', mul_add]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [ih m (by omega)]
      ring

/-- The list of offsets consists of 0 through r-1 in the derivative
rows and 1 through r-1 in the polynomial rows, in any order. -/
def Offsets (r : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∑ j ∈ range (2*r-1), f (a j)) =
    (∑ j ∈ range r, f j) + ∑ j ∈ range (r-1), f (j+1)

theorem row_sum {r e : ℕ} {a : ℕ → ℕ} (hr : e ≤ r) (ha : Offsets r a) :
    (∑ j ∈ range (2*r-1), (e-a j)) = e^2 := by
  have h := ha (fun j => e-j)
  have h' : (∑ j ∈ range (r-1), (e-(j+1))) =
      ∑ j ∈ range (r-1), (e-1-j) := by
    refine sum_congr rfl ?_
    intro j _
    omega
  rw [h, h']
  have h₁ := staircase e r hr
  have h₂ := staircase (e-1) (r-1) (by omega)
  cases e with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one] at h₂ ⊢
    nlinarith only [h₁, h₂]

/-- Charge an extra unit to column 2e-1 when the coefficient with
index e vanishes at the site. All lower offsets already pay for it
out of their own deficits. -/
theorem column {j e a v b : ℕ} (he : 1 ≤ e) (hb : b ≤ 1)
    (h : e+a ≤ v+j+1) (hmore : j = 2*e-1 → e ≤ a → b ≤ v) :
    2*e-1-j + (if j = 2*e-1 then b else 0) ≤ v+(e-a) := by
  split <;> omega

/-- Every nonzero term of the Sylvester determinant obeys the cost
bound, including at the last possible multiplicity e=r. The inputs
are the individual coefficient order bounds and the offset multiset. -/
theorem term {r e b : ℕ} {a v : ℕ → ℕ}
    (he : 1 ≤ e) (hr : e ≤ r) (hb : b ≤ 1) (hf : b = 0 ∨ e < r)
    (ha : Offsets r a)
    (hv : ∀ j ∈ range (2*r-1), e+a j ≤ v j+j+1)
    (hextra : e ≤ a (2*e-1) → b ≤ v (2*e-1)) :
    e*(e-1)+b ≤ ∑ j ∈ range (2*r-1), v j := by
  have hall := sum_le_sum (s := range (2*r-1)) (fun j hj =>
    column (j := j) he hb (hv j hj) (by intro h; rw [h]; exact hextra))
  have hone : (∑ j ∈ range (2*r-1), if j = 2*e-1 then b else 0) = b := by
    rcases hf with h | h
    · simp [h]
    · have hmem : 2*e-1 ∈ range (2*r-1) := by rw [mem_range]; omega
      simp [hmem]
  rw [sum_add_distrib, sum_add_distrib, hone, row_sum hr ha] at hall
  have hst := staircase (2*e-1) (2*r-1) (by omega)
  have hi : (2*e-1)*(2*e-1+1) = 2*(e*(e-1)+e^2) := by
    cases e with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, show 2*(k+1)-1 = 2*k+1 by omega]
      ring
  rw [hi] at hst
  omega

/-- Integer chord for the quadratic cost, with the extra unit
either paid by the discriminant or available from the contact slack. -/
theorem contact {j e g b c p v : ℤ} (hj : 1 ≤ j)
    (hg : g ≤ 1+c+e+b) (hv : e*(e-1) ≤ v)
    (hextra : g = 1+c+e+b → 1 ≤ p ∨ e*(e-1)+1 ≤ v) (hp : 0 ≤ p) :
    2*j*(g-b-1) ≤ v+j*(j+1)-1+2*j*c+p := by
  have hq : 0 ≤ (e-j)*(e-j-1) := by
    by_cases h : e ≤ j
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  by_cases ht : g = 1+c+e+b
  · rcases hextra ht with h | h <;> rw [ht] <;> linarith
  · have h := mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ c+e+b-g by omega)
    linarith

/-- The content may be distributed over the whole grid. Its normalized
support u is bounded both by its normalized degree z and by one. -/
theorem content {ρ j u z : ℚ} (hu : 0 ≤ u) (hs : u ≤ 1) (hz : u ≤ z)
    (hr : 1 ≤ 2*ρ) :
    -max 0 (1+j-2*ρ) ≤ (2*ρ-1)*z-j*u := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz)
  have a := mul_le_mul_of_nonneg_right (le_max_right 0 (1+j-2*ρ)) hu
  have b := mul_le_mul_of_nonneg_left hs (le_max_left 0 (1+j-2*ρ))
  linarith only [h, a, b]

/-- The determinant uses a convex combination of *whole* order
inequalities. This does not require convexity of the signed rank. -/
theorem mix {v l r b t : ℚ} (hl : l ≤ v) (hr : r ≤ v)
    (hb : 0 ≤ b) (ht : b ≤ t) : (t-b)*l+b*r ≤ t*v := by
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hr hb]

/-- A free coefficient C converts the all-site contact estimate to
a lower bound for the weight of the strict factor. It need not be
the number of agreements. -/
theorem calibrate {δ q D C G L η : ℚ} (hc : 0 ≤ C)
    (hg : G ≤ 1+L-η) (hl : C*L ≤ δ-D-q) :
    D+C*(G-1+η) ≤ δ-q := by
  have h := mul_le_mul_of_nonneg_left hg hc
  linarith only [h, hl]

/-- Combining the two costs of marked orders. The same formula covers
the tensor test (u=0, v at most N) and the two-slope signed test. -/
theorem combine {δ q D C G η N u v γ : ℚ}
    (hn : u+v ≤ N) (hv : 0 ≤ v)
    (hd : 0 ≤ q) (hl : D+C*(G-1+η) ≤ δ-q) :
    (N-u)*(D+C*(G-1+η))-u*γ ≤ N*δ-u*(δ+γ)-v*q := by
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ N-u by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hn hd
  linarith only [h₁, h₂]

/-- In the signed test the surplus slope is instead charged at the
ordinary weight floor. The portion v uses the all-site inequality. -/
theorem hybrid {δ q D C G η N u v γ low : ℚ}
    (hn : u+v ≤ N) (hv : 0 ≤ v) (hδ : low ≤ δ)
    (hl : D+C*(G-1+η) ≤ δ-q) :
    (N-u-v)*low + v*(D+C*(G-1+η))-u*γ ≤ N*δ-u*(δ+γ)-v*q := by
  have h₁ := mul_le_mul_of_nonneg_left hl hv
  have h₂ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ N-u-v by linarith)
  linarith only [h₁, h₂]

/-- The degree-six squarefree case uses C=734500000. At this
coefficient the content term can be discarded. -/
theorem sextic (x : ℚ) (hx : 0 ≤ x) :
    135/1000 < (536870911/734500000)*(6+x) -
      (5*(6+2*x)+38)/16 ∧
    1+1/8 ≤ 2*(536870911/734500000 : ℚ) := by
  constructor <;> linarith

/-- For degree four the two integer chords cross at x=1/3. -/
theorem quartic (x : ℚ) :
    18/100 < max ((536870911/731381600)*(4+x) - (3*(4+2*x)+10)/8)
      ((536870911/731381600)*(4+x) - (3*(4+2*x)+22)/12) := by
  by_cases h : x ≤ 1/3
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    linarith
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    linarith

#print axioms calibrate
#print axioms combine
#print axioms hybrid
#print axioms sextic
#print axioms quartic

def prefixCost : ℕ := 31980634446393373232955459195530101623
def terminal : ℕ := 51076397289608051660189252786275274304
def bls : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem prices :
    max 22311341978946577476814769137510230221
      (max 4705164912147826150048852400050310400
        2249673604716837484837977880830681600) ≤ terminal ∧
    prefixCost + terminal = 83057031736001424893144711981805375927 ∧
    2^128*(prefixCost+terminal) < bls ∧
    2^30+1-731381600 = (342360225 : ℕ) := by decide

/-- Conditional on the geometric prices, the bad scalar count is
strictly below the specified tolerance. -/
theorem tolerance {M p : ℕ} (hp : bls ≤ p) (hm : M ≤ prefixCost + terminal) :
    2^128*M < p :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ hm) (lt_of_lt_of_le prices.2.2.1 hp)

#print axioms staircase
#print axioms row_sum
#print axioms column
#print axioms term
#print axioms contact
#print axioms content
#print axioms mix
#print axioms prices
#print axioms tolerance

end ProximityGap.McaSeparantDiscriminant
