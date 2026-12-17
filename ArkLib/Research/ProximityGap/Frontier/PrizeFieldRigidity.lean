/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Determinant projections and ratio fields at dimension 134

The dimension lemmas and finite inequalities below support the written proof
in the field rigidity note. The geometry, class counts, projection choice,
and application to agreement lists remain written arguments.
-/
set_option autoImplicit false

namespace ProximityGap.PrizeFieldRigidity

open Module

/-- Two projections of rank at most two with disjoint kernels force an
ambient dimension of at most four. Apply over the pencil field. -/
theorem two_projections {K E H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup H] [Module K H]
    (f g : E →ₗ[K] H) (hf : finrank K (LinearMap.range f) ≤ 2)
    (hg : finrank K (LinearMap.range g) ≤ 2)
    (hd : Disjoint (LinearMap.ker f) (LinearMap.ker g)) :
    finrank K E ≤ 4 := by
  have h := Submodule.finrank_add_finrank_le_of_disjoint hd
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  omega

/-- A rank drop of at least one on the original domain, growth by at most
two on its image and at most three kernel dimensions after enlargement. -/
theorem enlarged_bound {K E H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup H] [Module K H]
    (f : E →ₗ[K] H) {r x : ℕ}
    (hx : x < r) (hi : finrank K (LinearMap.range f) ≤ x+2)
    (hk : finrank K (LinearMap.ker f) ≤ 3) :
    finrank K E ≤ r+4 := by
  have h := f.finrank_range_add_finrank_ker
  omega

section Chain

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (W : Submodule K E) (T : E ≃ₗ[K] E)

/-- Vectors whose first n iterates stay in the subspace. -/
def chain : ℕ → Submodule K E
  | 0 => W
  | n+1 => W ⊓ (chain n).comap (T : E →ₗ[K] E)

theorem chain_le (n : ℕ) : chain W T n ≤ W := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact inf_le_left

/-- Bounded growth under an invertible multiplier controls all chain
dimensions, even when the ambient space is infinite-dimensional. -/
theorem chain_cost [FiniteDimensional K W] {d : ℕ}
    (h : finrank K ↥(W.map (T : E →ₗ[K] E) ⊔ W) ≤ finrank K W + d) :
    ∀ n, finrank K W ≤ finrank K (chain W T n) + n*d := by
  intro n
  induction n with
  | zero =>
    rw [chain, zero_mul, add_zero]
  | succ n ih =>
    have he := chain_le W T n
    let _ := Submodule.finiteDimensional_of_le he
    have hc := Submodule.finrank_sup_add_finrank_inf_eq
      (W.map (T : E →ₗ[K] E)) (chain W T n)
    have hb := Submodule.finrank_mono (sup_le_sup_left he (W.map (T : E →ₗ[K] E)))
    rw [Submodule.map_inf_eq_map_inf_comap, T.finrank_map_eq, T.finrank_map_eq] at hc
    rw [chain, Nat.succ_mul]
    omega

end Chain

/-- A retained chain of four nonzero powers would violate the minimum
rank of a projection separating all messages. -/
theorem four_killed {K E H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup H] [Module K H]
    (f : E →ₗ[K] H) (hk : 4 ≤ finrank K (LinearMap.ker f))
    (hr : finrank K E ≤ finrank K (LinearMap.range f) + 3) : False := by
  have h := f.finrank_range_add_finrank_ker
  omega

/-- At least one remaining parameter site has rank two and a nonzero
locator functional throughout the binary recursion. -/
theorem spare_site {r s b l d w : ℕ} (hs : 55 ≤ s) (hb : b ≤ 18) (hl : l < 30)
    (hd : d ≤ r) :
    2*d + 5 + (w+l) < (s+w+d+2) + (r-b) := by
  omega

def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : ℕ := 154095187621958656428822154526901524485

def cap132 : ℕ := 140457559935390841199589537827082032850

def cap133 : ℕ := 152898657406538036626065937717686053889

def small (r : ℕ) : ℕ :=
  let m := 135-r
  let j := m/2
  4 * binom (18+m-j) 18 * binom (r-18+j-2) (r-19)

def fixedCost (s : ℕ) : ℕ :=
  binom 124 s + ((List.range 10).map fun j =>
    binom (29+j) j * binom (104-2*j) (s-30)).sum

def cubicPrice (r : ℕ) : ℕ :=
  let h := (r+r/3)/2+2
  let p := r*r - max (r*h/2) ((h-1)^2+r-h+1)
  let J := 1+r+p/2+p*(r-h)/6
  27 * fixedCost (134-r) + binom 143 r / J

def column (x t i b : ℕ) : ℕ :=
  binom (t-i-2) (x-i+1) - binom (t-i-b) (x-i+1)

def path (r d : ℕ) : ℕ :=
  let x := r-d
  let t := 135-d
  binom (t-2) (x-1) + binom (t-11) x -
    ((List.range 6).map fun i => binom (t-i-5) (x-i-3)).sum -
    column x t 3 8 - column x t 3 9 -
    ((List.range 4).map fun i => column x t (i+4) (7-i)).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

/-- Whole-fibre cut and exceptional-chart comparisons. -/
theorem fibre_checks :
    binom 134 54 < budget ∧ binom 130 65 < budget ∧
    cap133 + 80*2^79 < budget ∧
    3*80*2128^79 < (budget-cap132)*1024^77 ∧
    ((List.range 25).all fun i =>
      decide (binom 130 (55+i) + 80*binom (57+i) 3 < budget)) = true := by
  decide +kernel

/-- Extremal geometric-series ratio, last-term comparison, and population. -/
theorem small_checks :
    ((List.range 25).all fun i =>
      let r := 55+i
      let m := 135-r
      let j := m/2
      decide (4*(19+m-j)*(j-1) ≤ 3*(m-j+1)*(r-18+j-2) ∧
        18*(j-1) ≤ (m-j)*(r-18) ∧ cap132 + small r < budget)) = true := by
  decide +kernel

/-- Cost of the enlarged fixed families and of all remaining labels. -/
theorem cubic_checks :
    ((List.range 25).all fun i => decide (cubicPrice (55+i) < budget)) = true ∧
    cubicPrice 71 = 105451942970601459523893983319905774114 := by
  decide +kernel

/-- Height and plane comparisons for growth-two multipliers. -/
theorem height_checks :
    524287869 / 12583044 + 1 = 42 ∧
    524287869 / 6291522 = 83 ∧
    524287869 / 27 < 2*12583044 ∧
    536870911 < 51*12583044 ∧
    2*536870911 < 2^30 ∧
    ((List.range 25).all fun i =>
      decide (binom 136 (55+i) < (56+i)*budget)) = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
/-- The determinant projection contracts below budget for all 75 shapes. -/
theorem path_checks :
    ((List.range 25).all fun i =>
      (List.range 3).all fun j =>
        decide (path (55+i) (1+j) < budget)) = true ∧
    path 68 1 = 149419111506811486334358879571507720698 := by
  decide +kernel

#print axioms two_projections
#print axioms enlarged_bound
#print axioms chain_cost
#print axioms four_killed
#print axioms spare_site
#print axioms binom_eq
#print axioms fibre_checks
#print axioms small_checks
#print axioms cubic_checks
#print axioms height_checks
#print axioms path_checks

end ProximityGap.PrizeFieldRigidity
