/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Counting hyperplane sections with many new constant sites

Suppose that the ambient space has c constant sites and that the common
direction of any r site hyperplanes has at most w constant sites. Then the
groups of equal hyperplanes that are individually larger than (w-c)/r
cover at most w-c sites in total. This saves a factor in the recurrence
when the upper bound on the number of constant sites changes.
-/

set_option autoImplicit false
namespace ProximityGap.ListRationalCuts
open Finset

/-- All the exceptional groups together fit within the joint allowance. -/
theorem exceptional_cost {I : Type*} (groups : Finset I) (size : I → ℕ) (r budget : ℕ)
    (hr : 0 < r)
    (joint : ∀ s ⊆ groups, s.card ≤ r → ∑ i ∈ s, size i ≤ budget) :
    ∑ i ∈ groups.filter (fun i => budget < r * size i), size i ≤ budget := by
  let large := groups.filter (fun i => budget < r * size i)
  have inside : large ⊆ groups := filter_subset _ _
  apply joint large inside
  by_contra! many
  obtain ⟨s,sub,count⟩ := exists_subset_card_eq (le_of_lt many)
  have a : r * (budget + 1) ≤ r * ∑ i ∈ s, size i := by
    calc
      _ = ∑ _i ∈ s, (budget + 1) := by simp [count]
      _ ≤ ∑ i ∈ s, r * size i := by
        apply sum_le_sum
        intro i hi
        exact (mem_filter.mp (sub hi)).2
      _ = _ := (mul_sum ..).symm
  have b := joint s (sub.trans inside) count.le
  have c := Nat.mul_le_mul_left r b
  rw [Nat.mul_add, Nat.mul_one] at a
  omega

/-- The total charge when at most e of the variable sites may use the
larger of two caps. -/
theorem two_prices {I : Type*} (sites heavy : Finset I)
    (pay : I → ℕ) (e p q : ℕ)
    (sub : heavy ⊆ sites) (eh : heavy.card ≤ e) (en : e ≤ sites.card)
    (pq : q ≤ p) (all : ∀ i ∈ sites, pay i ≤ p)
    (light : ∀ i ∈ sites, i ∉ heavy → pay i ≤ q) :
    ∑ i ∈ sites, pay i ≤ e*p + (sites.card-e)*q := by
  classical
  have a : ∑ i ∈ heavy, pay i ≤ heavy.card*p := by
    simpa using sum_le_sum (s := heavy) (fun i hi => all i (sub hi))
  have b : ∑ i ∈ sites \ heavy, pay i ≤ (sites.card-heavy.card)*q := by
    have h := sum_le_sum (s := sites \ heavy)
      (fun i hi => light i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    simpa [card_sdiff_of_subset sub] using h
  have d : (e-heavy.card)*q ≤ (e-heavy.card)*p := Nat.mul_le_mul_left _ pq
  have x : sites.card - heavy.card = sites.card - e + (e-heavy.card) := by omega
  rw [x, add_mul] at b
  have y : e*p = heavy.card*p + (e-heavy.card)*p := by
    rw [← add_mul, Nat.add_sub_of_le eh]
  rw [← sum_sdiff sub, y]
  omega

/-- Only c is the actual number of parent constant sites. Replacing it
by the upper bound a is valid even if the exceptional allowance shrinks. -/
theorem jump_bound (L t c a w n p q : ℕ)
    (ca : c ≤ a) (aw : a ≤ w) (at' : a < t)
    (hits : L * t ≤ c * L + (w - c) * p + (n - w) * q) :
    L ≤ max p (((w-a)*p + (n-w)*q)/(t-a)) := by
  rcases le_total L p with h | h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  apply (Nat.le_div_iff_mul_le (by omega : 0 < t-a)).mpr
  have more := Nat.mul_le_mul_left (a-c) h
  have e : w-c = w-a+(a-c) := by omega
  rw [e, add_mul] at hits
  have f : c*L + (a-c)*L = a*L := by rw [← add_mul, Nat.add_sub_of_le ca]
  have g : L*(t-a)+a*L = L*t := by
    rw [mul_comm a, ← mul_add, Nat.sub_add_cancel at'.le]
  omega

private def h : ℕ := 2^23
private def n : ℕ := 128*h
private def t : ℕ := 17*h/2

/-- Input at index i is the pair of caps at dimensions i-1 and i.
The second output is the bound at dimension i+1. -/
def step (state : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let a := (8-i/3)*h-1
  let direct := state.2 * (n-a) / (t-a)
  let b := a + h/3
  let w := a + h
  let q := min state.2 (state.1 * (n-b) / (t-b))
  let joint := (h*state.2 + (n-w)*q) / (t-a)
  let next := if 0 < i ∧ i%3 = 0 then min direct joint else direct
  (state.2, max state.2 next)

set_option maxRecDepth 4096 in
/-- The finite rank-three recurrence at sixteenth rate. This checks the
numerical implication separately from the rational function argument. -/
theorem rank_three_values :
    ((List.range 24).foldl step (1,1)).2 =
        46544348388964008076884190342279993165 ∧
    46544348388964008076884190342279993165 <
        (52435875175126190479447740508185965837690552500527637822603658699938581184513 : ℕ)
        / 2^128 := by decide +kernel

/-- Reapply the grouping inside the ordinary hyperplanes. The state
records the last three prices, beginning with the oldest one. -/
def nestedStep (hits : ℕ) (state : ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  let (p₃,p₂,p₁) := state
  let a := (8-i/3)*h-1
  let direct := p₁ * (n-a) / (hits-a)
  let b := a + h/3
  let w := a + h
  let z := b + (w-b)/2
  let small := min p₂ (p₃*(n-z)/(hits-z))
  let one := min p₁ (p₂*(n-b)/(hits-b))
  let two := ((w-b)*p₂ + (n-w)*small)/(hits-b)
  let q := max p₂ (min one two)
  let joint := (h*p₁ + (n-w)*q) / (hits-a)
  let next := if 0 < i ∧ i%3 = 0 then min direct joint else direct
  (p₂, p₁, max p₁ next)

/-- Price after all 24 dimension steps at rank at most three. -/
def nestedPrice (hits : ℕ) : ℕ :=
  ((List.range 24).foldl (nestedStep hits) (1,1,1)).2.2

set_option maxRecDepth 8192 in
/-- These adjacent counts test only the recurrence. -/
theorem nested_values :
    let budget := 154095187621958656428822154526901524485
    nestedPrice 71303168 = 16072218845821514122178939817681527922 ∧
    9 * nestedPrice 71303168 < budget ∧
    nestedPrice 69546231 ≤ budget ∧ budget < nestedPrice 69546230 := by
  decide +kernel

#print axioms nested_values
#print axioms exceptional_cost
#print axioms two_prices
#print axioms jump_bound
#print axioms rank_three_values
end ProximityGap.ListRationalCuts
