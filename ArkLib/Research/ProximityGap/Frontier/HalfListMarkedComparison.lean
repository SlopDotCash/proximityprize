/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Charging a local cost on one marked set

This proves the elementary marked-set inequality used by the written
`affine-degree-schedule.md` certificate. It also proves the cancellation of
an unrestricted nonnegative excess and the affine marking identity.
It does not formalize the local chart ranks, signed quotient geometry,
residual construction, or a production list endpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ProximityGap.HalfListMarkedComparison

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- One marked set with bounded total contact sharpens a uniform local cost bound.
The cost function need not be nonnegative or concave. -/
theorem marked_cost_bound (sites marks : Finset ι) (cost contact : ι → ℚ)
    (M tilted price budget : ℚ) (hsub : marks ⊆ sites) (hprice : 0 ≤ price)
    (hcost : ∀ a ∈ sites, cost a ≤ M)
    (htilt : ∀ a ∈ marks, cost a - price * contact a ≤ tilted)
    (hbudget : ∑ a ∈ marks, contact a ≤ budget) :
    ∑ a ∈ sites, cost a ≤
      ((sites.card : ℚ) - marks.card) * M + marks.card * tilted + price * budget := by
  have outside : ∑ a ∈ sites \ marks, cost a ≤ ((sites \ marks).card : ℚ) * M := by
    calc
      _ ≤ ∑ _a ∈ sites \ marks, M :=
        sum_le_sum fun a ha => hcost a (mem_sdiff.mp ha).1
      _ = _ := by simp
  have inside : ∑ a ∈ marks, cost a ≤
      (marks.card : ℚ) * tilted + price * budget := by
    calc
      _ ≤ ∑ a ∈ marks, (tilted + price * contact a) := by
        apply sum_le_sum
        intro a ha
        have h := htilt a ha
        linarith
      _ = (marks.card : ℚ) * tilted + price * ∑ a ∈ marks, contact a := by
        simp [sum_add_distrib, mul_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hbudget hprice)
  have split := sum_sdiff (f := cost) hsub
  have hcard : ((sites \ marks).card : ℚ) = (sites.card : ℚ) - marks.card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  rw [hcard] at outside
  linarith

/-- A positive priced constant term contradicts the failed signed comparison
for every nonnegative excess, provided the price does not exceed its coefficient. -/
theorem excludes_failed_comparison (sites marks : Finset ι) (cost contact : ι → ℚ)
    (M tilted price B excess sigma L : ℚ)
    (hsub : marks ⊆ sites) (hprice : 0 ≤ price) (hexcess : 0 ≤ excess)
    (hsigma : price ≤ sigma)
    (hcost : ∀ a ∈ sites, cost a ≤ M)
    (htilt : ∀ a ∈ marks, cost a - price * contact a ≤ tilted)
    (hbudget : ∑ a ∈ marks, contact a ≤ B + excess)
    (hstrict : ((sites.card : ℚ) - marks.card) * M +
      marks.card * tilted + price * B < L) :
    ¬ (L + excess * sigma ≤ ∑ a ∈ sites, cost a) := by
  intro hfailed
  have bound := marked_cost_bound sites marks cost contact M tilted price
    (B + excess) hsub hprice hcost htilt hbudget
  have nonneg : 0 ≤ excess * (sigma - price) :=
    mul_nonneg hexcess (sub_nonneg.mpr hsigma)
  nlinarith only [bound, nonneg, hstrict, hfailed]

/-- Exact marking slope; all support counts, ranks and the chosen price are fixed. -/
theorem marking_affine (A b rho delta D z T Tp U Up Y n M Mt price : ℚ) :
    (A*b-rho*(delta+A-D+4))*z-D*(T-Tp)+U-Up+delta*Y -
      ((n-A)*M+A*Mt+price*(delta+A-D+4)) =
    A*((b-rho)*z+M-Mt-price) +
      (-rho*(delta-D+4)*z-D*(T-Tp)+U-Up+delta*Y-n*M-price*(delta-D+4)) := by
  ring

#print axioms marked_cost_bound
#print axioms excludes_failed_comparison
#print axioms marking_affine

/-- The relaxed cuts leave these six alternatives. The first two are
boundary cases, including the high-weight rows at total degree 22.
This implication uses only the lower envelopes of the residual census. -/
theorem residual_partition (q w d : ℕ)
    (hq : 1 ≤ q ∧ q ≤ 3) (hw : 8 ≤ w ∧ w ≤ 15)
    (q2 : 2 ≤ q → 10 ≤ w) (q3 : 3 ≤ q → 14 ≤ w)
    (lo : 21 ≤ d) (lo9 : w = 9 → 24 ≤ d) (lo10 : 10 ≤ w → 22 ≤ d)
    (c8 : d < 40) (c9 : 9 ≤ w → d < 37) (c10 : 10 ≤ w → d < 35)
    (c11 : 11 ≤ w → d < 31) (c12 : 12 ≤ w → d < 28) (c13 : 13 ≤ w → d < 23) :
    (13 ≤ w ∧ d = 22) ∨
    (w = 12 ∧ q ≤ 2 ∧ 25 ≤ d ∧ d ≤ 27) ∨
    ((w = 8 ∧ 38 ≤ d) ∨ (w = 9 ∧ 35 ≤ d) ∨ (w = 10 ∧ 32 ≤ d) ∨ (w = 11 ∧ 29 ≤ d)) ∨
    (w ≤ 10 ∧ q ≤ 2) ∨
    (w = 11 ∧ q ≤ 2 ∧ 22 ≤ d ∧ d ≤ 28) ∨
    (w = 12 ∧ q ≤ 2 ∧ 22 ≤ d ∧ d ≤ 24) := by
  obtain ⟨loW, hiW⟩ := hw
  interval_cases w <;> norm_num at * <;> omega

/-- The exact signed comparison in the limiting row of the new schedule.
The support counts and maximum rank debit are supplied by the cone calculation. -/
def margin (A excess : ℤ) : ℤ :=
  let D := 536870911
  let delta := 25 * D - 11
  let Y := 139242591153875621887395695
  let z := 139257165578821024392329403 - Y
  (A*907750-9494*(delta+A-D+4))*z -
    D*(83339849701038835623571232605576-83329064050900885089070303299546) +
    (63198823620646945497498412554533-63190990141314663856685193833694) + delta*Y -
    3751512751978764490467289823134613504 + excess*(Y-9494*z)

/-- Exact dependence on both the marking and unrestricted height excess. -/
theorem margin_formula (A e : ℤ) :
    margin A e = 9121812282311080392965036305 +
      (A-722297983)*13091564653757472471732813248 +
      e*873000722224240046771943 := by
  unfold margin
  ring

/-- The first marking which works uniformly for every nonnegative excess. -/
theorem exact_row (A : ℤ) :
    (∀ e : ℤ, 0 ≤ e → 0 < margin A e) ↔ 722297983 ≤ A := by
  constructor
  · intro h
    have p := h 0 (by decide)
    rw [margin_formula] at p
    omega
  · intro h e he
    rw [margin_formula]
    omega

theorem count_guards :
    2^30 - 722297983 + 1 = (351443842 : ℕ) ∧
    2^30 - 722298000 + 1 = (351443825 : ℕ) ∧
    4 * 118635 ≤ (577460 : ℕ) ∧
    907750 > (9494 + 1) * (25 + 11 : ℕ) ∧
    1535722101943589745504963184677355520 <
      (146759943553630590310599705471681762236 : ℕ) := by decide

#print axioms residual_partition
#print axioms margin_formula
#print axioms exact_row
#print axioms count_guards
end ProximityGap.HalfListMarkedComparison
