/- Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Assigned-factor contact transfer and one shared determinant row budget.
Polynomial regularity, the row-rank bound and local ranks are written inputs. -/
set_option autoImplicit false
open scoped BigOperators
namespace ProximityGap.ProductContactBudget03g

/-- Nonassigned factors spend evaluation degree, without a second excess. -/
theorem cofactor_contact (sigma sigmaOther delta deltaOther eta : ℚ)
    (hf : sigma ≤ delta+eta) (ho : sigmaOther ≤ deltaOther) :
    sigma+sigmaOther ≤ delta+deltaOther+eta := by linarith

/-- Every other strict factor pays its own minimum degree. -/
theorem factor_count_excess (s D delta deltaOther excess : ℚ)
    (ho : (s-1)*(4*D+3) ≤ deltaOther)
    (he : 3*excess ≤ delta-4*D) :
    3*excess ≤ delta+deltaOther-4*s*D-3*(s-1) := by nlinarith

/-- The ordinary and count-sensitive allowances can be kept together. -/
theorem two_allowances (excess gamma adaptive : ℚ)
    (hg : excess ≤ gamma) (ha : excess ≤ adaptive) :
    excess ≤ min gamma adaptive := le_min hg ha

/-- Actual row counts spend each factor's degree at most its allowed row share. -/
theorem weighted_degree {ι : Type*} (I : Finset ι) (rows delta : ι → ℚ)
    (rho E total : ℚ)
    (hr : ∀ t ∈ I, rows t ≤ rho*E)
    (hd : ∀ t ∈ I, 0 ≤ delta t) (ht : ∑ t ∈ I, delta t = total) :
    (∑ t ∈ I, rows t*delta t) ≤ rho*E*total := by
  have h := Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right (hr t ht) (hd t ht))
  simpa only [← Finset.mul_sum, ht] using h

/-- Combining the commutator bounds uses the same selected rows only once. -/
theorem row_excess {ι : Type*} (I : Finset ι) (rows delta eta : ι → ℚ)
    (E D rho total : ℚ)
    (hn : ∀ t ∈ I, 0 ≤ rows t)
    (he : ∀ t ∈ I, 3*eta t ≤ delta t-4*D)
    (hs : ∑ t ∈ I, rows t = E)
    (hd : (∑ t ∈ I, rows t*delta t) ≤ rho*E*total) :
    3*(∑ t ∈ I, rows t*eta t) ≤ rho*E*total-4*D*E := by
  have hp : ∀ t ∈ I, 3*(rows t*eta t) ≤ rows t*delta t-4*D*rows t := by
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (he t ht) (hn t ht)
    nlinarith
  have hh := Finset.sum_le_sum hp
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hs] at hh
  linarith

/-- Convert the two row budgets to one marking allowance. -/
theorem joint_allowance (cost E gamma rho delta D : ℚ)
    (hE : 0 ≤ E) (hg : cost ≤ E*gamma)
    (hc : 3*cost ≤ rho*E*delta-4*D*E) :
    cost ≤ E*min gamma ((rho*delta-4*D)/3) := by
  by_cases h : gamma ≤ (rho*delta-4*D)/3
  · rw [min_eq_left h]
    exact hg
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    nlinarith

/-- The new bend is exact even though its coordinate is rational. -/
theorem joint_bend (rho D A : ℚ) (hr : rho ≠ 0) :
    (rho*((D+3*A)/rho)-4*D)/3 = A-D := by
  field_simp
  <;> nlinarith

/-- Apply the coupled row allowance in the same complementary determinant. -/
theorem joint_determinant (degree E q A i delta eta cost K J n rank : ℚ)
    (hi : 0 ≤ i) (hc : cost ≤ E*eta)
    (hl : E*(q*A-i*delta)-i*cost-n*rank ≤ degree)
    (hu : degree ≤ J-K*delta)
    (hp : 0 < E*(q*A-i*(delta+eta))+K*delta-J-n*rank) : False := by
  have hh := mul_le_mul_of_nonneg_left hc hi
  nlinarith

/-- A quotient-rank cap and a lower total rank give a uniform row share. -/
theorem row_share (part cap E minimum rho : ℚ)
    (hp : part ≤ cap) (hc : cap = rho*minimum)
    (hr : 0 ≤ rho) (hm : minimum ≤ E) : part ≤ rho*E := by
  have hh := mul_le_mul_of_nonneg_left hm hr
  linarith

/-- Exact production row-share interval; it is slightly larger than one half. -/
theorem production_share :
    (1:ℚ)/2 ≤ 349588947481769989557784/698326154140764663610795 ∧
    (349588947481769989557784:ℚ)/698326154140764663610795 < 1 := by norm_num

#print axioms cofactor_contact
#print axioms factor_count_excess
#print axioms two_allowances
#print axioms weighted_degree
#print axioms row_excess
#print axioms joint_allowance
#print axioms joint_bend
#print axioms joint_determinant
#print axioms row_share
#print axioms production_share
end ProximityGap.ProductContactBudget03g
