/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Combining two marked order sums in the MCA determinant bound

Each label marks A sites. The locator order and the order of the assigned
factor have separate bounds on those same marks. The discriminant credit
is averaged over the entire grid. This file combines those three inputs
and the strict site comparisons. The complementary minor degree and local
order estimates remain geometric inputs. -/

set_option autoImplicit false
namespace ProximityGap.McaTwoMarkBounds

open Finset

variable {ι Y : Type*} [DecidableEq Y]

/-- Number of selected labels marking a given site. -/
def multiplicity (rows : Finset ι) (marks : ι → Finset Y) (y : Y) : ℕ :=
  (rows.filter fun z => y ∈ marks z).card

/-- Interpolate between the locator order a and the free chart order g. -/
def cutoff (b θ η a g : ℚ) : ℚ := b - (θ - η) * a - η * g

/-- Transpose the incidence sum without replacing the marks by a grid sum. -/
theorem incidence_sum (rows : Finset ι) (sites : Finset Y) (marks : ι → Finset Y)
    (hsub : ∀ z ∈ rows, marks z ⊆ sites) (q : Y → ℚ) :
    (∑ y ∈ sites, (multiplicity rows marks y : ℚ) * q y) =
      ∑ z ∈ rows, ∑ y ∈ marks z, q y := by
  have hs (z : ι) (y : Y) :
      z ∈ rows ∧ y ∈ marks z ↔ z ∈ rows.filter (fun i => y ∈ marks i) ∧ y ∈ sites := by
    rw [mem_filter]
    exact ⟨fun h => ⟨h, hsub z h.1 h.2⟩, fun h => h.1⟩
  rw [sum_comm' hs]
  simp only [sum_const, nsmul_eq_mul, multiplicity]

/-- Both upper bounds apply on each row. No bound on either unmarked sum
is required. The slopes are fixed before summing over sites. -/
theorem marked_cutoff_sum (rows : Finset ι) (sites : Finset Y) (marks : ι → Finset Y)
    (A : ℕ) (a g : Y → ℚ) (b θ η Q δ γ : ℚ)
    (hsub : ∀ z ∈ rows, marks z ⊆ sites)
    (hcard : ∀ z ∈ rows, (marks z).card = A)
    (ha : ∀ z ∈ rows, ∑ y ∈ marks z, a y ≤ Q)
    (hg : ∀ z ∈ rows, ∑ y ∈ marks z, g y ≤ δ + γ)
    (hη : 0 ≤ η) (hθη : η ≤ θ) :
    (rows.card : ℚ) * (b * A - (θ - η) * Q - η * (δ + γ)) ≤
      ∑ y ∈ sites, (multiplicity rows marks y : ℚ) * cutoff b θ η (a y) (g y) := by
  rw [incidence_sum rows sites marks hsub, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z hz => ?_
  simp only [cutoff, sum_sub_distrib, sum_const, hcard z hz, nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (ha z hz) (sub_nonneg.mpr hθη),
    mul_le_mul_of_nonneg_left (hg z hz) hη]

section
variable (rows : Finset ι) (sites : Finset Y) (marks : ι → Finset Y)
    (A : ℕ) (a g credit : Y → ℚ) (R R' : ℚ → ℚ)
    (M K b θ η Q δ γ D lam J J' : ℚ)
    (hne : sites.Nonempty) (hM : (rows.card : ℚ) = M)
    (hsub : ∀ z ∈ rows, marks z ⊆ sites)
    (hcard : ∀ z ∈ rows, (marks z).card = A)
    (ha : ∀ z ∈ rows, ∑ y ∈ marks z, a y ≤ Q)
    (hg : ∀ z ∈ rows, ∑ y ∈ marks z, g y ≤ δ + γ)
    (hη : 0 ≤ η) (hθη : η ≤ θ) (hK : M * θ ≤ K)
    (hQ : D * lam ≤ Q)
    (hcredit : ∑ y ∈ sites, credit y ≤ (sites.card : ℚ) * (δ - Q))
    (hlocal : ∀ y ∈ sites, let q := cutoff b θ η (a y) (g y)
      0 < M * (b * A - η * γ) + (K - M * θ) * D * lam - D * (J - J') +
        (K - M * η) * credit y - (sites.card : ℚ) * (R q - R' (q - g y)))

include hne hM hsub hcard ha hg hη hθη hK hQ hcredit hlocal

/-- A strict two-mark comparison at every site forces the summed lower
bound on the order of the minor above its global degree budget.

Here M is the number of selected independent rows, K the dimension of
the inner space, Q the locator weight, δ the factor weight and lam the
locator degree. The rank functions are evaluated at the actual cutoff
and at the cutoff shifted by g. The credit hypothesis uses the full grid. -/
theorem determinant_budget_lt :
    D * (J - J') - K * δ <
      ∑ y ∈ sites, ((multiplicity rows marks y : ℚ) * cutoff b θ η (a y) (g y) -
        R (cutoff b θ η (a y) (g y)) + R' (cutoff b θ η (a y) (g y) - g y)) := by
  have hn : 0 < (sites.card : ℚ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hm : 0 ≤ M := hM ▸ Nat.cast_nonneg _
  have hdiff := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hθη hm).trans hK)
  have hmarks := marked_cutoff_sum rows sites marks A a g b θ η Q δ γ hsub hcard ha hg hη hθη
  rw [hM] at hmarks
  have hs := sum_lt_sum_of_nonempty hne hlocal
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    mul_zero] at hs
  rw [sum_add_distrib, sum_sub_distrib]
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith only [hs, mul_le_mul_of_nonneg_left hcredit hdiff,
    mul_le_mul_of_nonneg_left hmarks hn.le,
    mul_le_mul_of_nonneg_left hQ (mul_nonneg hn.le (sub_nonneg.mpr hK))]

/-- Apply the comparison to actual orders of a proposed complementary minor.
The geometric input bounds each order from below by the marked contribution
minus the rank loss. The conclusion contradicts any polynomial degree bound
at most the displayed budget. -/
theorem order_sum_gt_budget (ord : Y → ℚ)
    (hord : ∀ y ∈ sites, let q := cutoff b θ η (a y) (g y)
      (multiplicity rows marks y : ℚ) * q - R q + R' (q - g y) ≤ ord y) :
    D * (J - J') - K * δ < ∑ y ∈ sites, ord y := by
  exact lt_of_lt_of_le (determinant_budget_lt rows sites marks A a g credit R R'
    M K b θ η Q δ γ D lam J J' hne hM hsub hcard ha hg hη hθη hK hQ hcredit hlocal)
      (sum_le_sum hord)

end

#print axioms incidence_sum
#print axioms marked_cutoff_sum
#print axioms determinant_budget_lt
#print axioms order_sum_gt_budget

end ProximityGap.McaTwoMarkBounds
