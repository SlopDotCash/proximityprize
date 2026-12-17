/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global divisor lists for products of lifted Paley entries

Each atom is one full prime power on one edge. A finite difference
expansion isolates atoms that can change the correction test.
The height and character estimates in the application are external.
-/

namespace ProximityGap.PaleyDivisorLists

open Finset

variable {ι : Type*}

/-- The coefficient of a set of atoms in the expansion of a cutoff. -/
def coeff (f : Finset ι → ℤ) (s : Finset ι) : ℤ :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ (s.card - t.card) * f t

theorem insert_coeff [DecidableEq ι] (f : Finset ι → ℤ) (s : Finset ι) {a : ι}
    (ha : a ∉ s) :
    coeff f (insert a s) = coeff (fun t => f (insert a t)) s - coeff f s := by
  unfold coeff
  rw [sum_powerset_insert ha, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro t ht
  have hsub := mem_powerset.mp ht
  have hat : a ∉ t := fun h => ha (hsub h)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem ha, card_insert_of_notMem hat,
    show s.card + 1 - t.card = (s.card - t.card) + 1 by omega,
    Nat.add_sub_add_right, pow_succ]
  ring

/-- Exact recovery of the cutoff by summing over the possible selected powers. -/
theorem recover (f : Finset ι → ℤ) (s : Finset ι) :
    ∑ t ∈ s.powerset, coeff f t = f s := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [coeff]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha]
    have step : ∀ t ∈ s.powerset, coeff f (insert a t) =
        coeff (fun u => f (insert a u)) t - coeff f t :=
      fun _ ht => insert_coeff f _ (notMem_mono (mem_powerset.mp ht) ha)
    rw [sum_congr rfl step, sum_sub_distrib, ih, ih]
    ring

/-- An atom invisible to the test wipes out the entire coefficient. -/
theorem invisible [DecidableEq ι] (f : Finset ι → ℤ) (s : Finset ι) {a : ι}
    (ha : a ∉ s) (h : ∀ t ⊆ s, f (insert a t) = f t) : coeff f (insert a s) = 0 := by
  rw [insert_coeff f s ha, sub_eq_zero]
  exact sum_congr rfl fun t ht => congrArg (_ * ·) (h t (mem_powerset.mp ht))

/-- Every nonzero coefficient needs at least one successful subtest. -/
theorem witness (f : Finset ι → ℤ) (s : Finset ι) (h : coeff f s ≠ 0) :
    ∃ t ⊆ s, f t ≠ 0 := by
  by_contra! hn
  exact h (sum_eq_zero fun t ht => by rw [hn t (mem_powerset.mp ht), mul_zero])

/-- A power at depth v is controlled by the depth u shared with a third
label, plus the excess beyond the first private contact. -/
theorem powerful (u v : ℕ) (hv : 2 ≤ v) :
    v ≤ 2 * u + 2 * (v - u - 1) := by omega

/-- Logarithmic accounting for the part supported on the twist primes.
Here a is the lower bound on log r minus one third of the smooth log mass. -/
theorem smooth_mass (s : Finset ι) (r z : ι → ℝ) (a L : ℝ)
    (hr : ∀ i ∈ s, 3 * a + z i ≤ 3 * r i) (hL : ∑ i ∈ s, r i ≤ L) :
    ∑ i ∈ s, z i ≤ 3 * (L - s.card * a) := by
  have h := sum_le_sum hr
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  linarith

/-- At least one edge has small determinant after the chosen division. -/
theorem cheap_edge (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (u : ℝ)
    (h : ∑ i ∈ s, f i ≤ s.card * u) : ∃ i ∈ s, f i ≤ u := by
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty hs hn
  rw [sum_const, nsmul_eq_mul] at hh
  exact (not_lt_of_ge h) hh

/-- At large multiplicity the collinearity test bounds the spacing of a
primitive direction between the two extreme lattice points. -/
theorem direction (a b x θ ε : ℝ) (r s i j : ℝ)
    (ha : a = s - r) (hb : b = j - i)
    (hr : |r * x - i - θ| ≤ ε) (hs : |s * x - j - θ| ≤ ε) :
    |a * x - b| ≤ 2 * ε := by
  rw [abs_le] at hr hs ⊢
  subst a b
  constructor <;> linarith [hr.1, hr.2, hs.1, hs.2]

/-- Small multiplicities and the two ends of the range of denominators.
Variables denote logarithms to the same base. -/
theorem light_cells (x p : ℝ) (hl : x / 3 ≤ p) (hu : p ≤ 2 * x / 3) :
    2 * x - p ≤ 5 * x / 3 ∧ x + p ≤ 5 * x / 3 := by
  constructor <;> linarith

/-- The two terms after summing over the possible prime parts. -/
noncomputable def cost (y z : ℝ) : ℝ :=
  max (5 * y / 6 + z / 2) (1 / 2 + y / 6 + 3 * z / 8)

/-- A charge for the prime support of the field twists. -/
theorem edge_cost (y z ε : ℝ) (hz : 0 ≤ z) (he : 0 ≤ ε)
    (h : 1 - ε ≤ y + z / 2) :
    min 1 (cost y z) + z / 4 ≤ 5 * (y + z) / 6 + ε := by
  have h₁ := min_le_left (1 : ℝ) (cost y z)
  have h₂ := min_le_right (1 : ℝ) (cost y z)
  unfold cost at *
  rcases le_total (5 * y / 6 + z / 2) (1 / 2 + y / 6 + 3 * z / 8) with hy | hy
  · rw [max_eq_right hy] at *
    linarith
  · rw [max_eq_left hy] at *
    linarith

/-- Costs paid by other edges incident to the fixed endpoint.
The degree is at most d + 2. -/
theorem degree_cost (y z ε d : ℝ) (hz : 0 ≤ z) (he : 0 ≤ ε)
    (h : 1 - ε ≤ y + z / 2) (hd : 0 ≤ d) :
    min 1 (cost y z) + (d + 1) * z / 4 ≤
      5 * (y + z) / 6 + ε + d * (y + z - 1 + ε) / 2 := by
  have hp := mul_le_mul_of_nonneg_left (show z / 2 ≤ y + z - 1 + ε by linarith) hd
  linarith only [hp, edge_cost y z ε hz he h]

/-- A nonprincipal factor in the trace. -/
theorem trace_cost (y z ε : ℝ) (hz : 0 ≤ z) (he : 0 ≤ ε)
    (h : 1 - ε ≤ y + z / 2) :
    cost y z ≤ 5 * (y + z) / 6 + ε := by
  rw [cost, max_le_iff]
  constructor <;> linarith

#print axioms direction
#print axioms light_cells
#print axioms edge_cost
#print axioms degree_cost
#print axioms trace_cost
#print axioms insert_coeff
#print axioms recover
#print axioms invisible
#print axioms witness
#print axioms powerful
#print axioms smooth_mass
#print axioms cheap_edge

end ProximityGap.PaleyDivisorLists
