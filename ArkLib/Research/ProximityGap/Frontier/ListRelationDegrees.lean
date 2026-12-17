/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Short relations among complementary locators

At a physical site, a locator either vanishes or multiplies a hit.
Consequently a short relation among the locators also holds after
multiplication by the corresponding messages. The later lemmas
describe the equivalence relations induced by a nested family of
spaces of relations.
-/

set_option autoImplicit false

namespace ProximityGap.ListRelationDegrees
open Finset Polynomial

section Relations
variable {K ι : Type*} [Field K]

/-- Short relations are valid for all words realizing the same
chosen sets. The degree condition is stated termwise. -/
theorem short (s : Finset ι) (domain : Finset K) (b P f : ι → K[X]) (w : K → K)
    (rel : ∑ i ∈ s, b i * P i = 0)
    (degree : ∀ i ∈ s, (b i * P i * f i).natDegree < domain.card)
    (hit : ∀ x ∈ domain, ∀ i ∈ s, (P i).eval x = 0 ∨ (f i).eval x = w x)
    (pos : 0 < domain.card) :
    ∑ i ∈ s, b i * P i * f i = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ domain
  · intro x hx
    have e : (∑ i ∈ s, (b i).eval x * (P i).eval x) = 0 := by
      simpa [eval_finsetSum] using congrArg (Polynomial.eval x) rel
    rw [eval_finsetSum]
    calc
      _ = ∑ i ∈ s, (b i).eval x * (P i).eval x * w x := by
        refine sum_congr rfl fun i hi => ?_
        rcases hit x hx i hi with hp | hf
        · simp [hp]
        · simp [hf]
      _ = 0 := by rw [← sum_mul, e, zero_mul]
  · apply lt_of_le_of_lt _ (Nat.sub_lt pos (show 0 < 1 by decide))
    exact natDegree_sum_le_of_forall_le _ _ fun i hi => Nat.le_sub_one_of_lt (degree i hi)

/-- Two entries of the normalized row detect one message difference. -/
theorem detects (p q a b : K) (hp : p ≠ 0) (hq : q ≠ 0) :
    q*(p*a)-p*(q*b) = 0 ↔ a = b := by
  rw [show q*(p*a)-p*(q*b) = (p*q)*(a-b) by ring]
  simp [hp, hq, sub_eq_zero]

end Relations

section Classes
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The filtration records pairs that must coincide, with no
assumption that the chosen sets are organized into fibres. -/
def identified (e : ι → V) (U : Submodule K V) (i j : ι) : Prop := e i - e j ∈ U

theorem transitive (e : ι → V) (U : Submodule K V) (i j k : ι)
    (h : identified e U i j) (h' : identified e U j k) :
    identified e U i k := by
  unfold identified at *
  simpa only [sub_add_sub_cancel] using U.add_mem h h'

theorem monotone (e : ι → V) (U W : Submodule K V) (i j : ι)
    (inc : U ≤ W) (h : identified e U i j) : identified e W i j := inc h

end Classes

/-- A separate polynomial parameter is required only at a relation
whose degree exceeds the agreement surplus. -/
theorem budget {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (t k n : ℕ)
    (total : ∑ i ∈ s, deg i ≤ n - t) :
    (s.filter fun i => t-k < deg i).card * (t-k+1) ≤ n-t := by
  let u := s.filter fun i => t-k < deg i
  calc
    _ = ∑ _i ∈ u, (t-k+1) := by simp [u]
    _ ≤ ∑ i ∈ u, deg i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ s, deg i := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ n-t := total

#print axioms short
#print axioms detects
#print axioms transitive
#print axioms monotone
#print axioms budget
end ProximityGap.ListRelationDegrees
