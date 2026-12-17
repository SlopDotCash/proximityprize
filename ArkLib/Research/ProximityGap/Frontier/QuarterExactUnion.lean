/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Exact counts using two opposite pairs of anchors

A support occurring at three anchors contains one opposite pair. A support at all
four contains both. The first two moments come from the single and pair counters.
The census supplies the two disjoint third-order counts and one fourth-order count.
-/

namespace ProximityGap.QuarterExactUnion

/-- Membership at four anchors, in cyclic order. -/
structure Hits where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def singles (x : Hits) : ℕ :=
  x.a.toNat + x.b.toNat + x.c.toNat + x.d.toNat

def pairs (x : Hits) : ℕ :=
  (x.a && x.b).toNat + (x.a && x.c).toNat + (x.a && x.d).toNat +
    (x.b && x.c).toNat + (x.b && x.d).toNat + (x.c && x.d).toNat

def third (a c b d : Bool) : ℕ := (a && c && (b != d)).toNat

def triples (x : Hits) : ℕ := third x.a x.c x.b x.d + third x.b x.d x.a x.c

def quads (x : Hits) : ℕ := (x.a && x.b && x.c && x.d).toNat

def covered (x : Hits) : Bool := x.a || x.b || x.c || x.d

/-- The two third-order counts are disjoint and exhaust multiplicity three. -/
theorem third_eq (x : Hits) : triples x = if singles x = 3 then 1 else 0 := by
  obtain ⟨a, b, c, d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The correction to the pair bound is one at multiplicity three and three at four. -/
theorem per_support (x : Hits) :
    (covered x).toNat + pairs x = singles x + triples x + 3 * quads x := by
  obtain ⟨a, b, c, d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The exact number of distinct selected supports, with no truncated subtraction. -/
theorem union_count {ι : Type*} (s : Finset ι) (h : ι → Hits) :
    (s.filter fun i => covered (h i)).card + ∑ i ∈ s, pairs (h i) =
      (∑ i ∈ s, singles (h i)) + (∑ i ∈ s, triples (h i)) + 3 * ∑ i ∈ s, quads (h i) := by
  have e := Finset.sum_congr (s₁ := s) (s₂ := s) rfl (fun i _ => per_support (h i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at e
  have hb (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simpa only [hb, Finset.sum_boole, Nat.cast_id] using e

/-- Arithmetic for the two computational censuses and their strict budgets. -/
theorem named_counts (u v : ℕ)
    (hu : u + 14893542 = 1088872068 + (15484 + 15484) + 3 * 2673)
    (hv : v + 18582533 = 2166222587 + (22992 + 22986) + 3 * 9485) :
    u = 1074017513 ∧ 2 ^ 30 < u ∧ v = 2147714487 ∧ 2 ^ 31 < v := by
  omega

/-- An over-budget subfamily must meet every sufficiently large exclusive class.
Each such witness can use only the sites assigned to that class. -/
theorem allocation_bound {ι α : Type*} (modes : Finset ι)
    (family chosen : Finset α) (exclusive : ι → Finset α) (sites : ι → ℕ)
    (budget capacity gain : ℕ)
    (hsub : chosen ⊆ family) (hbig : budget < chosen.card)
    (hex : ∀ i ∈ modes, exclusive i ⊆ family)
    (hsize : ∀ i ∈ modes, family.card ≤ budget + (exclusive i).card)
    (hneed : ∀ i ∈ modes, ∀ x ∈ chosen, x ∈ exclusive i → gain ≤ sites i)
    (hcap : ∑ i ∈ modes, sites i ≤ capacity) : modes.card * gain ≤ capacity := by
  classical
  have per : ∀ i ∈ modes, gain ≤ sites i := by
    intro i hi
    by_contra h
    have hd : Disjoint chosen (exclusive i) :=
      Finset.disjoint_left.mpr fun ⦃x⦄ hx he => h (hneed i hi x hx he)
    have hle := Finset.card_le_card (Finset.union_subset hsub (hex i hi))
    rw [Finset.card_union_of_disjoint hd] at hle
    have := hsize i hi
    omega
  calc
    modes.card * gain = ∑ _i ∈ modes, gain := by simp
    _ ≤ ∑ i ∈ modes, sites i := Finset.sum_le_sum per
    _ ≤ capacity := hcap

/-- The next integer gain would require more than the available sites. -/
theorem named_caps (g₁ g₂ : ℕ)
    (h₁ : 2162 * g₁ ≤ 3 * 2 ^ 24 + 1) (h₂ : 4769 * g₂ ≤ 3 * 2 ^ 24 + 1) :
    g₁ ≤ 23280 ∧ g₂ ≤ 10553 := by
  omega

#print axioms allocation_bound
#print axioms named_caps
#print axioms third_eq
#print axioms per_support
#print axioms union_count
#print axioms named_counts

end ProximityGap.QuarterExactUnion
