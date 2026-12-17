/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic

/-!
# Rank curvature and bounded-pencil path counts

Selected discrete consequences and arithmetic from `pp26-curvature.md`.
The generic-root lemma, rank-one descent, fibre separation, chain-partition
optimization and the passage from actual polynomial spaces to these path
sums remain written mathematics. No end-to-end list theorem is asserted here.
-/
set_option autoImplicit false

namespace ProximityGap.PrizeCurvature

/-- The two rank-three endpoints force an extra rank at (4,3).
The upper estimate is the consequence of column concavity if R(4,3) <= 10. -/
theorem rank_four_three {r r43 rr2 rr3 : Nat}
    (hconc : r43 ≤ 10 → rr3 ≤ r + 6)
    (hpen : r + 6 ≤ rr2) (hpos : rr2 + 1 ≤ rr3) :
    11 ≤ r43 := by
  by_contra h
  have ht : r43 ≤ 10 := by omega
  have hu := hconc ht
  omega

/-- A zero curvature step with a bounded remaining horizon cannot support
73 dimensions when the first two drops are at most four. -/
theorem third_drop_at_least_two {d₁ d₂ d₃ tail : Nat}
    (h₁ : d₁ ≤ 4) (h₂ : d₂ ≤ 4)
    (htail : tail ≤ 40 * d₃) (hsum : 73 ≤ d₁ + d₂ + tail) :
    2 ≤ d₃ := by
  omega

/-- Exact factorial evaluation avoids the branching Pascal recursion. -/
def binom (n k : Nat) : Nat :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : Nat := 154095187621958656428822154526901524485

def sectorCeiling : Nat := 151410062016904477266512350206529623840

def lowCeiling : Nat := 134472980553324947653270347118912322850

def highCeiling : Nat := 144734603289704124075976236970478380415

/-- Chain partition (42,29,1,1) at tensor degree a. -/
def highChain (a : Nat) : Nat := (42-a) + (29-a) + 2*(1-a)

/-- Total on the generic locator cut of the high-height pencil. -/
def highEdge (j : Nat) : Nat :=
  j + ((List.range 42).map fun a => highChain (a+1) - (73-j)).sum

/-- Total from a pencil whose first dimension drop is at least six. -/
def lowEdge (j : Nat) : Nat := j + binom (j-5) 2

/-- First-exit paths to the two pencil boundaries, at the target (61,73). -/
def boundary (edge : Nat → Nat) : Nat :=
  ((List.range 71).map fun t => binom (128-t) 58 * edge (t+3)).sum +
  ((List.range 59).map fun t => binom (128-t) 70 * (2 + (t+3-6))).sum

/-- Defects from the two infinite rows of degree-one rank improvements. -/
def highPath : Nat := boundary highEdge - (binom 129 59 + 2 * binom 128 58)

/-- Defects from the four cells of degree-one rank improvement. -/
def lowPath : Nat := boundary lowEdge -
  (2 * binom 128 58 + 2 * binom 127 58 + binom 126 58 + binom 127 57)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel-evaluated lattice-path counts; no external numerical oracle. -/
theorem path_values : lowPath = lowCeiling ∧ highPath = highCeiling := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- All geometric alternatives used in the written proof fit the sector ceiling. -/
theorem alternatives :
    binom 137 72 / 73 = 135968739499340663635955500295788459350 ∧
    binom 138 61 / 62 = sectorCeiling ∧
    binom 135 61 / 19 = 84337329427247882846520474345909378000 ∧
    binom 135 61 < 19 * (sectorCeiling + 1) ∧
    lowCeiling ≤ sectorCeiling ∧ highCeiling ≤ sectorCeiling ∧
    sectorCeiling + 2685125605054179162309804320371900645 = budget ∧
    sectorCeiling < budget := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Field budget and every integer height or fibre comparison used here. -/
theorem parameters :
    budget =
      52435875175126190479447740508185965837690552500527637822603658699938581184513 /
        2^128 ∧
    536870911 / 60 < 12583044 ∧ 524287869 / 72 < 12583044 ∧
    524287869 / 36 < 2 * 12583044 ∧ 2 * 12583044 < 549453955 ∧
    549453955 / 12583044 = 43 ∧ 524287869 / 12583044 = 41 ∧
    42 + 29 + 1 + 1 = 73 ∧ 68 + 1 + 1 + 1 + 1 + 1 = 73 := by
  decide +kernel

/-- Once the written geometric argument selects one alternative, its numeric
bound is below the budget. This theorem does not construct that selection. -/
theorem selected_bound {M : Nat}
    (h : M ≤ binom 137 72 / 73 ∨ M ≤ binom 138 61 / 62 ∨
      M ≤ binom 135 61 / 19 ∨ M ≤ lowPath ∨ M ≤ highPath) : M ≤ budget := by
  obtain ⟨hu, hv, hf, _, hl, hh, _, hbudget⟩ := alternatives
  obtain ⟨hlo, hhi⟩ := path_values
  rcases h with h | h | h | h | h
  · rw [hu] at h
    have : 135968739499340663635955500295788459350 ≤ budget := by
      decide +kernel
    exact h.trans this
  · rw [hv] at h
    exact h.trans hbudget.le
  · rw [hf] at h
    have : 84337329427247882846520474345909378000 ≤ budget := by
      decide +kernel
    exact h.trans this
  · rw [hlo] at h
    exact h.trans (hl.trans hbudget.le)
  · rw [hhi] at h
    exact h.trans (hh.trans hbudget.le)

#print axioms rank_four_three
#print axioms third_drop_at_least_two
#print axioms binom_eq_choose
#print axioms path_values
#print axioms alternatives
#print axioms parameters
#print axioms selected_bound

end ProximityGap.PrizeCurvature
