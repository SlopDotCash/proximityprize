/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Component rank loss for quadratic fibre products

The partition inequality and selected arithmetic in `pp26-nextsplit.md`.
The locator geometry, compression argument, and the 374 outside-rank cases
remain written mathematics with an exact Python verifier. This file does not
assert an end-to-end theorem about Reed–Solomon lists.
-/
set_option autoImplicit false

namespace ProximityGap.PrizeNextSplit

/-- Twice the triangular number. -/
def doubleTri (n : Nat) : Nat := n * (n + 1)

/-- Twice the level-weighted triangular sum of a partition. -/
def weightedTri : List Nat → Nat
  | [] => 0
  | q :: qs => doubleTri q + weightedTri qs + (qs.map doubleTri).sum

lemma doubleTri_le_twice_mul {a b : Nat} (h : a ≤ b) :
    doubleTri a ≤ 2 * b * a := by
  unfold doubleTri
  by_cases ha : a = 0
  · simp [ha]
  · have ht : a + 1 ≤ 2 * b := by omega
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left a ht

lemma sum_doubleTri_le (qs : List Nat) (b : Nat)
    (h : ∀ a ∈ qs, a ≤ b) :
    (qs.map doubleTri).sum ≤ 2 * b * qs.sum := by
  induction qs with
  | nil => simp
  | cons a qs ih =>
    have ha := doubleTri_le_twice_mul (h a (by simp))
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    nlinarith

/-- The loss in one component is at most the triangular number of its
maximum-weight spanning-tree budget. Kruskal's level counts form a partition. -/
theorem weightedTri_le (qs : List Nat) (h : qs.Pairwise (fun a b => b ≤ a)) :
    weightedTri qs ≤ doubleTri qs.sum := by
  induction qs with
  | nil => simp [weightedTri, doubleTri]
  | cons a qs ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    have ht := ih hs
    have hd := sum_doubleTri_le qs a ha
    simp only [weightedTri, List.sum_cons]
    unfold doubleTri at *
    nlinarith

/-- Factorial evaluation keeps closed binomial arithmetic small. -/
def binom (n k : Nat) : Nat :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹k ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def budget : Nat := 154095187621958656428822154526901524485

def ceiling : Nat := 153772632259622133262371247405172545219

def highCeiling : Nat := 136669840179188247373695935848401122250

def pencilEdge (j : Nat) : Nat := j + binom (j-4) 2

def boundary : Nat :=
  ((List.range 60).map fun t => binom (128-t) 69 * pencilEdge (t+3)).sum +
  ((List.range 70).map fun t => binom (128-t) 59 * (2 + (t+3-6))).sum

def pathCap : Nat := boundary -
  (2 * binom 128 69 + 2 * binom 127 69 + binom 127 70 + binom 127 68)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Kernel-evaluated high-degree contraction path sum. -/
theorem path_value : pathCap = highCeiling := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The ordinary component case has 280 restrictions per label and is
strictly below the BLS budget. All quantities here are closed integers. -/
theorem arithmetic :
    binom 74 2 - (binom 70 2 + binom 4 2) = 280 ∧
    binom 139 72 / 280 = ceiling ∧
    binom 139 72 < 280 * (ceiling + 1) ∧
    binom 138 61 / 62 < ceiling ∧
    binom 137 72 / 73 < ceiling ∧
    binom 135 72 / 30 < ceiling ∧
    highCeiling < ceiling ∧
    ceiling + 322555362336523166450907121728979266 = budget ∧
    ceiling < budget := by
  decide +kernel

/-- The rational ceiling produced by the separate exact outside-rank
verifier is below the sector ceiling. This does not verify that enumeration. -/
theorem compression_comparison :
    56356863346430696444524664371713500227890 < 419 * ceiling := by
  decide +kernel

#print axioms doubleTri_le_twice_mul
#print axioms sum_doubleTri_le
#print axioms weightedTri_le
#print axioms binom_eq_choose
#print axioms path_value
#print axioms arithmetic
#print axioms compression_comparison

end ProximityGap.PrizeNextSplit
