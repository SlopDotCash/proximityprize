/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.CoveragePigeonhole
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A score potential for simultaneous changes of the common zeros

A challenge can be lost at at most one site. At scores below
the cutoff every lost challenge pays for itself when gains are
added over all possible single-site changes. At higher scores
the intersection bound applies to the masks with that site removed.
-/

set_option autoImplicit false
namespace ProximityGap.McaScorePotential
open Finset

abbrev N : ℚ := 1073741824
abbrev T : ℚ := 759250126

/-- Below the cutoff the principal part is inversely proportional to
the number of misses. Above the cutoff keep a positive marginal gain. -/
def value (s : ℚ) : ℚ := N^3 / (N - min s T) + s

/-- Every additional agreement raises the potential by at least one. -/
theorem marginal {s t : ℚ} (h : s ≤ t) : t - s ≤ value t - value s := by
  have pos : 0 < N - min t T := by
    have ht := min_le_right t T
    unfold T at ht
    unfold N T
    linarith
  have bd : N - min t T ≤ N - min s T :=
    sub_le_sub_left (min_le_min_right T h) _
  have := div_le_div_of_nonneg_left (by norm_num [N] : (0 : ℚ) ≤ N^3) pos bd
  unfold value
  linarith

/-- Even paying the full deletion cost gives a positive total
change for one low-scoring challenge. -/
theorem pays {s : ℚ} (h : 0 ≤ s) (hl : s+1 ≤ T) :
    1 ≤ (N-s) * (value (s+1) - value s) - value s := by
  have low : s ≤ T := by linarith
  have a : 0 < N-s := by unfold N T at *; linarith
  have b : 0 < N-(s+1) := by unfold N T at *; linarith
  have up : (N-s)*(N-(s+1)) ≤ N*N := by
    exact mul_le_mul (by linarith) (by linarith) b.le (by norm_num [N])
  have lb : N ≤ N^3 / ((N-s)*(N-(s+1))) := by
    rw [le_div_iff₀ (mul_pos a b)]
    calc
      _ ≤ N*(N*N) := mul_le_mul_of_nonneg_left up (by norm_num [N])
      _ = N^3 := by ring
  have id : (N-s) * (value (s+1) - value s) - value s =
      N^3 / ((N-s)*(N-(s+1))) + N - 2*s := by
    unfold value
    rw [min_eq_left hl, min_eq_left low]
    field_simp
    <;> ring
  rw [id]
  have : 1 ≤ N-s := by unfold N T at *; linarith
  linarith

/-- One very high score costs less than four times the square of
the block length. -/
theorem cap {s : ℚ} (h : s ≤ N) : value s ≤ 4*N^2 := by
  have m := marginal h
  have top : value N ≤ 4*N^2 := by norm_num [value, N, T, min_def]
  linarith

/-- For a fixed site, high-score deletion masks taken at that site
have a positive Johnson gap. -/
theorem highCount {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    (hn : Fintype.card X = 1073741824) (S : I → Finset X)
    (lo : ∀ i, 759250125 ≤ (S i).card)
    (overlap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 536870911) :
    Fintype.card I ≤ 1073741824 := by
  rcases isEmpty_or_nonempty I with hem|hne
  · simp
  have q := ArkLib.Coverage.card_mul_sq_le_of_agreement S _ _ lo overlap
  rw [hn] at q
  norm_num at q
  omega

/-- There is an improving site if all except a small exceptional
set of labels earn at least one unit in total across the sites. -/
theorem improving {I X : Type*} [Fintype I] [Fintype X]
    (gain : I → X → ℚ) (E : Finset I)
    (small : (E.card : ℚ) ≤ N^2+1)
    (many : 77000000000000000000000000000000000000 ≤ (Fintype.card I : ℚ))
    (normal : ∀ i ∉ E, 1 ≤ ∑ x, gain i x)
    (cheap : ∀ i ∈ E, -(4*N^2) ≤ ∑ x, gain i x) :
    ∃ x, 0 < ∑ i, gain i x := by
  classical
  by_contra hn
  have h (x : X) : ∑ i, gain i x ≤ 0 := le_of_not_gt (fun he => hn ⟨x, he⟩)
  have nonpos : ∑ i, ∑ x, gain i x ≤ 0 := by
    rw [sum_comm]
    exact sum_nonpos fun x _ => h x
  have total : ∑ i, (1 - if i ∈ E then 4*N^2+1 else 0) ≤ ∑ i, ∑ x, gain i x := by
    apply sum_le_sum
    intro i _
    by_cases he : i ∈ E
    · rw [ite_eq_left he]
      linarith [cheap i he]
    · rw [ite_eq_right he, sub_zero]
      exact normal i he
  rw [sum_sub_distrib, ← sum_filter] at total
  have filt : univ.filter (fun i => i ∈ E) = E := by ext; simp
  rw [filt] at total
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  unfold N at *
  linarith

/-- Sharp numerical conversion from the weighted total to a
count, at the smaller of the two agreement thresholds. -/
theorem retained (m l : ℚ) (hm : 0 < m)
    (budget : m * value 553650579 ≤ l * value N) :
    60468*m < 100000*l := by
  norm_num [value, N, T, min_def] at budget
  linarith

end ProximityGap.McaScorePotential

#print axioms ProximityGap.McaScorePotential.marginal
#print axioms ProximityGap.McaScorePotential.pays
#print axioms ProximityGap.McaScorePotential.cap
#print axioms ProximityGap.McaScorePotential.highCount
#print axioms ProximityGap.McaScorePotential.improving
#print axioms ProximityGap.McaScorePotential.retained
