/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete trace and signed energy at the branch points

Finite identities and optimization used after applying the periodic Schur inequality
to half a signed column sum. The input multiplicity inequality is an explicit
hypothesis. This module does not formalize the Schur polynomial argument.
-/

namespace ProximityGap.PaleyBranchEnergy

open Finset

variable {ι : Type*}

/-- Keep the full upper tail when rewriting the multiplicity budget. The row set
consists of the points off the branch locus. The sign encodes parity. -/
theorem split_budget (S : Finset ι) (u s : ι → ℤ) (p k m E : ℤ)
    (hs : ∀ i ∈ S, (s i) ^ 2 = 1) (hc : (S.card : ℤ) = p + 1 - k)
    (he : E + ∑ i ∈ S, (u i) ^ 2 = p * k)
    (hb : ∑ i ∈ S, max 0 ((m + s i) ^ 2 - (u i) ^ 2) ≤ (p - 1) * (m ^ 2 - 1)) :
    E + (∑ i ∈ S, max 0 ((u i) ^ 2 - (m + s i) ^ 2)) + 2 * m * (∑ i ∈ S, s i) ≤
      (k - 2) * (p + m ^ 2) + k := by
  have hpt (i : ι) (hi : i ∈ S) :
      max 0 ((m + s i) ^ 2 - (u i) ^ 2) =
        (m ^ 2 + 1) + 2 * m * s i - (u i) ^ 2 + max 0 ((u i) ^ 2 - (m + s i) ^ 2) := by
    have h := hs i hi
    rcases le_total ((m + s i) ^ 2) ((u i) ^ 2) with hl | hl
    · rw [max_eq_left (sub_nonpos.mpr hl), max_eq_right (sub_nonneg.mpr hl)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hl), max_eq_left (sub_nonpos.mpr hl)]
      linarith
  rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const,
    nsmul_eq_mul, hc, ← mul_sum] at hb
  linarith only [hb, he]

/-- Sum the energy over all ways to flip one column. There is one zero per row. -/
theorem flip_energy (B A : Finset ι) (c : ι → ι → ℤ) (k : ℤ)
    (hb : (B.card : ℤ) = k) (ha : (A.card : ℤ) = k)
    (hc : ∀ i ∈ B, ∑ j ∈ A, (c i j) ^ 2 = k - 1) :
    ∑ j ∈ A, ∑ i ∈ B, ((∑ t ∈ A, c i t) - 2 * c i j) ^ 2 =
      (k - 4) * (∑ i ∈ B, (∑ j ∈ A, c i j) ^ 2) + 4 * k * (k - 1) := by
  rw [sum_comm]
  have hrow (i : ι) (hi : i ∈ B) :
      ∑ j ∈ A, ((∑ t ∈ A, c i t) - 2 * c i j) ^ 2 =
        (k - 4) * (∑ t ∈ A, c i t) ^ 2 + 4 * (k - 1) := by
    let v := ∑ t ∈ A, c i t
    have hterm (j : ι) : (v - 2 * c i j) ^ 2 = v ^ 2 - (4 * v) * c i j + 4 * (c i j) ^ 2 := by ring
    change ∑ j ∈ A, (v - 2 * c i j) ^ 2 = (k - 4) * v ^ 2 + 4 * (k - 1)
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ha, ← mul_sum,
      ← mul_sum, hc i hi]
    unfold v
    ring
  rw [sum_congr rfl hrow, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hb]
  ring

/-- Discretize the optimum at a positive odd integer, including the endpoint
where the trace is zero. -/
theorem odd_near (p k T : ℤ) (hk : 4 ≤ k) (ht : 0 ≤ T) (ht' : T ≤ p + 1 - k) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ p - k + 2 ∧ m % 2 = 1 ∧
      -(k - 2) ≤ (k - 2) * m - T ∧ (k - 2) * m - T ≤ k - 2 := by
  let d := 2 * (k - 2)
  let q := T / d
  have hd : 0 < d := by unfold d; omega
  have hq : 0 ≤ q := Int.ediv_nonneg ht hd.le
  have hrem : 0 ≤ T - d * q ∧ T - d * q < d := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg T hd.ne', Int.emod_lt_of_pos T hd⟩
  unfold d at hrem
  refine ⟨2 * q + 1, by omega, ?_, by omega, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ k - 4 by omega) hq]
  · linarith
  · linarith

/-- A positive excess in the signed energy reduces the squared complete trace.
The hypothesis is the family of budgets after orienting the sign product by
averaging single flips. -/
theorem optimize (p k T E : ℤ) (hk : 4 ≤ k) (ht : 0 ≤ T) (ht' : T ≤ p + 1 - k)
    (h : ∀ m : ℤ, 1 ≤ m → m ≤ p - k + 2 → m % 2 = 1 →
      (k - 4) * E + 4 * k * (k - 1) + 2 * m * k * T ≤ k * ((k - 2) * (p + m ^ 2) + k)) :
    k * T ^ 2 + (k - 2) * (k - 4) * (E - k * (k - 1)) ≤ k * (k - 2) ^ 2 * (p + 1 - k) := by
  obtain ⟨m, hm, hm', hodd, hlo, hhi⟩ := odd_near p k T hk ht ht'
  have hd := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have h₁ := mul_le_mul_of_nonneg_left (h m hm hm' hodd) (show 0 ≤ k - 2 by omega)
  have h₂ := mul_nonneg (show 0 ≤ k by omega) hd
  linarith only [h₁, h₂]


/-- Using both neighboring odd thresholds sharpens the coefficient from k-4 to k-3.
Here e is the excess over the random signing mean and a is the error in the
unflipped threshold after scaling by k-2. -/
theorem two_thresholds (p k T e a : ℤ) (hk : 4 ≤ k) (he : 0 ≤ e)
    (ha : 0 ≤ a) (ha' : a ≤ 2 * (k - 2))
    (h : T ^ 2 + (k - 2) * e ≤ (k - 2) ^ 2 * (p - k) + a ^ 2)
    (h' : k * T ^ 2 + (k - 2) * (k - 4) * e ≤
      k * (k - 2) ^ 2 * (p - k) + k * (2 * (k - 2) - a) ^ 2) :
    k * T ^ 2 + (k - 2) * (k - 3) * e ≤ k * (k - 2) ^ 2 * (p + 1 - k) := by
  have hk' : 0 ≤ k := by omega
  have h₁ := mul_le_mul_of_nonneg_left h hk'
  by_cases hle : a ≤ k - 2
  · have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hle 2) hk'
    have h₃ := mul_nonneg (show 0 ≤ k - 2 by omega) he
    linarith only [h₁, h₂, h₃]
  · have h₂ := mul_nonneg hk' (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hle))
      (sub_nonneg.mpr ha'))
    linarith only [h₁, h', h₂]

#print axioms two_thresholds
#print axioms split_budget
#print axioms flip_energy
#print axioms optimize

end ProximityGap.PaleyBranchEnergy
