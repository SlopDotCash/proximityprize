/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HermiteLayers
import Mathlib.Tactic.Ring

/-!
# Simultaneous multiplicity at two distinct divisors

Group the degree filtration into blocks of size aγ. A spacing bound of
aγ/b at the first factor and γ at the second forces powers bj and aj
throughout block j. The rank input below is the quotient support bound
conditional on those two divisibilities, including block zero.
-/

namespace ProximityGap.UnequalPowers

open Finset HermiteLayers

variable {ι : Type*}

/-- Extract both multiplicities from the same deficit. -/
theorem orders {a b γ s j u v : ℕ} (hb : 0 < b)
    (deficit : j * (a * γ) < s)
    (first : b * s ≤ a * γ * u) (second : s ≤ γ * v) :
    b * j ≤ u ∧ a * j ≤ v := by
  constructor
  · have h : a * γ * (b * j) < a * γ * u := by
      calc
        _ = b * (j * (a * γ)) := by ring
        _ < b * s := Nat.mul_lt_mul_of_pos_left deficit hb
        _ ≤ _ := first
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h)
  · have h : γ * (a * j) < γ * v := by
      calc
        _ = j * (a * γ) := by ring
        _ < s := deficit
        _ ≤ _ := second
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h)

/-- The quotient rank bound only needs to be shown for columns in
which the two required multiplicities have already been established. -/
theorem joint (S : Finset ι) (δ u v : ι → ℕ) (z : ℕ → ℕ)
    {a b γ M K : ℕ} (hb : 0 < b) (endBlock : M ≤ K * (a * γ))
    (first : ∀ i ∈ S, b * (M - δ i) ≤ a * γ * u i)
    (second : ∀ i ∈ S, M - δ i ≤ γ * v i)
    (quotient : ∀ j < K,
      (∀ i ∈ S, δ i < M - j * (a * γ) → b * j ≤ u i ∧ a * j ≤ v i) →
      below S δ (M - j * (a * γ)) ≤ z j) :
    (∑ i ∈ S, (M - δ i)) ≤ a * γ * ∑ j ∈ range K, z j := by
  have major : (∑ j ∈ range K, below S δ (M - j * (a * γ))) ≤ ∑ j ∈ range K, z j := by
    refine sum_le_sum fun j hj => quotient j (mem_range.mp hj) ?_
    intro i hi h
    exact orders hb (by omega) (first i hi) (second i hi)
  have h := layers S δ M (a * γ) K
  simp only [Nat.sub_eq_zero_of_le endBlock, Nat.zero_sub, sum_const_zero, Nat.add_zero] at h
  exact h.trans (Nat.mul_le_mul_left _ major)

/-- A strict surplus forces a witness beating the proposed first spacing. -/
theorem witness (S : Finset ι) (δ u v : ι → ℕ) (z : ℕ → ℕ)
    {a b γ M K : ℕ} (hb : 0 < b) (endBlock : M ≤ K * (a * γ))
    (second : ∀ i ∈ S, M - δ i ≤ γ * v i)
    (quotient : ∀ j < K,
      (∀ i ∈ S, δ i < M - j * (a * γ) → b * j ≤ u i ∧ a * j ≤ v i) →
      below S δ (M - j * (a * γ)) ≤ z j)
    (strict : a * γ * (∑ j ∈ range K, z j) < ∑ i ∈ S, (M - δ i)) :
    ∃ i ∈ S, a * γ * u i < b * (M - δ i) := by
  by_contra h
  apply (Nat.not_lt_of_le (joint S δ u v z hb endBlock _ second quotient)) strict
  exact fun i hi => Nat.le_of_not_lt fun hlt => h ⟨i, hi, hlt⟩

/-- The three strict tests in the half-rate list census, given the
positive-layer sums from the lattice counts. -/
theorem half {Z S : ℕ} (unshifted : Z ≤ 10^24)
    (surplus : 148137523717940591390806672984348394 ≤ S) :
    2 * 185129093 * (Z + 375372041572029068181477459) < S ∧
    4 * 185129093 * (Z + 191991588753357222516614004) < S ∧
    6 * 185129093 * (Z + 126551967470140524838187603) < S := by
  omega

#print axioms orders
#print axioms joint
#print axioms witness
#print axioms half

end ProximityGap.UnequalPowers
