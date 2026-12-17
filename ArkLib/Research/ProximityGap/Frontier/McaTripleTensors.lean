/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Testing message triples on the individual sources

A source imposes linear equations on maps from the span of all
residuals to the fiber coordinates. We calculate the simultaneous rank,
then the dimension cost of removing a set of targets and the exceptional
source budget for the two half-rate BLS scores.
-/

set_option autoImplicit false
namespace ProximityGap.McaTripleTensors
open Module

variable {K E D I : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup D] [Module K D]

/-- Two distinct beneficiaries give a single affine record fitting
all the values as soon as their triples with the other labels vanish. -/
theorem refit (t f : I → K) (S : Set I) (i j : I) (hne : t i ≠ t j)
    (test : ∀ l ∈ S, (t j - t l) * f i + (t l - t i) * f j +
      (t i - t j) * f l = 0) :
    ∃ u v : K, ∀ l ∈ S, f l = u + t l * v := by
  refine ⟨(t i * f j - t j * f i) / (t i - t j), (f i - f j) / (t i - t j), ?_⟩
  intro l hl
  have ne := sub_ne_zero.mpr hne
  field_simp
  linear_combination test l hl

/-- Restrict each evaluation of the output to the local residual space. -/
noncomputable def observe (U : I → Submodule K D) (e : I → E →ₗ[K] K) :
    (D →ₗ[K] E) →ₗ[K] (∀ i, U i →ₗ[K] K) where
  toFun A i := (e i).comp (A.comp (U i).subtype)
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp

/-- For a simultaneous test with a one-dimensional solution space,
the total number of independent equations is the dimension minus one. -/
theorem simultaneous {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (test : V →ₗ[K] W) (p : V) (ne : p ≠ 0) (zero : test p = 0)
    (unique : ∀ q, test q = 0 → ∃ c : K, c • p = q) :
    finrank K (LinearMap.range test) + 1 = finrank K V := by
  have eq : LinearMap.ker test = Submodule.span K {p} := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨unique q, ?_⟩
    rintro ⟨c, rfl⟩
    rw [map_smul, zero, smul_zero]
  have dim := test.finrank_range_add_finrank_ker
  rw [eq, finrank_span_singleton ne] at dim
  exact dim

/-- The rank of the triple tensor equations and the local capacity bound.
The rigidity input asks only that a transformation passing every local
test act as a single scalar on the whole residual span. -/
theorem tripleRank [Fintype I] [FiniteDimensional K E] [FiniteDimensional K D]
    (U : I → Submodule K D) (e : I → E →ₗ[K] K)
    (inc : D →ₗ[K] E) (ne : inc ≠ 0)
    (hit : ∀ i, ∀ w ∈ U i, e i (inc w) = 0)
    (rigid : ∀ A : D →ₗ[K] E, (∀ i, ∀ w ∈ U i, e i (A w) = 0) →
      ∃ c : K, c • inc = A) :
    finrank K (LinearMap.range (observe U e)) + 1 = finrank K D * finrank K E ∧
      finrank K D * finrank K E ≤ (∑ i, finrank K (U i)) + 1 := by
  have zero : observe U e inc = 0 := by
    funext i
    apply LinearMap.ext
    exact fun w => hit i w w.property
  have eq := simultaneous (observe U e) inc ne zero (by
    intro A h
    apply rigid
    intro i w hw
    exact DFunLike.congr_fun (congrFun h i) (⟨w, hw⟩ : U i))
  rw [finrank_linearMap] at eq
  refine ⟨eq, ?_⟩
  have le := (LinearMap.range (observe U e)).finrank_le
  rw [finrank_pi_fintype] at le
  simp only [finrank_linearMap_self] at le
  exact eq ▸ Nat.add_le_add_right le 1

/-- The number of sites with an active triple has a gap at the
fiber size. In rank one every active site is a common zero. -/
theorem activeGap (r d m : ℕ) (pos : 0 < r) (le : r ≤ d)
    (capacity : d * r ≤ m * (r - 1) + (d - r) + 1)
    (roots : r = 1 → m ≤ d - 1) (needed : d ≤ m + 1) :
    (r = 1 ∧ m + 1 = d) ∨ d + 1 ≤ m := by
  by_cases h : r = 1
  · specialize roots h
    omega
  right
  by_contra! hm
  have a := Nat.mul_le_mul_right (r - 1) (show m ≤ d by omega)
  have b : d * (r - 1) + d = d * r := by
    rw [← Nat.mul_succ, show (r - 1).succ = r by omega]
  omega

/-- Counting the costs of matching a line at each target and source.
A shared site is charged twice, once for values and once for derivatives. -/
theorem removeTargets (h b R c : ℕ) (hr : 0 < R)
    (cost : h * R ≤ 1 + (h + b) * (R - 1) + c) :
    h ≤ 1 + c + b * (R - 1) := by
  have eq : h * (R - 1) + h = h * R := by
    rw [← Nat.mul_succ, show (R - 1).succ = R by omega]
  rw [Nat.add_mul] at cost
  omega

/-- The determinant order at a quotient value may be charged once
for each physical source there. -/
theorem weightedMinor (A k J n R b : ℕ) (size : A = k + J)
    (sub : b ≤ J) (grid : A ≤ n)
    (orders : (R + 2) * (A - b) ≤ R * k + 2 * (n - b)) :
    R * (J - b) ≤ 2 * (n - A) := by
  have e : A - b = k + (J - b) := by omega
  rw [Nat.add_mul, e, Nat.mul_add] at orders
  omega

/-- Thresholds for both BLS scores with arbitrary choices of the sources. -/
theorem bls (h b R c J : ℕ) (lo : 16779667 ≤ J)
    (dim : R * (J - b) ≤ 2 * (536870912 - J))
    (cost : h ≤ 1 + c + b * (R - 1)) (common : c ≤ b) :
    (b ≤ 2450 → h ≤ 1 + c + 60 * b ∧ h ≤ 149451) ∧
    (b ≤ 67000 → h ≤ 1 + c + 61 * b ∧ h ≤ 4154001) := by
  constructor
  · intro hb
    have le := (Nat.mul_le_mul_left R (show 16777217 ≤ J - b by omega)).trans dim
    have q := Nat.mul_le_mul_left b (show R - 1 ≤ 60 by omega)
    omega
  · intro hb
    have le := (Nat.mul_le_mul_left R (show 16712667 ≤ J - b by omega)).trans dim
    have q := Nat.mul_le_mul_left b (show R - 1 ≤ 61 by omega)
    omega

end ProximityGap.McaTripleTensors

#print axioms ProximityGap.McaTripleTensors.refit
#print axioms ProximityGap.McaTripleTensors.simultaneous
#print axioms ProximityGap.McaTripleTensors.tripleRank
#print axioms ProximityGap.McaTripleTensors.activeGap
#print axioms ProximityGap.McaTripleTensors.removeTargets
#print axioms ProximityGap.McaTripleTensors.weightedMinor
#print axioms ProximityGap.McaTripleTensors.bls
