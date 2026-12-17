/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Recovering dyadic data by a weighted sum of permutations

A family of commuting operators of 2-power order over a field of characteristic
two has a particularly simple inversion rule. This gives the residue-field
step of the logarithmic derivative argument in `list-cyclic-inverse.md`.
-/

set_option autoImplicit false
namespace ProximityGap.ListDyadicSample
open Finset
variable {K V I : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

variable [Nontrivial V]

/-- The weighted operator itself has a scalar dyadic power. -/
theorem weighted_power (s : Finset I) (c : I → K) (T : I → Module.End K V) (d : ℕ)
    (comm : ∀ i j, Commute (T i) (T j))
    (order : ∀ i, T i ^ (2 ^ d) = 1) :
    (∑ i ∈ s, c i • T i) ^ (2 ^ d) =
      (∑ i ∈ s, c i) ^ (2 ^ d) • (1 : Module.End K V) := by
  let : CharP (Module.End K V) 2 :=
    charP_of_injective_algebraMap ((algebraMap K (Module.End K V)).injective) 2
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : Commute (c i • T i) (∑ j ∈ s, c j • T j) :=
      Commute.sum_right _ _ _ (fun j _ => ((comm i j).smul_left _).smul_right _)
    rw [sum_insert hi, sum_insert hi, add_pow_char_pow_of_commute 2 d hc,
      smul_pow, order, ih, add_pow_char_pow, add_smul]

/-- A nonzero total weight therefore makes the measurement injective. -/
theorem weighted_injective (s : Finset I) (c : I → K) (T : I → Module.End K V) (d : ℕ)
    (comm : ∀ i j, Commute (T i) (T j))
    (order : ∀ i, T i ^ (2 ^ d) = 1)
    (total : ∑ i ∈ s, c i ≠ 0) :
    Function.Injective (∑ i ∈ s, c i • T i : Module.End K V) := by
  intro x y h
  let A : Module.End K V := ∑ i ∈ s, c i • T i
  have hxy : (A ^ (2 ^ d)) x = (A ^ (2 ^ d)) y := by
    have pos : 0 < 2 ^ d := by positivity
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg (A ^ n) h
  rw [show A ^ (2 ^ d) = _ from weighted_power s c T d comm order,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
    one_apply_eq_self] at hxy
  exact smul_right_injective V (pow_ne_zero (2 ^ d) total) hxy

omit [CharP K 2] in
/-- The geometric weights of the odd exponents have nonzero sum whenever
the evaluation point is nonzero and off the grid. -/
theorem odd_total (z : K) (m : ℕ) (nz : z ≠ 0) (off : z ^ (2 * m) ≠ 1) :
    ∑ i ∈ range m, z ^ (2 * i + 1) ≠ 0 := by
  intro h
  have eq : (∑ i ∈ range m, (z ^ 2) ^ i) * z = 0 := by
    simpa only [sum_mul, ← pow_mul, ← pow_succ] using h
  have e := (mul_eq_zero.mp eq).resolve_right nz
  have g := geom_sum_mul (z ^ 2) m
  rw [e, zero_mul, ← pow_mul] at g
  exact off (sub_eq_zero.mp g.symm)

/-- The odd part of a dyadic sample in residue characteristic two. -/
theorem odd_injective (z : K) (m d : ℕ) (nz : z ≠ 0) (off : z ^ (2 * m) ≠ 1)
    (T : ℕ → Module.End K V) (comm : ∀ i j, Commute (T i) (T j))
    (order : ∀ i, T i ^ (2 ^ d) = 1) :
    Function.Injective (∑ i ∈ range m, z ^ (2 * i + 1) • T i : Module.End K V) :=
  weighted_injective _ _ _ d comm order (odd_total z m nz off)

#print axioms weighted_power
#print axioms weighted_injective
#print axioms odd_total
#print axioms odd_injective
end ProximityGap.ListDyadicSample
