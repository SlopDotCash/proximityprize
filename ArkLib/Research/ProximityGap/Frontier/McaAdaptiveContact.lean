/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaQuotient
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Site-dependent truncations in the order-three MCA quotient

The local image spaces vary with the site. The global evaluation map need
not be surjective onto them. The arithmetic below uses the bounds computed
by the separate exact rank verifier.
-/

set_option autoImplicit false

namespace ProximityGap.McaAdaptiveContact
open Finset Module

/-- Give a site less weight if the product already has high contact there.
Subtraction in the natural numbers clips at zero. -/
theorem total_contact {ι : Type*} (I : Finset ι) (g : ι → ℕ) (m i b A δ γ : ℕ)
    (size : I.card = A) (bound : ∑ x ∈ I, g x ≤ δ+γ) :
    (m+i*b)*A - i*(δ+γ) ≤ ∑ x ∈ I, (m+i*b-i*g x) := by
  have h : (∑ _x ∈ I, (m+i*b)) ≤ ∑ x ∈ I, ((m+i*b-i*g x) + i*g x) := by
    apply sum_le_sum
    intro x _
    omega
  rw [sum_const, smul_eq_mul, size, Nat.mul_comm A, sum_add_distrib, ← mul_sum] at h
  have hi := Nat.mul_le_mul_left i bound
  omega

/-- A nonmultiple satisfying all site constraints exists whenever the sum of the
local codimensions fits in the available dimension. The sites can have different costs. -/
theorem adaptive_step_sum {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W U : ι → Type*)
    [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)] [∀ x, FiniteDimensional F (W x)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module F (U x)] [∀ x, FiniteDimensional F (U x)]
    (E : ∀ x, V →ₗ[F] W x) (G : ∀ x, U x →ₗ[F] W x)
    (B : Submodule F V) (inj : ∀ x, Function.Injective (G x))
    (surplus : finrank F B + ∑ x, finrank F (W x) <
      finrank F V + ∑ x, finrank F (U x)) :
    ∃ v : V, v ∉ B ∧ ∀ x, E x v ∈ LinearMap.range (G x) := by
  classical
  by_contra bad
  have all : ∀ v, LinearMap.pi E v ∈ LinearMap.range (LinearMap.piMap G) → v ∈ B := by
    intro v hv
    by_contra hvB
    obtain ⟨u, hu⟩ := hv
    exact bad ⟨v, hvB, fun x => ⟨u x, congrFun hu x⟩⟩
  have hj : Function.Injective (LinearMap.piMap G) := by
    intro a b hab
    funext x
    exact inj x (congrFun hab x)
  have hs := McaQuotient.step (LinearMap.pi E) (LinearMap.piMap G) hj B all
  rw [finrank_pi_fintype, finrank_pi_fintype] at hs
  omega

/-- Budget a common cost plus signed corrections on classes of sites. Corrections
can overlap when the pointwise inequality holds. The global budget only needs the
class sizes. This abstracts the local cost grouping in the companion binary proof
at 2101c2cec, PowerTotalProfileBudget6407.lean, to arbitrary finite families. -/
theorem adaptive_step_grouped {κ : Type*} [Fintype κ]
    {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W U : ι → Type*)
    [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)] [∀ x, FiniteDimensional F (W x)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module F (U x)] [∀ x, FiniteDimensional F (U x)]
    (E : ∀ x, V →ₗ[F] W x) (G : ∀ x, U x →ₗ[F] W x)
    (B : Submodule F V) (inj : ∀ x, Function.Injective (G x))
    (base : ℤ) (sites : κ → Finset ι) (adjustment : κ → ℤ)
    (localCost : ∀ x, (finrank F (W x) : ℤ) - finrank F (U x) ≤
      base + ∑ j, if x ∈ sites j then adjustment j else 0)
    (surplus : (finrank F B : ℤ) + Fintype.card ι * base +
      ∑ j, ((sites j).card : ℤ) * adjustment j < finrank F V) :
    ∃ v : V, v ∉ B ∧ ∀ x, E x v ∈ LinearMap.range (G x) := by
  apply adaptive_step_sum W U E G B inj
  have hc := sum_le_sum (s := univ) (fun x _ => localCost x)
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_add_distrib, sum_comm] at hc
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    nsmul_eq_mul] at hc
  omega

/-- Uniform per-site costs specialize the aggregate rank bound. -/
theorem adaptive_step {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (W U : ι → Type*)
    [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)] [∀ x, FiniteDimensional F (W x)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module F (U x)] [∀ x, FiniteDimensional F (U x)]
    (E : ∀ x, V →ₗ[F] W x) (G : ∀ x, U x →ₗ[F] W x)
    (B : Submodule F V) (inj : ∀ x, Function.Injective (G x))
    (C : ℕ) (localCost : ∀ x, finrank F (W x) ≤ C + finrank F (U x))
    (surplus : finrank F B + Fintype.card ι * C < finrank F V) :
    ∃ v : V, v ∉ B ∧ ∀ x, E x v ∈ LinearMap.range (G x) := by
  apply adaptive_step_sum W U E G B inj
  have hc := sum_le_sum (s := univ) (fun x _ => localCost x)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ] at hc
  omega

private def budget : ℕ :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2^128

/-- The last cut and the direct alternatives share the remaining space.
These charges and the finite search for the maxima are inputs. -/
theorem budgets :
    15419991253187846049450626861031377109 + 138582411414449646166030413154606400000
      + 92784954321164213341114511263747376 = budget ∧
    6827142402583220666872792796780769164 + 142361024559534085422424169808767506114
      + 4907020659841350339525191921353249207 = budget ∧
    8071521311049428646308882271101844538 + 145621237589669329224990477616443688233
      + 402428721239898557522794639355991714 = budget ∧
    2^30 - 486431268 + 1 = (587310557 : ℕ) ∧
    2^30 - 323163779 + 1 = (750578046 : ℕ) ∧
    2^30 - 214811215 + 1 = (858930610 : ℕ) := by decide

#print axioms total_contact
#print axioms adaptive_step_sum
#print axioms adaptive_step_grouped
#print axioms adaptive_step
#print axioms budgets

end ProximityGap.McaAdaptiveContact
