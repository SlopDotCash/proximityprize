/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Dual support counts on the common parameter line

These results check the rank comparison, the conversion of a single
distribution on flats into a weighted count, the joint loss inequality
and the two preliminary numerical exclusions. The geometric input and
the larger enumeration are in the accompanying proof and verifier.
-/

namespace ProximityGap.PrizeDualSupport

open Module Finset

/-- Relations supported on two sets live in the same annihilator. If
their intersection vanishes on the omitted coordinates, those coordinates
have rank at most the second relation space's codimension. -/
theorem omitted_rank {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    (C D U : Submodule K V) (f : C →ₗ[K] E)
    (hc : C ≤ U) (hd : D ≤ U)
    (hann : ∀ x : C, (x : V) ∈ D → f x = 0)
    (h : ℕ) (hcodim : finrank K U ≤ finrank K D + h) :
    finrank K (LinearMap.range f) ≤ h := by
  let i : (C ⊓ D : Submodule K V) →ₗ[K] C := Submodule.inclusion inf_le_left
  have hi : Function.Injective i := Submodule.inclusion_injective _
  have hle : LinearMap.range i ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (hann _ x.property.2)
  have hl := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hi] at hl
  have hr := f.finrank_range_add_finrank_ker
  have hu := Submodule.finrank_mono (sup_le hc hd)
  have hm := Submodule.finrank_sup_add_finrank_inf_eq C D
  omega

/-- Expansion by cubics forces a lower bound on the restricted rank. -/
theorem support_dimension {s w c t b l : ℕ} (hc : c = s + w)
    (ht : t = b + l) (hle : t ≤ c + 1)
    (hexp : s + 13 ≤ c + 4 - t + 4 * b) :
    9 + l ≤ w + 3 * b := by omega

/-- A loss of at most L is accounted for on every label at once.
Only excess losses need a supplementary count. -/
theorem joint_loss {ι : Type*} (S : Finset ι) (loss : ι → ℕ) (D L A : ℕ)
    (h : ∑ i ∈ S, (D - loss i) ≤ A) :
    S.card * (D - L) ≤ A + ∑ i ∈ S, (loss i - L) := by
  calc
    S.card * (D - L) = ∑ _i ∈ S, (D - L) := by simp
    _ ≤ ∑ i ∈ S, ((D - loss i) + (loss i - L)) := by
      apply Finset.sum_le_sum
      intro i _
      omega
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add_right h _

/-- A common counting measure on flats is enough. Here total is the
number of outcomes, mass is the number producing a particular flat,
v the supported dimension, and factor the binomial denominator times
the information-set bound. The cost may depend on the flat. -/
theorem weighted_flat_count {ι : Type*} (S : Finset ι)
    (mass cost v factor : ι → ℕ) (total bound : ℕ) (ht : 0 < total)
    (hm : ∑ i ∈ S, mass i ≤ total)
    (hv : ∀ i ∈ S, 0 < v i)
    (hprob : ∀ i ∈ S, v i * total ≤ factor i * mass i)
    (hprice : ∀ i ∈ S, factor i * cost i ≤ bound * v i) :
    ∑ i ∈ S, cost i ≤ bound := by
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ S, bound * mass i := by
      apply Finset.sum_le_sum
      intro i hi
      apply Nat.le_of_mul_le_mul_left _ (hv i hi)
      calc
        _ = cost i * (v i * total) := by ac_rfl
        _ ≤ cost i * (factor i * mass i) := Nat.mul_le_mul_left _ (hprob i hi)
        _ = factor i * cost i * mass i := by ac_rfl
        _ ≤ bound * v i * mass i := Nat.mul_le_mul_right _ (hprice i hi)
        _ = _ := by ac_rfl
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hm

def budget : ℕ := 154095187621958656428822154526901524485

/-- The extremal height includes equality at half the gap. -/
theorem height_cap {h c : ℕ} (hh : 12583044 ≤ 2 * h)
    (hc : c * h ≤ 524287869) : 6291522 ≤ h ∧ c ≤ 83 := by
  have hh' : 6291522 ≤ h := by omega
  have hu := (Nat.mul_le_mul_left c hh').trans hc
  omega

private def binom (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

private def cases (i : ℕ) : Bool :=
  let s := 61 + i
  decide (binom 136 s ≤ budget * (s + 1) ∧
    binom 141 s ≤ budget * binom (s + 2) 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Preliminary exclusions for a gap of at least three or a complete
message subspace of codimension at most one. -/
theorem preliminary {s : ℕ} (hl : 61 ≤ s) (hu : s ≤ 72) :
    Nat.choose 136 s ≤ budget * (s + 1) ∧
    Nat.choose 141 s ≤ budget * Nat.choose (s + 2) 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h : (List.range 12).all cases = true := by decide +kernel
  have hv := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  unfold cases at hv
  rw [Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.choose_eq_factorial_div_factorial (by omega)]
  exact of_decide_eq_true hv

#print axioms omitted_rank
#print axioms support_dimension
#print axioms joint_loss
#print axioms weighted_flat_count
#print axioms height_cap
#print axioms preliminary

end ProximityGap.PrizeDualSupport
