/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # How many positive spectral contributions survive two cuts?

The four-cycle comparison supplies coefficients t and eigenvalues l.
In this lemma the orbit energy bound is an input. No representation
theory or asymptotic incidence estimate is assumed in the definitions.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.PaleyActiveTypes
variable {ι : Type*}

set_option maxHeartbeats 600000 in
theorem many (I : Finset ι) (t l : ι → ℝ) (S η D E : ℝ)
    (hs : 0 ≤ S) (he : 0 ≤ η) (hd : 0 ≤ D)
    (ht : ∑ j ∈ I, |t j| ≤ 1)
    (hsize : (I.card : ℝ)*η ≤ S/4)
    (htotal : S ≤ ∑ j ∈ I, l j*t j)
    (henergy : D * (∑ j ∈ I, (l j*t j)^2) ≤ E) :
    ∃ J : Finset ι, J ⊆ I ∧
      (∀ j ∈ J, S/4 ≤ |l j| ∧ η ≤ l j*t j) ∧
      S/2 ≤ ∑ j ∈ J, l j*t j ∧ D*S^2 ≤ 4*J.card*E := by
  classical
  let good := fun j => S/4 ≤ |l j| ∧ η ≤ l j*t j
  let J := I.filter good
  have hj : J ⊆ I := filter_subset _ _
  have step (j : ι) :
      l j*t j ≤ (if good j then l j*t j else 0) + S/4 * |t j| + η := by
    by_cases hg : good j
    · rw [ite_eq_left hg]
      linarith only [he, mul_nonneg (show 0 ≤ S/4 by positivity) (abs_nonneg (t j))]
    rw [ite_eq_right hg]
    by_cases hl : S/4 ≤ |l j|
    · have hlt : l j*t j < η := lt_of_not_ge (fun h => hg ⟨hl,h⟩)
      linarith only [hlt, mul_nonneg (show 0 ≤ S/4 by positivity) (abs_nonneg (t j))]
    have hv := mul_le_mul_of_nonneg_right (le_of_not_ge hl) (abs_nonneg (t j))
    rw [← abs_mul] at hv
    linarith only [(abs_le.mp hv).2, he]
  have hsum := htotal.trans (sum_le_sum (s := I) fun i _ => step i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hkeep : S/2 ≤ ∑ j ∈ J, l j*t j := by
    unfold J
    linarith only [hsum,hsize,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ S/4)]
  refine ⟨J,hj,fun j h => (mem_filter.mp h).2,hkeep,?_⟩
  have cs : (∑ j ∈ J, l j*t j)^2 ≤ J.card * ∑ j ∈ J, (l j*t j)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun j => l j*t j)
  have sub := sum_le_sum_of_subset_of_nonneg hj
    (f := fun j => (l j*t j)^2) (fun _ _ _ => sq_nonneg _)
  have hsq := (pow_le_pow_left₀ (by positivity) hkeep 2).trans cs
  calc
    _ = 4*D*(S/2)^2 := by ring
    _ ≤ 4*D*(J.card * ∑ j ∈ J, (l j*t j)^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4*J.card*(D*∑ j ∈ J, (l j*t j)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left sub hd).trans henergy) (by positivity)

#print axioms many
end ProximityGap.PaleyActiveTypes
