/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-! # Bounded polynomial coefficients on a coprime pair

The degree test and first kernel calculation for the
[moving quartic](../../../../docs/research/proximity-gap/half-quartet-velocities.md)
and [static triple](../../../../docs/research/proximity-gap/quarter-static-velocities.md).
No differential or geometric hypothesis is used.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.BinaryFormLowDegree

open Polynomial
variable {K : Type*} [Field K]

/-- Evaluation of a binary form in ascending first-coordinate order. -/
noncomputable def value (A B : K[X]) (d : ℕ) (c : ℕ → K[X]) : K[X] :=
  ∑ i ∈ Finset.range (d+1), c i * A^i * B^(d-i)

theorem value_zero (A B : K[X]) (c : ℕ → K[X]) : value A B 0 c = c 0 := by
  simp [value]

theorem value_succ (A B : K[X]) (d : ℕ) (c : ℕ → K[X]) :
    value A B (d+1) c = A * value A B d (fun i => c (i+1)) + c 0 * B^(d+1) := by
  unfold value
  rw [Finset.sum_range_succ', Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  · simp

private theorem first_dvd {A B a b : K[X]} {d : ℕ} (hab : IsCoprime A B)
    (hz : A * a + b * B^d = 0) : A ∣ b := by
  apply (hab.pow_right (n := d)).dvd_of_dvd_mul_right
  rw [eq_neg_of_add_eq_zero_right hz]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- Below the first row degree, no nonzero homogeneous relation is possible.
The second row may have arbitrary degree. -/
theorem independent {A B : K[X]} (hab : IsCoprime A B)
    (d : ℕ) (c : ℕ → K[X]) (hc : ∀ i ≤ d, (c i).natDegree < A.natDegree)
    (hz : value A B d c = 0) : ∀ i ≤ d, c i = 0 := by
  induction d generalizing c with
  | zero =>
    rw [value_zero] at hz
    intro i hi
    have : i = 0 := by omega
    rwa [this]
  | succ d ih =>
    rw [value_succ] at hz
    have h0 := eq_zero_of_dvd_of_natDegree_lt (first_dvd hab hz) (hc 0 (Nat.zero_le _))
    have ha : A ≠ 0 := by
      intro h
      have := hc 0 (Nat.zero_le _)
      simp [h] at this
    rw [h0, zero_mul, add_zero] at hz
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j => c (j+1)) (fun j hj => hc (j+1) (Nat.succ_le_succ hj))
        ((mul_eq_zero.mp hz).resolve_left ha) i (Nat.le_of_succ_le_succ hi)

private theorem with_carry {A B : K[X]} (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B.natDegree ≤ A.natDegree)
    (d t : ℕ) (c : ℕ → K[X]) (z : K[X]) (hzt : z.natDegree ≤ t)
    (hc : ∀ i ≤ d, (c i).natDegree ≤ A.natDegree + t)
    (hz : value A B d c + z * B^(d+1) = 0) :
    ∃ g : ℕ → K[X], g 0 = z ∧ g (d+1) = 0 ∧
      (∀ i ≤ d, c i + B * g i = A * g (i+1)) ∧
      ∀ i ≤ d+1, (g i).natDegree ≤ t := by
  induction d generalizing c z with
  | zero =>
    rw [value_zero, pow_one, mul_comm z B] at hz
    refine ⟨fun i => if i = 0 then z else 0, by simp, by simp, ?_, ?_⟩
    · intro i hi
      have h : i = 0 := by omega
      simp [h, hz]
    · intro i _
      by_cases h : i = 0 <;> simp [h, hzt]
  | succ d ih =>
    rw [value_succ] at hz
    let v := value A B d (fun i => c (i+1))
    have he : A * v + (c 0 + B*z) * B^(d+1) = 0 := by
      rw [← hz, pow_succ B (d+1)]
      unfold v
      ring
    obtain ⟨u, hu⟩ := first_dvd hab he
    have hut : u.natDegree ≤ t := by
      by_cases h : u = 0
      · simp [h]
      have hbound : (A*u).natDegree ≤ A.natDegree + t := by
        rw [← hu]
        exact natDegree_add_le_of_degree_le (hc 0 (Nat.zero_le _))
          (natDegree_mul_le.trans (Nat.add_le_add hb hzt))
      rw [natDegree_mul ha h] at hbound
      omega
    rw [hu, mul_assoc, ← mul_add] at he
    obtain ⟨g,hg0,hgend,hg,hgt⟩ := ih (fun j => c (j+1)) u hut
      (fun j hj => hc (j+1) (Nat.succ_le_succ hj)) ((mul_eq_zero.mp he).resolve_left ha)
    refine ⟨(Nat.casesOn · z g), rfl, hgend, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hu.trans (congrArg (A * ·) hg0.symm)
      | succ i => exact hg i (Nat.le_of_succ_le_succ hi)
    · intro i hi
      cases i with
      | zero => exact hzt
      | succ i => exact hgt i (Nat.le_of_succ_le_succ hi)

/-- Every bounded relation is a multiple of A V - B U. The quotient
coefficients are g 1 through g d and both extra endpoint coefficients vanish. -/
theorem kernel {A B : K[X]} (hab : IsCoprime A B) (ha : A ≠ 0)
    (hb : B.natDegree ≤ A.natDegree) (d t : ℕ) (c : ℕ → K[X])
    (hc : ∀ i ≤ d, (c i).natDegree ≤ A.natDegree + t) (hz : value A B d c = 0) :
    ∃ g : ℕ → K[X], g 0 = 0 ∧ g (d+1) = 0 ∧
      (∀ i ≤ d, c i + B * g i = A * g (i+1)) ∧
      ∀ i ≤ d+1, (g i).natDegree ≤ t := by
  exact with_carry hab ha hb d t c 0 (by simp) hc (by simp [hz])

#print axioms independent
#print axioms kernel

end ArkLib.ProximityGap.Frontier.BinaryFormLowDegree
