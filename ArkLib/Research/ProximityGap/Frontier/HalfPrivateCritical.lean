/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The common obstruction for three private critical fibers

See [the written argument](../../../../docs/research/proximity-gap/half-private-critical.md).
The only external input scalar is the bounded-degree Wronskian criterion
ProximityGap.PowerPencilCurveCount.scalar_of_wronskian, with its characteristic
hypothesis discharged at the application.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.HalfPrivateCritical
open Polynomial
variable {K : Type*} [Field K]

def obstruction (A B N D : K[X]) : K[X] :=
  D*N*(N-D)*wronskian B A -
    wronskian D N*(D*A^2 + ((N-D)+(N-D))*A*B - N*B^2)

def topRow (A B N D : K[X]) := (A*D+N*B)*(N-D)^2
def botRow (A B N D : K[X]) := (A*D+(N-(D+D))*B)*N^2

set_option maxHeartbeats 1200000 in
theorem first_integral (A B N D : K[X]) :
    wronskian (botRow A B N D) (topRow A B N D) =
      -2*D*N*(N-D)*obstruction A B N D := by
  simp only [botRow, topRow, obstruction, wronskian, pow_two,
    derivative_mul, map_add, map_sub]
  ring

private theorem small_coeff {A B u v : K[X]} (hab : IsCoprime A B)
    (h : A*u+B*v=0) (hu : u.natDegree < B.natDegree) : u=0 := by
  apply eq_zero_of_dvd_of_natDegree_lt _ hu
  apply hab.symm.dvd_of_dvd_mul_left
  rw [eq_neg_of_add_eq_zero_left h]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem obstruction_ne {A B N D : K[X]} {m r : ℕ}
    (scalar : ∀ P Q : K[X], Q ≠ 0 → P.natDegree ≤ m+3*r →
      Q.natDegree ≤ m+3*r → wronskian P Q = 0 → ∃ c : K, P = C c*Q)
    (htwo : (2 : K[X]) ≠ 0) (hab : IsCoprime A B)
    (ha : A.natDegree ≤ m) (hb : B.natDegree = m)
    (hn : N.natDegree ≤ r) (hd : D.natDegree ≤ r) (hm : 3*r < m)
    (hnz : N ≠ 0) (hdz : D ≠ 0) (hne : N-D ≠ 0) :
    obstruction A B N D ≠ 0 := by
  have hbz : B ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hb
    omega
  have hnd := natDegree_sub_le_of_le hn hd
  have hndd := natDegree_sub_le_of_le hn (natDegree_add_le_of_le hd hd)
  have had := natDegree_mul_le_of_le ha hd
  have hp : (topRow A B N D).natDegree ≤ m+3*r :=
    (natDegree_mul_le_of_le (natDegree_add_le_of_le had (natDegree_mul_le_of_le hn hb.le))
      (natDegree_pow_le_of_le 2 hnd)).trans (by omega)
  have hq : (botRow A B N D).natDegree ≤ m+3*r :=
    (natDegree_mul_le_of_le (natDegree_add_le_of_le had (natDegree_mul_le_of_le hndd hb.le))
      (natDegree_pow_le_of_le 2 hn)).trans (by omega)
  have hqz : botRow A B N D ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero 2 hnz)
    intro he
    rw [mul_comm (N-(D+D)) B] at he
    exact hdz (small_coeff hab he (by omega))
  intro h
  have hw := first_integral A B N D
  rw [h, mul_zero] at hw
  obtain ⟨c,hc⟩ := scalar _ _ hqz hp hq (by rw [← wronskian_neg_eq,hw,neg_zero])
  have rel : A*(D*((N-D)^2-C c*N^2)) +
      B*(N*(N-D)^2-C c*(N-(D+D))*N^2)=0 := by
    unfold topRow botRow at hc
    linear_combination hc
  have hsmall := natDegree_mul_le_of_le hd (natDegree_sub_le_of_le
    (natDegree_pow_le_of_le 2 hnd) ((natDegree_C_mul_le c _).trans
      (natDegree_pow_le_of_le 2 hn)))
  have hu := small_coeff hab rel (by omega)
  rw [hu,mul_zero,zero_add] at rel
  have hv := (mul_eq_zero.mp rel).resolve_left hbz
  have hw' := (mul_eq_zero.mp hu).resolve_left hdz
  apply (mul_ne_zero (mul_ne_zero htwo hdz) (pow_ne_zero 2 hne))
  linear_combination hv - (N-(D+D))*hw'

theorem wronskian_degree {A B : K[X]} {m : ℕ}
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) (hm : 0 < m) :
    (wronskian A B).natDegree ≤ 2*m-2 := by
  by_cases hw : wronskian A B = 0
  · simp [hw]
  have h := natDegree_wronskian_lt_add hw
  by_cases hdeg : A.natDegree = m ∧ B.natDegree = m
  · obtain ⟨h₁,h₂⟩ := hdeg
    have hbz : B ≠ 0 := by intro he; rw [he,natDegree_zero] at h₂; omega
    let c := A.leadingCoeff / B.leadingCoeff
    have hz : (A-C c*B).coeff m = 0 := by
      rw [coeff_sub, coeff_C_mul, ← h₁, coeff_natDegree, h₁, ← h₂, coeff_natDegree]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hbz)).symm
    have hlt : (A-C c*B).natDegree < m := by
      have := natDegree_sub_le_of_le ha ((natDegree_C_mul_le c B).trans hb)
      by_contra hn
      have he : (A-C c*B).natDegree = m := by omega
      rw [← he, coeff_natDegree] at hz
      rw [leadingCoeff_eq_zero.mp hz, natDegree_zero] at he
      omega
    have heq : wronskian (A-C c*B) B = wronskian A B := by
      simp only [wronskian, map_sub, derivative_mul, derivative_C]
      ring
    rw [← heq] at hw ⊢
    have := natDegree_wronskian_lt_add hw
    omega
  · omega

theorem obstruction_degree {A B N D : K[X]} {m r : ℕ}
    (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m)
    (hn : N.natDegree ≤ r) (hd : D.natDegree ≤ r) (hm : 0 < m) (hr : 0 < r) :
    (obstruction A B N D).natDegree ≤ 2*m+3*r-2 := by
  have hnd := natDegree_sub_le_of_le hn hd
  have h₁ := natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le hd hn) hnd) (wronskian_degree hb ha hm)
  have h₂ := natDegree_mul_le_of_le (wronskian_degree hd hn hr)
    (natDegree_sub_le_of_le (natDegree_add_le_of_le
      (natDegree_mul_le_of_le hd (natDegree_pow_le_of_le 2 ha))
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
        (natDegree_add_le_of_le hnd hnd) ha) hb))
      (natDegree_mul_le_of_le hn (natDegree_pow_le_of_le 2 hb)))
  exact (natDegree_sub_le_of_le h₁ h₂).trans (by omega)

/-- The three derivative tests followed by the three marked coincidences. -/
def Contact (A B N D : K[X]) (x : K) : Prop :=
  (A.eval x = 0 ∧ D.eval x * (D.eval x-N.eval x)*A.derivative.eval x =
    (wronskian D N).eval x*B.eval x) ∨
  (B.eval x = 0 ∧ N.eval x * (N.eval x-D.eval x)*B.derivative.eval x =
    -(wronskian D N).eval x*A.eval x) ∨
  (A.eval x = B.eval x ∧ D.eval x*N.eval x*(A.derivative.eval x-B.derivative.eval x) =
    (wronskian D N).eval x*B.eval x) ∨
  (A.eval x = 0 ∧ N.eval x = 0) ∨ (B.eval x = 0 ∧ D.eval x = 0) ∨
  (A.eval x = B.eval x ∧ N.eval x = D.eval x)

theorem contact_root {A B N D : K[X]} {x : K} (h : Contact A B N D x) :
    (obstruction A B N D).eval x = 0 := by
  unfold obstruction
  rw [show wronskian B A = B*A.derivative-B.derivative*A from rfl]
  simp only [eval_sub,eval_mul,eval_add,eval_pow]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁]
    linear_combination -N.eval x * B.eval x * h₂
  · rw [h₁]
    linear_combination -D.eval x * A.eval x * h₂
  · rw [h₁]
    linear_combination (N.eval x-D.eval x)*B.eval x*h₂
  all_goals rw [h₁,h₂]; ring

theorem contact_bound {A B N D : K[X]} {m r : ℕ}
    (scalar : ∀ P Q : K[X], Q ≠ 0 → P.natDegree ≤ m+3*r →
      Q.natDegree ≤ m+3*r → wronskian P Q = 0 → ∃ c : K, P = C c*Q)
    (htwo : (2 : K[X]) ≠ 0) (hab : IsCoprime A B)
    (ha : A.natDegree ≤ m) (hb : B.natDegree = m)
    (hn : N.natDegree ≤ r) (hd : D.natDegree ≤ r) (hm : 3*r < m) (hr : 0 < r)
    (hnz : N ≠ 0) (hdz : D ≠ 0) (hne : N-D ≠ 0)
    (S : Finset K) (hs : ∀ x ∈ S, Contact A B N D x) :
    S.card ≤ 2*m+3*r-2 := by
  have hne' := obstruction_ne scalar htwo hab ha hb hn hd hm hnz hdz hne
  refine le_trans (card_le_degree_of_subset_roots (p := obstruction A B N D) ?_)
    (obstruction_degree ha hb.le hn hd (by omega) hr)
  intro x hx
  exact (mem_roots hne').mpr (contact_root (hs x hx))

#print axioms first_integral
#print axioms obstruction_ne
#print axioms contact_bound

end ProximityGap.HalfPrivateCritical
