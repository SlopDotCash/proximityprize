/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Fixed-challenge rigidity of third-order equations

At an agreement site the first variation preserves local contact whenever
its value is zero there. A triple commutator transfers all these contacts
to the product of the separant and any solution of the linearized equation.
The interpolation degree then forces the solution to be zero.
-/
set_option autoImplicit false
namespace ProximityGap.McaThirdTangent
open Polynomial

variable {F : Type*} [Field F]

/-- Linearization at a fixed challenge, in a message direction `Q`. -/
noncomputable def tangent (A B J S Q : F[X]) : F[X] :=
  A * Q + B * derivative Q + J * derivative (derivative Q) +
    S * derivative (derivative (derivative Q))

/-- Commuting three times with multiplication by a local parameter leaves only
six times the leading coefficient. -/
theorem commutator (A B J S Q : F[X]) (x : F) :
    tangent A B J S ((X - C x) * ((X - C x) * ((X - C x) * Q))) -
        3 * (X - C x) * tangent A B J S ((X - C x) * ((X - C x) * Q)) +
        3 * (X - C x)^2 * tangent A B J S ((X - C x) * Q) -
        (X - C x)^3 * tangent A B J S Q = 6 * (S * Q) := by
  simp only [tangent, derivative_mul, map_add, map_sub, derivative_X, derivative_C,
    sub_zero, one_mul]
  ring

private theorem cancel_six {P Q : F[X]} (hsix : (6 : F) ≠ 0)
    (hd : P ∣ 6 * Q) : P ∣ Q := by
  have hh := dvd_mul_of_dvd_right hd (C (6 : F)⁻¹)
  rwa [← mul_assoc, ← map_ofNat (C : F →+* F[X]) 6, ← map_mul, inv_mul_cancel₀ hsix,
    map_one, one_mul] at hh

/-- Each of the local contact powers divides `S * Q`. -/
theorem contact {A B J S Q : F[X]} {x : F} {m : ℕ} (hsix : (6 : F) ≠ 0)
    (h : ∀ U : F[X], (X - C x)^m ∣ tangent A B J S ((X - C x) * U))
    (hq : tangent A B J S Q = 0) : (X - C x)^m ∣ S * Q := by
  have hd : (X - C x)^m ∣ 6 * (S * Q) := by
    rw [← commutator A B J S Q x, hq, mul_zero, sub_zero]
    exact dvd_add (dvd_sub (h _) (dvd_mul_of_dvd_right (h _) _)) (dvd_mul_of_dvd_right (h Q) _)
  exact cancel_six hsix hd

/-- At fixed scalar, every polynomial tangent below the message degree is
zero if the total local contact exceeds the weighted degree of the equation.
The orders may vary across sites. -/
theorem rigid {A B J S Q : F[X]} (sites : Finset F) (m : F → ℕ) {k : ℕ}
    (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ x ∈ sites, ∀ U : F[X], (X - C x)^(m x) ∣ tangent A B J S ((X - C x) * U))
    (hd : S.natDegree + (k - 1) < ∑ x ∈ sites, m x)
    (hq : tangent A B J S Q = 0) (hk : Q.natDegree < k) : Q = 0 := by
  by_contra hn
  have hnz := mul_ne_zero hs hn
  have hsum : ∑ x ∈ sites, m x ≤ (S * Q).natDegree := by
    apply le_trans _ (sum_rootMultiplicity_le_natDegree sites)
    apply Finset.sum_le_sum
    intro x hx
    exact (le_rootMultiplicity_iff hnz).mpr (contact hsix (h x hx) hq)
  rw [natDegree_mul hs hn] at hsum
  omega

/-- At each site the leading coefficient loses at most one contact order. -/
theorem leading_order {A B J S : F[X]} {x : F} {m : ℕ} (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ U : F[X], (X - C x)^m ∣ tangent A B J S ((X - C x) * U)) :
    m ≤ S.rootMultiplicity x + 1 := by
  have hd : (X - C x)^m ∣ 6 * (S * (X - C x)) := by
    rw [← commutator A B J S (X - C x) x]
    apply dvd_sub (dvd_add (dvd_sub (h _) (dvd_mul_of_dvd_right (h _) _))
      (dvd_mul_of_dvd_right (h _) _))
    apply dvd_mul_of_dvd_right
    simpa only [mul_one] using h 1
  have hz : S * (X - C x) ≠ 0 := mul_ne_zero hs (X_sub_C_ne_zero x)
  have hr := (le_rootMultiplicity_iff hz).mpr (cancel_six hsix hd)
  rw [rootMultiplicity_mul hz, rootMultiplicity_X_sub_C_self] at hr
  exact hr

/-- At a site losing one order, the constant coefficient of the
linearized equation has precisely the order required for persistence. -/
theorem constant_order {A B J S : F[X]} {x : F} {m : ℕ} (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ U : F[X], (X - C x)^m ∣ tangent A B J S ((X - C x) * U))
    (hloss : S.rootMultiplicity x < m) :
    A ≠ 0 ∧ A.rootMultiplicity x + 4 = m := by
  have he : S.rootMultiplicity x + 1 = m :=
    le_antisymm (Nat.succ_le_of_lt hloss) (leading_order hsix hs h)
  have hd : (X - C x)^m ∣ 6 * S + A * (X - C x)^3 := by
    have h1 := commutator A B J S 1 x
    have h2 : tangent A B J S 1 = A := by simp [tangent]
    rw [mul_one, mul_one, h2] at h1
    have h3 : (X - C x)^m ∣ tangent A B J S (X - C x) := by simpa using h 1
    rw [← h1, mul_comm A, sub_add_cancel]
    exact dvd_add (dvd_sub (h _) (dvd_mul_of_dvd_right (h _) _)) (dvd_mul_of_dvd_right h3 _)
  have hnd : ¬ (X - C x)^m ∣ A * (X - C x)^3 := by
    intro hA
    have h2 := dvd_sub hd hA
    rw [add_sub_cancel_right] at h2
    exact (not_le.mpr hloss) ((le_rootMultiplicity_iff hs).mpr (cancel_six hsix h2))
  have ha : A ≠ 0 := by
    intro hzero
    apply hnd
    simp [hzero]
  have hz := mul_ne_zero ha (pow_ne_zero 3 (X_sub_C_ne_zero x))
  have hlow : (X - C x)^(S.rootMultiplicity x) ∣ A * (X - C x)^3 := by
    have hsmall := dvd_trans (pow_dvd_pow (X - C x) hloss.le) hd
    have hS : (X - C x)^(S.rootMultiplicity x) ∣ 6 * S :=
      dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hs).mp (le_refl _)) _
    have hsub := dvd_sub hsmall hS
    rwa [add_sub_cancel_left] at hsub
  rw [← le_rootMultiplicity_iff hz, rootMultiplicity_mul_X_sub_C_pow ha] at hlow hnd
  exact ⟨ha, by omega⟩

/-- Enough distinct sites lose one order to determine a message by interpolation. -/
theorem simple_sites {A B J S : F[X]} (sites : Finset F) (m : F → ℕ) {k : ℕ}
    (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ x ∈ sites, ∀ U : F[X], (X - C x)^(m x) ∣ tangent A B J S ((X - C x) * U))
    (hd : S.natDegree + (k - 1) < ∑ x ∈ sites, m x) :
    k ≤ (sites.filter fun x => S.rootMultiplicity x < m x).card := by
  have hsum : ∑ x ∈ sites, m x ≤ S.natDegree +
      (sites.filter fun x => S.rootMultiplicity x < m x).card := by
    calc
      _ ≤ ∑ x ∈ sites, (S.rootMultiplicity x +
          if S.rootMultiplicity x < m x then 1 else 0) := by
        apply Finset.sum_le_sum
        intro x hx
        have := leading_order hsix hs (h x hx)
        split <;> omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact Nat.add_le_add_right (sum_rootMultiplicity_le_natDegree _) _
  omega

/-- The sum of contact orders on a regular trajectory is at most four thirds
of the separant degree. A lost order requires at least four units of contact. -/
theorem contact_budget {A B J S : F[X]} (sites : Finset F) (m : F → ℕ)
    (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ x ∈ sites, ∀ U : F[X], (X - C x)^(m x) ∣ tangent A B J S ((X - C x) * U)) :
    3 * (∑ x ∈ sites, m x) ≤ 4 * S.natDegree := by
  apply le_trans _ (Nat.mul_le_mul_left 4 (sum_rootMultiplicity_le_natDegree sites (W := S)))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hx' : S.rootMultiplicity x < m x
  · have := leading_order hsix hs (h x hx)
    have hfour := (constant_order hsix hs (h x hx) hx').2
    omega
  · omega

/-- A positive excess over the global weighted degree forces the product
to have enough degree to shorten all subsequent quotient strips. -/
theorem degree_of_excess {A B J S : F[X]} (sites : Finset F) (m : F → ℕ)
    {D δ η : ℕ} (hsix : (6 : F) ≠ 0) (hs : S ≠ 0)
    (h : ∀ x ∈ sites, ∀ U : F[X], (X - C x)^(m x) ∣ tangent A B J S ((X - C x) * U))
    (hd : S.natDegree + D ≤ δ) (hex : δ + η ≤ ∑ x ∈ sites, m x) :
    4 * D + 3 * η ≤ δ := by
  have := contact_budget sites m hsix hs h
  omega

#print axioms contact_budget
#print axioms degree_of_excess
#print axioms rigid
#print axioms simple_sites
#print axioms constant_order

end ProximityGap.McaThirdTangent
