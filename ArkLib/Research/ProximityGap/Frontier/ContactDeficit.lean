/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SaturatedContact
import Mathlib.Tactic.Ring

/-!
# A rational expression controlled by the separant contact deficit

Along a regular trajectory write A, B, S for three consecutive partials ending in
the separant. After dividing by S², the numerator below gives 2A/S − r² + r'
where r = −B/S. The contact chain cancels the two leading poles together.
The global height estimate uses a common divisor at all marked hits.
-/

noncomputable section

namespace ProximityGap.ContactDeficit
open Polynomial Finset SaturatedContact

variable {F : Type*} [Field F]

/-- Numerator before cancellation, in a form valid in all characteristics. -/
def numerator (A B S : F[X]) : F[X] :=
  A * S + A * S - B ^ 2 - derivative B * S + B * derivative S

/-- The order loss of the three separate ratios disappears in this combination. -/
theorem cancel {T P A B S s e f : F[X]} (ht : T ≠ 0) (dt : derivative T = 1)
    (hs : S = P * s) (he : T * B + S = T * P * e) (hf : T * A + B = T * P * f) :
    numerator A B S = P ^ 2 * numerator f e s := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  have id : T ^ 2 * numerator A B S =
      2 * T * (T * A + B) * S - (T * B + S) ^ 2 +
        (T * B + S) * S - T * derivative (T * B + S) * S +
        T * (T * B + S) * derivative S := by
    rw [map_add, derivative_mul, dt]
    unfold numerator
    ring
  rw [id, he, hf, hs, derivative_mul, derivative_mul, derivative_mul, dt]
  unfold numerator
  ring

/-- A chain of order g supplies a square factor of order 2(g−1) at its site. -/
theorem local_factor {A : ℕ → F[X]} {a : F} {g i : ℕ} (h : Chain A (i + 2) a g) :
    (X - C a) ^ (g - 1) ∣ A (i + 2) ∧
    ((X - C a) ^ (g - 1)) ^ 2 ∣ numerator (A i) (A (i + 1)) (A (i + 2)) := by
  cases g with
  | zero => simp
  | succ g =>
    let T : F[X] := X - C a
    have ht : T ≠ 0 := X_sub_C_ne_zero a
    have dt : derivative T = 1 := by simp [T]
    have last := h.last
    have step := h.step (i+1) (by omega)
    have first := h.step i (by omega)
    rw [pow_succ'] at last step first
    obtain ⟨s, hs⟩ := last
    rw [mul_assoc] at hs
    have sv : A (i+2) = T ^ g * s := mul_left_cancel₀ ht hs
    obtain ⟨e, he⟩ := step
    obtain ⟨f, hf⟩ := first
    exact ⟨⟨s, sv⟩, ⟨numerator f e s, cancel ht dt sv he hf⟩⟩

/-- The degree drop of two at infinity is retained after removing all common factors. -/
theorem degree {A B S : F[X]} {h : ℕ} (a : A.natDegree + 2 ≤ h)
    (b : B.natDegree + 1 ≤ h) (s : S.natDegree ≤ h) :
    (numerator A B S).natDegree + 2 ≤ 2*h := by
  have db := natDegree_derivative_le B
  have ds := natDegree_derivative_le S
  have p := natDegree_mul_le (p := A) (q := S)
  have q := natDegree_mul_le (p := derivative B) (q := S)
  have r := natDegree_mul_le (p := B) (q := derivative S)
  have w : (B^2).natDegree = 2 * B.natDegree := natDegree_pow B 2
  have t := natDegree_add_le (A*S) (A*S)
  have u := natDegree_sub_le (A*S+A*S) (B^2)
  have v := natDegree_sub_le (A*S+A*S-B^2) (derivative B*S)
  have z := natDegree_add_le (A*S+A*S-B^2-derivative B*S) (B*derivative S)
  unfold numerator
  omega

/-- Cancel a common factor across the entire hit set. If the separant degree
allowance is h and the deficit is u, the reduced denominator is a square of
degree at most 2u. A nonzero numerator has degree at most 2u−2. -/
theorem height {A : ℕ → F[X]} {i h u : ℕ} (E : Finset F) (g : F → ℕ)
    (hc : ∀ a ∈ E, Chain A (i+2) a (g a)) (nz : A (i+2) ≠ 0)
    (ha : (A i).natDegree + 2 ≤ h) (hb : (A (i+1)).natDegree + 1 ≤ h)
    (hs : (A (i+2)).natDegree ≤ h) (hu : h + E.card ≤ (∑ a ∈ E, g a) + u) :
    ∃ R Q : F[X], Q ≠ 0 ∧ Q.natDegree ≤ u ∧
      (R = 0 ∨ R.natDegree + 2 ≤ 2*u) ∧
      numerator (A i) (A (i+1)) (A (i+2)) * Q^2 = R * A (i+2)^2 := by
  classical
  let P : F[X] := ∏ a ∈ E, (X-C a)^(g a-1)
  have sv : P ∣ A (i+2) := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ xy
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr xy).isUnit).pow_left.pow_right
    · exact fun a ha => (local_factor (hc a ha)).1
  have rv : P^2 ∣ numerator (A i) (A (i+1)) (A (i+2)) := by
    unfold P
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ xy
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr xy).isUnit).pow_left.pow_right.pow_left.pow_right
    · exact fun a ha => (local_factor (hc a ha)).2
  have hp : h ≤ P.natDegree + u := by
    have v : (∑ a ∈ E, g a) ≤ ∑ a ∈ E, (g a - 1 + 1) :=
      sum_le_sum fun a _ => by omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at v
    unfold P
    rw [Polynomial.natDegree_prod _ _ fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  obtain ⟨Q,hQ⟩ := sv
  obtain ⟨R,hR⟩ := rv
  have hn : P * Q ≠ 0 := hQ ▸ nz
  have pn := left_ne_zero_of_mul hn
  have qn := right_ne_zero_of_mul hn
  refine ⟨R,Q,qn,?_,?_,?_⟩
  · rw [hQ, natDegree_mul pn qn] at hs
    omega
  · by_cases z : R = 0
    · exact Or.inl z
    right
    have hd := degree ha hb hs
    rw [hR, natDegree_mul (pow_ne_zero _ pn) z, natDegree_pow] at hd
    omega
  · rw [hR, hQ]
    ring

#print axioms cancel
#print axioms local_factor
#print axioms degree
#print axioms height

end ProximityGap.ContactDeficit
