/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-!
# Intersection of the two signed interpolation kernels

At two distinct roots the kernels for the quotient and the product of the
shifted powers can both be singular only if Frobenius permutes the roots.
The proof uses the two scalar square identities at the actual source sites.
-/

namespace ProximityGap.PaleyJetCompanion

open Polynomial

variable {K : Type*} [Field K]

private theorem factor_order (u x y : K) (P : K[X]) (hp : P ≠ 0) [DecidableEq K] :
    rootMultiplicity u ((X - C x) * (X - C y) * P ^ 2) =
      (if u = x then 1 else 0) + (if u = y then 1 else 0) + 2 * rootMultiplicity u P := by
  have h := mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)
  rw [rootMultiplicity_mul (mul_ne_zero h (pow_ne_zero 2 hp)), rootMultiplicity_mul h,
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C, sq,
    rootMultiplicity_mul (mul_ne_zero hp hp), two_mul]

/-- A square ratio of two pairs of linear factors forces a pairing of their roots. -/
theorem match_roots {x y x' y' : K} (hne : x ≠ y)
    {P Q : K[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : (X - C x') * (X - C y) * P ^ 2 = (X - C y') * (X - C x) * Q ^ 2) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  classical
  have he (u : K) := congrArg (rootMultiplicity u) h
  have hx := he x
  have hy := he y
  rw [factor_order _ _ _ _ hp, factor_order _ _ _ _ hq, ite_eq_right hne, ite_eq_left rfl] at hx
  rw [factor_order _ _ _ _ hp, factor_order _ _ _ _ hq, ite_eq_left rfl,
    ite_eq_right hne.symm] at hy
  have hx' : x = x' ∨ x = y' := by
    by_contra! hn
    rw [ite_eq_right hn.1, ite_eq_right hn.2] at hx
    omega
  have hy' : y = x' ∨ y = y' := by
    by_contra! hn
    rw [ite_eq_right hn.1, ite_eq_right hn.2] at hy
    omega
  rcases hx' with e | e <;> rcases hy' with f | f
  · exact (hne (e.trans f.symm)).elim
  · exact Or.inl ⟨e, f⟩
  · exact Or.inr ⟨e, f⟩
  · exact (hne (e.trans f.symm)).elim

/-- Apply with a(u) = (x-u)^d and b(u) = (y-u)^d on rational source labels,
where 2d = p-1, x' = x^p and y' = y^p. No square identities away from A are used. -/
theorem common_kernel (A : Finset K) (h : ℕ) (hsize : A.card = 2 * h)
    {x y x' y' : K} (hne : x ≠ y) (a b : K → K)
    (ha : ∀ u ∈ A, (u - x) * a u ^ 2 = u - x')
    (hb : ∀ u ∈ A, (u - y) * b u ^ 2 = u - y')
    {P Q L D : K[X]} (hp : P ≠ 0) (hq : Q ≠ 0) (hd : D ≠ 0)
    (dp : P.natDegree < h) (dq : Q.natDegree < h)
    (dl : L.natDegree < h) (dd : D.natDegree < h)
    (hk : ∀ u ∈ A, a u * P.eval u = b u * Q.eval u)
    (hs : ∀ u ∈ A, L.eval u = a u * b u * D.eval u) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have low (t : K) {U V : K[X]} (hu : U.natDegree < h) (hv : V.natDegree < h) :
      ((X - C t) * U * V).degree < (A.card : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [hsize]
    apply Nat.cast_lt.mpr
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have he := natDegree_mul_le (p := X - C t) (q := U)
    rw [natDegree_X_sub_C] at he
    omega
  have hx : (X - C x) * L * Q = (X - C x') * D * P := by
    refine eq_of_degrees_lt_of_eval_finset_eq A (low x dl dq) (low x' dd dp) ?_
    intro u hu
    simp only [eval_mul, eval_sub, eval_X, eval_C, hs u hu]
    calc
      _ = (u - x) * a u * (b u * Q.eval u) * D.eval u := by ring
      _ = _ := by rw [← hk u hu, ← ha u hu]; ring
  have hy : (X - C y) * L * P = (X - C y') * D * Q := by
    refine eq_of_degrees_lt_of_eval_finset_eq A (low y dl dp) (low y' dd dq) ?_
    intro u hu
    simp only [eval_mul, eval_sub, eval_X, eval_C, hs u hu]
    calc
      _ = (u - y) * b u * (a u * P.eval u) * D.eval u := by ring
      _ = _ := by rw [hk u hu, ← hb u hu]; ring
  apply match_roots hne hp hq
  apply mul_left_cancel₀ hd
  calc
    _ = (X - C y) * P * ((X - C x') * D * P) := by ring
    _ = (X - C x) * Q * ((X - C y) * L * P) := by rw [← hx]; ring
    _ = _ := by rw [hy]; ring

/-- With the actual prime-field powers, the two distinct roots are either
rational or exchanged by Frobenius, in any ambient extension field. -/
theorem frobenius_pair {p d h : ℕ} [Fact p.Prime] [CharP K p]
    (he : 2 * d + 1 = p) (A : Finset K) (hsize : A.card = 2 * h)
    (hrat : ∀ u ∈ A, u ^ p = u) {x y : K} (hne : x ≠ y)
    {P Q L D : K[X]} (hp : P ≠ 0) (hq : Q ≠ 0) (hd : D ≠ 0)
    (dp : P.natDegree < h) (dq : Q.natDegree < h)
    (dl : L.natDegree < h) (dd : D.natDegree < h)
    (hk : ∀ u ∈ A, (x - u) ^ d * P.eval u = (y - u) ^ d * Q.eval u)
    (hs : ∀ u ∈ A, L.eval u = (x - u) ^ d * (y - u) ^ d * D.eval u) :
    (x = x ^ p ∧ y = y ^ p) ∨ (x = y ^ p ∧ y = x ^ p) := by
  have reduce (z u : K) (hu : u ∈ A) : (u - z) * ((z - u) ^ d) ^ 2 = u - z ^ p := by
    calc
      _ = -((z - u) ^ (2 * d + 1)) := by rw [pow_succ, two_mul, pow_add]; ring
      _ = _ := by rw [he, sub_pow_char, hrat u hu]; ring
  exact common_kernel A h hsize hne (fun u => (x - u) ^ d) (fun u => (y - u) ^ d)
    (reduce x) (reduce y) hp hq hd dp dq dl dd hk hs

#print axioms frobenius_pair
#print axioms match_roots
#print axioms common_kernel

end ProximityGap.PaleyJetCompanion
