/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Dense fibres on a multiplicative grid

These are the field identities, interpolation and integer implications
in the proof in `docs/research/proximity-gap/dense-grid-fibres.md`.
The fibre expansion, geometric orders and branch analysis are written
parts of that proof. All polynomial minors here use actual evaluations.
-/

namespace ProximityGap.DenseGridFibres

open Polynomial

section Field

variable {K : Type*} [Field K]

/-- At a simple zero of M f(t), the Euler differential equation for
the grid vanisher determines the same ratio at every point above a root. -/
theorem fibre_score (M M' f' f'' t' t'' C : K)
    (hM : M ≠ 0) (hf : f' ≠ 0) (ht : t' ≠ 0)
    (he : 2 * M' * f' * t' + M * (f'' * t' ^ 2 + f' * t'') =
      C * (M * f' * t')) :
    (2 * (M' / M) + t'' / t' - C) / t' = -f'' / f' := by
  field_simp
  linear_combination he

/-- Coefficientwise proportionality on more than twice the degree
forces a common quotient in the rational function field. -/
theorem fibre_minors {ι : Type*} (A D : ι → K[X]) (m : ℕ) (S : Finset K)
    (v : K → K) (hA : ∀ i, (A i).natDegree ≤ m) (hD : ∀ i, (D i).natDegree ≤ m)
    (hc : 2 * m < S.card)
    (hv : ∀ a ∈ S, ∀ i, eval a (A i) = v a * eval a (D i)) (i j : ι) :
    A i * D j = A j * D i := by
  apply sub_eq_zero.mp
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S ?_ ?_
  · intro a ha
    rw [eval_sub, eval_mul, eval_mul, hv a ha i, hv a ha j]
    ring
  · apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) _
    apply lt_of_le_of_lt _ hc
    apply max_le
    · exact natDegree_mul_le.trans ((add_le_add (hA i) (hD j)).trans (by omega))
    · exact natDegree_mul_le.trans ((add_le_add (hA j) (hD i)).trans (by omega))

/-- Interpolation on one full fibre lifts a constant ratio to a polynomial identity. -/
theorem full_fibre (P Q : K[X]) (S : Finset K) (v : K)
    (hp : P.natDegree < S.card) (hq : Q.natDegree < S.card)
    (hv : ∀ a ∈ S, eval a P = v * eval a Q) : P = C v * Q := by
  apply sub_eq_zero.mp
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S ?_ ?_
  · intro a ha
    rw [eval_sub, eval_mul, eval_C, hv a ha, sub_self]
  · apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) _
    exact max_lt hp (lt_of_le_of_lt (natDegree_C_mul_le _ _) hq)

end Field

/-- Sparse alternative with the full degree-rounding term retained. -/
theorem sparse {n q h m : ℕ} (hm : m * h + q * h + 2 ≤ n + 4 * h)
    (hs : q ≤ 2 * m) :
    ((3 * q + 1) / 2) * h + 2 ≤ n + 4 * h := by
  have hq : (3 * q + 1) / 2 ≤ m + q := by omega
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right h hq) 2)
    (by rwa [Nat.add_mul])

/-- Dense and sparse alternatives both exclude surplus two on the half-rate grid.
In the dense case the degree is a power of two dividing the grid order. -/
theorem predecessor_height (q h : ℕ) (hq : 131 ≤ q)
    (hsize : q * h ≤ 1073741824)
    (halt : (∃ a : ℕ, h = 2 ^ a) ∨
      ((3 * q + 1) / 2) * h + 2 ≤ 1073741824 + 4 * h) :
    h ≤ 5563429 ∧ 2 * h < 12583044 := by
  have h1 := Nat.mul_le_mul_right h hq
  rcases halt with ⟨a, rfl⟩ | hsmall
  · by_cases ha : a ≤ 22
    · have h2 : (2 : ℕ) ^ a ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) ha
      omega
    · have h2 : (2 : ℕ) ^ 23 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · have h2 := Nat.mul_le_mul_right h (show 197 ≤ (3*q+1)/2 by omega)
    omega

/-- Packing radius one in the Johnson graph improves the sparse bound. -/
theorem packed_height (q h : ℕ) (hq : 144 ≤ q)
    (hsize : q * h ≤ 1073741824)
    (halt : (∃ a : ℕ, h = 2 ^ a) ∨
      ((3 * q + 1) / 2) * h + 2 ≤ 1073741824 + 4 * h) :
    h ≤ 5064819 := by
  rcases halt with ⟨a, rfl⟩ | hsmall
  · have h1 := Nat.mul_le_mul_right (2 ^ a) hq
    by_cases ha : a ≤ 22
    · have h2 : (2 : ℕ) ^ a ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) ha
      omega
    · have h2 : (2 : ℕ) ^ 23 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · have h2 := Nat.mul_le_mul_right h (show 216 ≤ (3*q+1)/2 by omega)
    omega

#print axioms fibre_score
#print axioms full_fibre
#print axioms fibre_minors
#print axioms sparse
#print axioms predecessor_height
#print axioms packed_height

end ProximityGap.DenseGridFibres
