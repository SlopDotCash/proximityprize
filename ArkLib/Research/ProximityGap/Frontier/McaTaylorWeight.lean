/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTriangularLayer

/-! # Weighted degrees in all Taylor layers

Each occurrence of a jet contributes either a centre coordinate of
degree at most D or a direction letter of weight D. The scalar is
constant in the site variable, and its direction has weight zero.
Both choices of direction use one power of the Taylor parameter. -/

set_option autoImplicit false

namespace ProximityGap.McaTriangularLayer

open Polynomial
open McaTaylorRestoration (expand expand_C expand_X)

variable {F : Type*} [Field F] {D N M r : ℕ} {d : Dir →₀ ℕ}

/-- An absent coefficient imposes no condition on the exponents. -/
private def Fits (D N r : ℕ) (d : Dir →₀ ℕ) (c : F[X]) : Prop :=
  c ≠ 0 → grade countJet d ≤ r ∧ c.natDegree + grade countJet d * D ≤ N

private theorem Fits.add {c b : F[X]} (hc : Fits D N r d c) (hb : Fits D N r d b) :
    Fits D N r d (c + b) := by
  by_cases h : c = 0
  · rwa [h, zero_add]
  by_cases h' : b = 0
  · rwa [h', add_zero]
  obtain ⟨hr, hw⟩ := hc h
  have hw' := (hb h').2
  have := natDegree_add_le c b
  exact fun _ => ⟨hr, by omega⟩

private theorem Fits.sum {ι : Type*} {s : Finset ι} {p : ι → F[X]}
    (hp : ∀ i ∈ s, Fits D N r d (p i)) :
    Fits D N r d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hp i (by simp)).add (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem grade_add (u v : Dir →₀ ℕ) :
    grade countJet (u + v) = grade countJet u + grade countJet v :=
  Finsupp.sum_add_index' (h := fun i n => countJet i * n)
    (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)

private def Within (D N : ℕ) (p : Polynomial (MvPolynomial Dir F[X])) : Prop :=
  ∀ r d, Fits D N r d ((p.coeff r).coeff d)

variable {p q : Polynomial (MvPolynomial Dir F[X])}

private theorem Within.mul (hp : Within D N p) (hq : Within D M q) :
    Within D (N + M) (p * q) := by
  intro r d
  rw [coeff_mul, MvPolynomial.coeff_sum]
  apply Fits.sum
  rintro ⟨i, j⟩ hij
  rw [MvPolynomial.coeff_mul]
  apply Fits.sum
  rintro ⟨u, v⟩ huv h
  obtain ⟨hi, hu⟩ := hp i u (left_ne_zero_of_mul h)
  obtain ⟨hj, hv⟩ := hq j v (right_ne_zero_of_mul h)
  rw [← Finset.mem_antidiagonal.mp hij, ← Finset.mem_antidiagonal.mp huv, grade_add,
    Nat.add_mul]
  refine ⟨Nat.add_le_add hi hj, ?_⟩
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  rw [add_add_add_comm]
  exact Nat.add_le_add hu hv

private theorem within_C (c : F[X]) (hc : c.natDegree ≤ N) :
    Within D N (C (MvPolynomial.C c : MvPolynomial Dir F[X])) := by
  intro r d
  by_cases h : r = 0
  · by_cases hd : d = 0
    · simp [Fits, h, hd, grade, hc]
    · simp [Fits, h, MvPolynomial.coeff_C_of_ne_zero hd]
  · simp [Fits, coeff_C, h]

private theorem within_X (a : Dir → F[X]) (j : Dir)
    (ha : (a j).natDegree ≤ countJet j * D) :
    Within D (countJet j * D) (expand a (MvPolynomial.X j)) := by
  rw [expand_X, mul_comm X]
  intro r d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  refine (within_C (D := D) (a j) ha r d).add ?_
  rw [coeff_C_mul_X]
  by_cases h : r = 1
  · by_cases hd : Finsupp.single j 1 = d
    · subst d
      by_cases hj : j = 0 <;> simp [Fits, h, grade, countJet, hj]
    · simp [Fits, h, MvPolynomial.coeff_X, hd]
  · simp [Fits, h]

private theorem Within.pow (hp : Within D N p) (n : ℕ) : Within D (N * n) (p ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_zero]
    simpa using within_C (D := D) (N := 0) (1 : F[X]) (by simp)
  | succ n hn =>
    rw [pow_succ, Nat.mul_succ]
    exact hn.mul hp

private theorem within_monomial (a : Dir → F[X])
    (ha : ∀ j, (a j).natDegree ≤ countJet j * D) (u : Dir →₀ ℕ) (c : F[X]) :
    Within D (c.natDegree + grade countJet u * D) (expand a (MvPolynomial.monomial u c)) := by
  induction u using Finsupp.induction₂ with
  | zero =>
    rw [MvPolynomial.monomial_zero', expand_C]
    exact within_C c (Nat.le_add_right _ _)
  | add_single j n u _ _ ih =>
    rw [MvPolynomial.monomial_add_single, map_mul, map_pow, grade_add, Nat.add_mul,
      ← Nat.add_assoc]
    refine ih.mul ?_
    have hg : grade countJet (Finsupp.single j n) = countJet j * n :=
      Finsupp.sum_single_index (h := fun i m => countJet i * m) (Nat.mul_zero _)
    rw [hg, mul_right_comm]
    exact (within_X a j (ha j)).pow n

/-- Uniform Taylor coefficient bound. Every surviving direction monomial
uses at most r jets and leaves the unused weight for its site coefficient. -/
theorem weight_bound (a : Dir → F[X]) (Q : MvPolynomial Dir F[X]) (D N : ℕ)
    (ha : ∀ j, (a j).natDegree ≤ countJet j * D)
    (hq : ∀ d ∈ Q.support, (Q.coeff d).natDegree + grade countJet d * D ≤ N)
    (r : ℕ) (d : Dir →₀ ℕ) (hd : d ∈ ((expand a Q).coeff r).support) :
    grade countJet d ≤ r ∧ (((expand a Q).coeff r).coeff d).natDegree +
      grade countJet d * D ≤ N := by
  suffices h : Within D N (expand a Q) from h r d (MvPolynomial.mem_support_iff.mp hd)
  intro i u
  rw [Q.as_sum, map_sum, finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Fits.sum
  intro v hv hne
  obtain ⟨hi, hw⟩ := within_monomial a ha v (Q.coeff v) i u hne
  exact ⟨hi, hw.trans (hq v hv)⟩

end ProximityGap.McaTriangularLayer
