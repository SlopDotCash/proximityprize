/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TangentVeronesePacking
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Agreement inequalities for an ordered basis of polynomial columns

Translating a selected column at a grid site can introduce omitted
columns. Expressing them in the earlier span may introduce poles at
that very site. The calculation passes to a field before comparing
determinants and returns to the polynomial ring before counting roots.
-/

set_option autoImplicit false
namespace ProximityGap.McaLabelFiltration
open Polynomial Finset Matrix
open ArkLib.ProximityGap.Frontier.TangentVeronesePacking

variable {K L I J : Type*} [Field K] [Field L] [Fintype J] [LinearOrder J]

/-- The column reductions need only be triangular over an extension.
No value of a change-of-basis entry at the given site is needed. -/
theorem unchanged (φ : K[X] →+* L) (inj : Function.Injective φ)
    (M N : Matrix J J K[X]) (T : Matrix J J L) (tri : T.IsUpperTriangular)
    (diag : ∀ i, T i i = 1) (eq : N.map φ = M.map φ * T) :
    N.det = M.det := by
  apply inj
  rw [φ.map_det, φ.map_det]
  change (N.map φ).det = (M.map φ).det
  rw [eq, det_mul, det_of_isUpperTriangular tri]
  simp [diag]

/-- Site-dependent multiplicity bound for a rationally reduced basis. -/
theorem charge [Fintype I] (φ : K[X] →+* L) (inj : Function.Injective φ)
    (dom : I ↪ K) (M : Matrix J J K[X]) (hn : M.det ≠ 0)
    (w : J → ℕ) (d : ℕ) (a : I → ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ w j * d)
    (S : I → Finset J) (N : I → Matrix J J K[X]) (T : I → Matrix J J L)
    (tri : ∀ x, (T x).IsUpperTriangular) (diag : ∀ x i, T x i i = 1)
    (eq : ∀ x, (N x).map φ = M.map φ * T x)
    (van : ∀ x, ∀ i ∈ S x, ∀ j, (X - C (dom x)) ^ w j ∣ N x i j) :
    (∑ x, a x * (S x).card) ≤ (∑ x, ∑ j, (a x - w j)) + (∑ j, w j) * d := by
  classical
  have cost (x : I) :
      a x * (S x).card ≤ (∑ j, (a x - w j)) + M.det.rootMultiplicity (dom x) := by
    have dv := local_charge (N x) (dom x) (S x) w (a x) (van x)
    rw [unchanged φ inj M (N x) (T x) (tri x) (diag x) (eq x)] at dv
    have := (le_rootMultiplicity_iff hn).mpr dv
    omega
  have mass : (∑ x, M.det.rootMultiplicity (dom x)) ≤ M.det.natDegree := by
    calc
      _ = ∑ x ∈ univ.image dom, M.det.rootMultiplicity x := by rw [sum_image dom.injective.injOn]
      _ ≤ _ := Polynomial.sum_rootMultiplicity_le_natDegree _
  have height := degree_bound M (fun _ => 0) (fun j => w j * d)
    (fun i j => by simpa using hdeg i j)
  simp only [sum_const_zero, zero_add, ← sum_mul] at height
  have h := sum_le_sum (s := univ) (fun x _ => cost x)
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left (mass.trans height) _)

omit [LinearOrder J] in
/-- Count the lighter columns at every integer level. -/
theorem deficit (w : J → ℕ) (a : ℕ) :
    (∑ j, (a - w j)) = ∑ b ∈ range a, (univ.filter (fun j => w j ≤ b)).card := by
  classical
  simp only [card_filter]
  rw [sum_comm (s := range a)]
  apply sum_congr rfl
  intro j _
  rw [← card_filter]
  have he : (range a).filter (fun b => w j ≤ b) = Ico (w j) a := by
    ext b
    simp [and_comm]
  rw [he, Nat.card_Ico]

omit [LinearOrder J] in
/-- The actual cumulative ranks suffice for the obstruction, even
when many monomials are dependent. -/
theorem prefixBound (w : J → ℕ) {a r d n A m : ℕ}
    (deg : ∀ j, w j ≤ r) (size : A * Fintype.card J ≤ m)
    (cost : a * m ≤ n * (∑ j, (a - w j)) + (∑ j, w j) * d) :
    a * (A * Fintype.card J) + (∑ b ∈ range r, (univ.filter (fun j => w j ≤ b)).card) * d ≤
      n * (∑ b ∈ range a, (univ.filter (fun j => w j ≤ b)).card) +
        (Fintype.card J * r) * d := by
  classical
  have total : (∑ j, (r - w j)) + (∑ j, w j) = Fintype.card J * r := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (deg _)]
  rw [← deficit, ← deficit, ← total, add_mul]
  have := Nat.mul_le_mul_left a size
  omega

/-- A useful BLS consequence of the first level, with no hypothesis
on independence beyond the choice of basis. -/
theorem linearBound {h h₀ : ℕ}
    (cost : 553650579 * h + h₀ * 536870911 ≤
      1073741824 * h₀ + h * 536870911) :
    16779668 * h ≤ 536870913 * h₀ := by omega

/-- Full ranks for the 23-pencil profile would violate the bound
at level 171. Profile counts are checked externally. -/
theorem twentyThree {h q g : ℕ}
    (cost : 171 * (553650579 * h) + g * 536870911 ≤
      1073741824 * q + (h * 176) * 536870911)
    (size : h = 1605722003059390937811725400675000)
    (lower : q = 6185918496734138232892799597200464)
    (total : g = 11818627773558096307394398701096216) : False := by
  omega

/-- Removing a column can reduce the excess by at most the price at
the cutoff. This works on the omitted columns with arbitrary weights. -/
theorem missing {U : Type*} (S : Finset U) (w : U → ℕ) {a n d : ℕ} (hd : d ≤ n) :
    a * S.card * d ≤ n * (∑ j ∈ S, (a - w j)) + (∑ j ∈ S, w j) * d := by
  have t : ∀ j ∈ S, a * d ≤ n * (a - w j) + w j * d := by
    intro j _
    have p := Nat.mul_le_mul_right d (show a ≤ a - w j + w j by omega)
    have q := Nat.mul_le_mul_right (a - w j) hd
    nlinarith only [p, q]
  have h := sum_le_sum t
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_mul] at h
  simpa only [mul_left_comm, mul_assoc] using h

/-- A quantitative codimension lower bound at a larger truncation. -/
theorem codimension {h miss light weight low high : ℕ}
    (mass : h + miss = 154080119321526960740272862278303146900)
    (width : light + low = 946356961029069734868935447556051477564)
    (degree : weight + high = 41931757635823601251767138291726243533256)
    (cost : 276 * (553650579 * h) ≤ 1073741824 * light + weight * 536870911)
    (loss : 276 * miss * 536870911 ≤ 1073741824 * low + high * 536870911) :
    3567783310128935882504892085814771484 ≤ miss := by omega

/-- At 31 compatible families, the dimension bound forces a relation
linear in the messages with polynomial coefficients in the challenge. -/
theorem linearRelation {h : ℕ}
    (cost : 16779668 * h ≤ 536870913 * 6630) : h < 6630 + 31 * 6629 := by omega

section Saturation

variable {R S H U : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

omit [IsDomain R] in
/-- The variable of the source is the challenge. The target variable
is the local parameter at a site. A pure challenge factor is constant
in that parameter, even if it later vanishes at a label. -/
theorem cancelContact (ψ : R[X] →+* S[X]) (t : R) {a : ℕ} {q : R[X]}
    (pure : ∃ c : S, c ≠ 0 ∧ ψ (X - C t) = C c)
    (test : X ^ a ∣ ψ ((X - C t) * q)) : X ^ a ∣ ψ q := by
  obtain ⟨c, hc, eq⟩ := pure
  rw [map_mul, eq, X_pow_dvd_iff] at test
  rw [X_pow_dvd_iff]
  intro i hi
  have h := test i hi
  rw [coeff_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- Simultaneously remove all exceptional specializations before
applying any of the site tests. The auxiliary support restriction may
be any predicate preserved on division by the indicated factors. -/
theorem saturate (t : H → R) (ψ : U → R[X] →+* S[X]) (a : U → ℕ)
    (pure : ∀ x j, ∃ c : S, c ≠ 0 ∧ ψ x (X - C (t j)) = C c)
    (cut : R[X] → Prop)
    (closed : ∀ j q, cut ((X - C (t j)) * q) → cut q)
    (p : R[X]) (hp : p ≠ 0) (hc : cut p)
    (test : ∀ x, X ^ a x ∣ ψ x p) :
    ∃ q : R[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧ cut q ∧
      (∀ x, X ^ a x ∣ ψ x q) ∧ ∀ j, q.eval (t j) ≠ 0 := by
  classical
  let good (r : R[X]) := r ≠ 0 ∧ cut r ∧ ∀ x, X ^ a x ∣ ψ x r
  have ex : ∃ b : ℕ, ∃ r, good r ∧ r.natDegree = b :=
    ⟨_, p, ⟨hp, hc, test⟩, rfl⟩
  obtain ⟨q, ⟨hq, cq, tq⟩, dq⟩ := Nat.find_spec ex
  refine ⟨q, hq, dq.le.trans (Nat.find_min' ex ⟨p, ⟨hp, hc, test⟩, rfl⟩), cq, tq, ?_⟩
  intro j root
  obtain ⟨r, eq⟩ := dvd_iff_isRoot.mpr (show q.IsRoot (t j) from root)
  rw [eq] at hq cq tq dq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  have tr (x : U) : X ^ a x ∣ ψ x r := cancelContact (ψ x) (t j) (pure x j) (tq x)
  have le : Nat.find ex ≤ r.natDegree :=
    Nat.find_min' ex ⟨r, ⟨hr, closed j r cq, tr⟩, rfl⟩
  rw [natDegree_mul (left_ne_zero_of_mul hq) hr, natDegree_X_sub_C] at dq
  omega

end Saturation

#print axioms cancelContact
#print axioms saturate

#print axioms missing
#print axioms codimension
#print axioms linearRelation
#print axioms unchanged
#print axioms charge
#print axioms deficit
#print axioms prefixBound
#print axioms linearBound
#print axioms twentyThree

end ProximityGap.McaLabelFiltration
