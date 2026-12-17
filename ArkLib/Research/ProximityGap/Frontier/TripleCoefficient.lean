/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! # Isolating a triple coefficient between successive dilates

Adapted from RKursatV’s JTop52 (proximity-prize/proximity-prize #854, 6cf6cdf3).
The proof generalizes the scale, twist, degree range and coefficient support.
Only the coefficient at 7s of the triple product needs to be supplied.
A polynomial in the low band can have arbitrary support there. The proof
allows a general degree-preserving coefficient map followed by dilation.
-/

set_option autoImplicit false

namespace ProximityGap.TripleCoefficient

open Polynomial

variable {F : Type*} [Field F] {s : ℕ}

/-- A low interval and three isolated higher frequencies. -/
def Band (s : ℕ) (p : F[X]) : Prop :=
  ∀ i, p.coeff i ≠ 0 → i ≤ s ∨ i = 2 * s ∨ i = 4 * s ∨ i = 8 * s

/-- A twist has no coefficients between successive multiples of the stride. -/
def Dilated (s : ℕ) (p : F[X]) : Prop :=
  ∀ i, p.coeff i ≠ 0 → 8 * s ∣ i

private theorem split {p q : F[X]} {i : ℕ} (nz : (p * q).coeff i ≠ 0) :
    ∃ u v, u + v = i ∧ p.coeff u ≠ 0 ∧ q.coeff v ≠ 0 := by
  rw [coeff_mul] at nz
  obtain ⟨⟨u, v⟩, h, m⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  exact ⟨u, v, Finset.mem_antidiagonal.mp h, left_ne_zero_of_mul m, right_ne_zero_of_mul m⟩

private theorem separate {u d k i n : ℕ} (hu : u < s) (hd : d < s) (hk : k ≤ 24 * s)
    (eq : u + 8 * s * i + k = d + 8 * s * n + 7 * s) :
    u + k = d + 7 * s ∨ u + k = d + 15 * s ∨ u + k = d + 23 * s := by
  have h : i ≤ n := by
    by_contra! he
    have := Nat.mul_le_mul_left (8 * s) he
    rw [Nat.mul_succ] at this
    omega
  have h' : n < i + 3 := by
    by_contra! he
    have := Nat.mul_le_mul_left (8 * s) he
    rw [Nat.mul_add] at this
    omega
  have : n = i ∨ n = i + 1 ∨ n = i + 2 := by omega
  rcases this with rfl | rfl | rfl
  · omega
  · rw [Nat.mul_succ] at eq
    omega
  · rw [Nat.mul_succ, Nat.mul_succ] at eq
    omega

/-- A pair of band polynomials misses the distinguished coefficient, even
after multiplication by a polynomial of degree below s and an arbitrary twist. -/
theorem pair_zero {a b p q : F[X]} (ha : a.natDegree < s) (hb : Dilated s b)
    (hp : Band s p) (hq : Band s q) (n : ℕ) {d : ℕ} (hd : d < s) :
    (a * b * (p * q)).coeff (d + 8 * s * n + 7 * s) = 0 := by
  by_contra nz
  obtain ⟨j, k, e, hj, hk⟩ := split nz
  obtain ⟨u, v, e', hu, hv⟩ := split hj
  obtain ⟨i, rfl⟩ := hb v hv
  obtain ⟨x, y, e'', hx, hy⟩ := split hk
  have bx := hp x hx
  have by' := hq y hy
  have us := (le_natDegree_of_ne_zero hu).trans_lt ha
  have := separate us hd (k := k) (i := i)
    (n := n) (by omega) (by omega)
  omega

/-- The coefficient of the triple survives with exactly its two leading factors. -/
theorem triple_coeff {a b p q r : F[X]} (ha : a.natDegree < s) (hb : Dilated s b)
    (db : b.natDegree = 8 * s * a.natDegree) (hp : Band s p) (hq : Band s q) (hr : Band s r) :
    (a * b * (p * q * r)).coeff (a.natDegree + 8 * s * a.natDegree + 7 * s) =
      a.leadingCoeff * b.leadingCoeff * (p * q * r).coeff (7 * s) := by
  rw [coeff_mul, Finset.sum_eq_single (a.natDegree + b.natDegree, 7 * s)]
  · simp only [coeff_mul_degree_add_degree]
  · rintro ⟨j, k⟩ h ne
    have e : j + k = _ := Finset.mem_antidiagonal.mp h
    by_contra nz
    obtain ⟨u, v, e', hu, hv⟩ := split (left_ne_zero_of_mul nz : (a * b).coeff j ≠ 0)
    obtain ⟨i, rfl⟩ := hb v hv
    obtain ⟨w, z, ew, hw, hz⟩ := split (right_ne_zero_of_mul nz : (p * q * r).coeff k ≠ 0)
    obtain ⟨x, y, ex, hx, hy⟩ := split hw
    have bx := hp x hx
    have by' := hq y hy
    have bz := hr z hz
    have le := le_natDegree_of_ne_zero hu
    have := separate (le.trans_lt ha) ha (k := k) (i := i)
      (n := a.natDegree) (by omega) (by omega)
    apply ne
    simp only [Prod.mk.injEq]
    omega
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simp only [db]))).elim

/-- No fractional linear relation of the indicated shape is possible.
Only the sparse support and degree effects of the twist are used. -/
theorem incompatible {a b c d p q r : F[X]} (T : F[X] → F[X])
    (hs : ∀ f, Dilated s (T f)) (ht : (T a).natDegree = 8 * s * a.natDegree)
    (ha : a.natDegree < s) (hb : b.natDegree < s) (hc : c.natDegree < s)
    (hd : d.natDegree < s) (an : a ≠ 0) (tn : T a ≠ 0)
    (hp : Band s p) (hq : Band s q) (hr : Band s r) (nz : (p * q * r).coeff (7 * s) ≠ 0) :
    ((a * p + c) * q + (b * p + d)) * (T a * r + T b) ≠
      (a * p + c) * (T c * r + T d) := by
  intro eq
  have one : Band s (1 : F[X]) := by
    intro i h
    by_cases hi : i = 0
    · exact Or.inl (by omega)
    · simp [coeff_one, hi] at h
  have e : a * T a * (p * q * r) + a * T b * (p * q) + c * T a * (q * r) +
      c * T b * (q * 1) + b * T a * (p * r) + b * T b * (p * 1) +
      d * T a * (r * 1) + d * T b * (1 * 1) =
      a * T c * (p * r) + a * T d * (p * 1) + c * T c * (r * 1) + c * T d * (1 * 1) := by
    linear_combination eq
  have z := congrArg (fun f : F[X] => f.coeff (a.natDegree + 8 * s * a.natDegree + 7 * s)) e
  simp only [coeff_add, triple_coeff ha (hs _) ht hp hq hr, pair_zero ha (hs _) hp hq _ ha,
    pair_zero hc (hs _) hq hr _ ha, pair_zero hc (hs _) hq one _ ha,
    pair_zero hb (hs _) hp hr _ ha, pair_zero hb (hs _) hp one _ ha,
    pair_zero hd (hs _) hr one _ ha, pair_zero hd (hs _) one one _ ha,
    pair_zero ha (hs _) hp hr _ ha, pair_zero ha (hs _) hp one _ ha,
    pair_zero hc (hs _) hr one _ ha, pair_zero hc (hs _) one one _ ha, add_zero] at z
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr an)
    (leadingCoeff_ne_zero.mpr tn)) nz z

/-- The ordinary substitution twist works in every characteristic. -/
theorem expand_dilated (f : F[X]) (hs : 0 < s) : Dilated s (expand F (8 * s) f) := by
  intro i h
  by_contra hn
  rw [coeff_expand (by omega : 0 < 8 * s), ite_eq_right hn] at h
  exact h rfl

/-- In characteristic two the companion test works up through degree 15.
The supplied nonzero coefficient is the only field-specific computation. -/
theorem binary [CharP F 2] {a b c d p q r : F[X]}
    (ha : a.natDegree < 16) (hb : b.natDegree < 16)
    (hc : c.natDegree < 16) (hd : d.natDegree < 16) (an : a ≠ 0)
    (hp : Band 16 p) (hq : Band 16 q) (hr : Band 16 r) (nz : (p * q * r).coeff 112 ≠ 0) :
    ((a * p + c) * q + (b * p + d)) * (a ^ 128 * r + b ^ 128) ≠
      (a * p + c) * (c ^ 128 * r + d ^ 128) := by
  apply incompatible (s := 16) (fun f => f ^ 128) _ _ ha hb hc hd an
    (pow_ne_zero _ an) hp hq hr nz
  · intro f i hi
    by_contra hn
    have h := expand_dilated f (by decide : 0 < 16)
    rw [show (128 : ℕ) = 2 ^ 7 by decide] at hi
    rw [← map_iterateFrobenius_expand 2 f 7, coeff_map] at hi
    apply hn
    apply h
    intro hz
    rw [show (expand F (2 ^ 7) f).coeff i = 0 from hz, map_zero] at hi
    exact hi rfl
  · rw [natDegree_pow, mul_comm]

#print axioms pair_zero
#print axioms triple_coeff
#print axioms incompatible
#print axioms expand_dilated
#print axioms binary

end ProximityGap.TripleCoefficient
