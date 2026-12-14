/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-! # Projected binomials in a full fiber

This proves the root-count step of the
[projected packing argument](../../../../docs/research/proximity-gap/quarter-projected-packing.md).
The real torus packing and support partition arguments remain written.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.QuarterProjectedPacking

open Polynomial
variable {K : Type*} [Field K]

/-- A binomial on the roots of unity has at most the gcd of the grid order
and its exponent gap many zeros. The first coefficient alone must be nonzero. -/
theorem binomial_card (N i v : ℕ) (hN : 0 < N) (S : Finset K) (a b : K)
    (ha : a ≠ 0) (h : ∀ x ∈ S, x ^ N = 1)
    (hz : ∀ x ∈ S, a * x ^ i + b * x ^ (i + v) = 0) :
    S.card ≤ v.gcd N := by
  have hn (x : K) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    simpa [he, zero_pow hN.ne'] using h x hx
  have lin (x : K) (hx : x ∈ S) : a + b * x ^ v = 0 := by
    refine (mul_eq_zero.mp (show (a + b * x ^ v) * x ^ i = 0 from ?_)).resolve_right
      (pow_ne_zero _ (hn x hx))
    rw [← hz x hx, pow_add]
    ring
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz'⟩ := hs
    have hb : b ≠ 0 := by
      intro he
      have := lin z hz'
      simp [he, ha] at this
    have hg := Nat.gcd_pos_of_pos_right v hN
    refine le_trans ?_ (card_nthRoots (v.gcd N) (z ^ (v.gcd N)))
    apply Multiset.card_le_card
    apply Finset.val_le_iff_val_subset.mpr
    intro x hx
    have hv : x ^ v = z ^ v := by
      apply mul_left_cancel₀ hb
      exact add_left_cancel ((lin x hx).trans (lin z hz').symm)
    have hgcd : (x / z) ^ v.gcd N = 1 := by
      apply pow_gcd_eq_one.mpr
      constructor
      · rw [div_pow, hv, div_self (pow_ne_zero _ (hn z hz'))]
      · rw [div_pow, h x hx, h z hz', div_one]
    rw [div_pow] at hgcd
    exact (mem_nthRoots hg).mpr ((div_eq_one_iff_eq (pow_ne_zero _ (hn z hz'))).mp hgcd)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Double counting compressed translates. For every grid multiplier, all
original roots give distinct roots on translating the input. -/
theorem translated_card (H S B : Finset K) (W u : ℕ) (p : K → K[X])
    (hn : 0 < H.card) (hS : S ⊆ H)
    (hunit : ∀ y ∈ H, y ≠ 0)
    (hdiv : ∀ x ∈ H, ∀ y ∈ H, x / y ^ u ∈ H)
    (hroot : ∀ x ∈ S, ∀ y ∈ H, (p (x / y ^ u)).eval y = 0)
    (hdeg : ∀ x ∈ H, (p x).natDegree ≤ W)
    (hex : ∀ x ∈ H, p x = 0 → x ∈ B) :
    S.card ≤ W + B.card := by
  classical
  let A (x y : K) : ℕ := if (p x).eval y = 0 then 1 else 0
  have col (y : K) (hy : y ∈ H) : S.card ≤ ∑ x ∈ H, A x y := by
    have hc : S.card ≤ (H.filter fun x => (p x).eval y = 0).card := by
      apply Finset.card_le_card_of_injOn (fun x => x / y ^ u)
      · intro x hx
        exact Finset.mem_filter.mpr ⟨hdiv x (hS hx) y hy, hroot x hx y hy⟩
      · intro x _ z _ he
        exact (div_left_inj₀ (pow_ne_zero u (hunit y hy))).mp he
    simpa [A] using hc
  have row (x : K) (hx : x ∈ H) :
      ∑ y ∈ H, A x y ≤ W + (if x ∈ B then 1 else 0) * H.card := by
    have hc : (H.filter fun y => (p x).eval y = 0).card ≤
        W + (if x ∈ B then 1 else 0) * H.card := by
      by_cases hz : p x = 0
      · simp [hz, hex x hx hz]
      · refine le_trans (card_le_degree_of_subset_roots (p := p x) ?_)
          ((hdeg x hx).trans (Nat.le_add_right _ _))
        intro y hy
        exact (mem_roots hz).mpr (Finset.mem_filter.mp hy).2
    simpa [A] using hc
  have hrows := Finset.sum_le_sum row
  have hcols := Finset.sum_le_sum col
  rw [Finset.sum_comm] at hrows
  have hsum := hcols.trans hrows
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hs : H.card * S.card ≤
      H.card * W + (H ∩ B).card * H.card := by
    simpa using hsum
  have hb : (H ∩ B).card ≤ B.card :=
    Finset.card_le_card (fun _ hx => (Finset.mem_inter.mp hx).2)
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_add]
  rw [Nat.mul_comm (H ∩ B).card H.card] at hs
  exact hs.trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ hb))

/-- One projected residue class with exactly two exponents bounds the full fiber.
The phase identity permits any simultaneous rotation of the compressed exponents.
No dyadic hypothesis or condition on the other residue classes is required. -/
theorem projected_pair (N W u r i v : ℕ) (hN : 0 < N) (H S : Finset K)
    (hH : ∀ x, x ∈ H ↔ x ^ N = 1) (hS : S ⊆ H)
    (E : Finset ℕ) (c : ℕ → K) (f : ℕ → ℕ)
    (hroot : ∀ x ∈ S, ∑ e ∈ E, c e * x ^ e = 0)
    (hw : ∀ e ∈ E, f e ≤ W)
    (hphase : ∀ e ∈ E, ∀ y ∈ H, y ^ f e = y ^ r * (y ^ u) ^ e)
    (hpair : E.filter (fun e => f i = f e) = {i, i+v})
    (hv : 0 < v) (hc : c i ≠ 0) :
    S.card ≤ W + v.gcd N := by
  classical
  let B := H.filter fun x => c i * x ^ i + c (i+v) * x ^ (i+v) = 0
  have hB : B.card ≤ v.gcd N :=
    binomial_card N i v hN B _ _ hc
      (fun x hx => (hH x).mp (Finset.mem_filter.mp hx).1)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  let p (x : K) : K[X] := ∑ e ∈ E, C (c e * x ^ e) * X ^ f e
  have hunit (y : K) (hy : y ∈ H) : y ≠ 0 := by
    intro he
    simpa [he, zero_pow hN.ne'] using (hH y).mp hy
  refine le_trans (translated_card H S B W u p ?_ hS hunit ?_ ?_ ?_ ?_)
    (Nat.add_le_add (Nat.le_refl _) hB)
  · exact Finset.card_pos.mpr ⟨1, (hH 1).mpr (one_pow _)⟩
  · intro x hx y hy
    apply (hH _).mpr
    rw [div_pow, ← pow_mul, Nat.mul_comm u N, pow_mul, (hH y).mp hy, (hH x).mp hx,
      one_pow, div_one]
  · intro x hx y hy
    unfold p
    rw [eval_finsetSum]
    calc
      _ = y ^ r * ∑ e ∈ E, c e * x ^ e := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X, hphase e he y hy]
        calc
          _ = y ^ r * (c e * ((x / y ^ u) ^ e * (y ^ u) ^ e)) := by ring
          _ = _ := by rw [← mul_pow, div_mul_cancel₀ x (pow_ne_zero _ (hunit y hy))]
      _ = 0 := by rw [hroot x hx, mul_zero]
  · intro x _
    exact natDegree_sum_le_of_forall_le E _ fun e he =>
      (natDegree_C_mul_X_pow_le _ _).trans (hw e he)
  · intro x hx hz
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    have he := congrArg (fun q : K[X] => q.coeff (f i)) hz
    change (∑ e ∈ E, C (c e * x ^ e) * X ^ f e : K[X]).coeff (f i) =
      (0 : K[X]).coeff (f i) at he
    rw [finsetSum_coeff, coeff_zero] at he
    simp only [coeff_C_mul_X_pow] at he
    rw [← Finset.sum_filter, hpair, Finset.sum_pair (show i ≠ i+v by omega)] at he
    exact he

#print axioms binomial_card
#print axioms translated_card
#print axioms projected_pair

end ArkLib.ProximityGap.Frontier.QuarterProjectedPacking
