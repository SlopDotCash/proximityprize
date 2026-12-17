/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Roots

/-!
# Odd power sums and antipodal symmetry: the accident-free range that needs no norm bound

Swarm 2026-12-16, lane 17 (torsion points and vanishing sums).

Let `K` be any field and `s` a finite multiset in `K` with at most `2 * z` elements. If the odd
power sums `p_1, p_3, …, p_{2z-1}` of `s` vanish and the odd integers up to `2z - 1` are
invertible in `K`, then `s` is symmetric under negation (`map_neg_eq_self`). Consequently two
finite sets `A`, `B`, each containing no antipodal pair, with `|A| + |B| ≤ 2z` and equal odd
power sums up to `2z - 1`, are equal (`finset_eq_of_odd_psum_eq`).

This is the Newton-identity doubling of the BCH bound for vectors with entries in `{0, ±1}`:
`z` conditions at the odd frequencies exclude every exchange of weight at most `z`, where the
Vandermonde argument (`BCHVarietyRigidity.lean`) excludes weight at most `z / 2`.

Why it is recorded here: in the single-congruence model of the lane report (two subsets of
`mu_n` in `F_p` with equal power sums at `z` odd frequencies), a coincidence in `F_p` that
does not come from characteristic zero is called an accident. The Parseval norm ceiling
excludes accidents only at tower levels up to a few hundred for prize-sized primes. The
statement below excludes them at every level and every prime larger than `2z`, with no
hypothesis on the order of the roots of unity, in the range `exchange weight ≤ z`. The probe
`scripts/probes/s16_l17_psum_fibre_accidents.py` finds accidents at the first weight not
covered (`z + 1`), so the range is sharp.

The result is elementary and classical in spirit. It moves no benchmark integer of the
proximity-gap targets.
-/

namespace S16L17OddNewton

open Polynomial

variable {K : Type*} [Field K]

/-- Newton's identity for a multiset in a field, obtained from the `MvPolynomial` form. -/
theorem newton_multiset (s : Multiset K) (k : ℕ) :
    (k : K) * s.esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1) ^ a.1 * s.esymm a.1 * (s.map (fun x => x ^ a.2)).sum := by
  obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → K), s = Finset.univ.val.map f := by
    refine ⟨s.toList.length, s.toList.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum (Fin n) K k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Multiset.map_map]
  rfl

/-- Vanishing odd power sums up to `m` force vanishing odd elementary symmetric functions up
to `m`, when the odd integers up to `m` are invertible. -/
theorem esymm_odd_eq_zero (s : Multiset K) (m : ℕ)
    (hchar : ∀ k, Odd k → k ≤ m → (k : K) ≠ 0)
    (hp : ∀ j, Odd j → j ≤ m → (s.map (fun x => x ^ j)).sum = 0) :
    ∀ k, Odd k → k ≤ m → s.esymm k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkm
    have h := newton_multiset s k
    have hz : ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1) ^ a.1 * s.esymm a.1 * (s.map (fun x => x ^ a.2)).sum = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      obtain ⟨hsum, hlt⟩ := hij
      rcases Nat.even_or_odd j with hj | hj
      · have hi : Odd i := by
          by_contra hi'
          rw [Nat.not_odd_iff_even] at hi'
          exact (Nat.not_odd_iff_even.mpr (hi'.add hj)) (hsum ▸ hk)
        simp only
        rw [ih i hlt hi (by omega)]
        ring
      · simp only
        rw [hp j hj (by omega)]
        ring
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hchar k hk hkm)

/-- **Odd Newton rigidity.** A multiset of at most `2z` elements whose odd power sums up to
`2z - 1` vanish is symmetric under negation. -/
theorem map_neg_eq_self (s : Multiset K) (z : ℕ) (hcard : Multiset.card s ≤ 2 * z)
    (hchar : ∀ k, Odd k → k ≤ 2 * z - 1 → (k : K) ≠ 0)
    (hp : ∀ j, Odd j → j ≤ 2 * z - 1 → (s.map (fun x => x ^ j)).sum = 0) :
    s.map Neg.neg = s := by
  have hodd : ∀ k, Odd k → s.esymm k = 0 := by
    intro k hk
    by_cases hkm : k ≤ 2 * z - 1
    · exact esymm_odd_eq_zero s _ hchar hp k hk hkm
    · have hlt : Multiset.card s < k := by
        obtain ⟨r, rfl⟩ := hk
        omega
      simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ hlt]
  have hpoly : ((s.map Neg.neg).map fun t => (X : K[X]) - C t).prod =
      (s.map fun t => (X : K[X]) - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      Multiset.card_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.esymm_neg]
    rcases Nat.even_or_odd j with hj | hj
    · simp [hj.neg_one_pow]
    · rw [hodd j hj]
      simp
  have h := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h

/-- A multiset with no antipodal pair, at most `2z` elements and vanishing odd power sums up
to `2z - 1` is empty. -/
theorem eq_zero_of_no_antipodal (s : Multiset K) (z : ℕ) (hcard : Multiset.card s ≤ 2 * z)
    (hchar : ∀ k, Odd k → k ≤ 2 * z - 1 → (k : K) ≠ 0)
    (hp : ∀ j, Odd j → j ≤ 2 * z - 1 → (s.map (fun x => x ^ j)).sum = 0)
    (hs : ∀ y ∈ s, -y ∉ s) : s = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne
  have hsym := map_neg_eq_self s z hcard hchar hp
  have hy' : y ∈ s.map Neg.neg := by
    rw [hsym]
    exact hy
  obtain ⟨x, hx, hxy⟩ := Multiset.mem_map.mp hy'
  have : -y ∈ s := by
    have : x = -y := by rw [← hxy, neg_neg]
    exact this ▸ hx
  exact hs y hy this

/-- **Accident-free range without a norm bound.** Two finite sets, each free of antipodal
pairs, with `|A| + |B| ≤ 2z` and equal odd power sums `p_1, p_3, …, p_{2z-1}`, are equal.
Valid in every field in which the odd integers up to `2z - 1` are nonzero; in particular in
`F_p` for every prime `p > 2z`. -/
theorem finset_eq_of_odd_psum_eq [DecidableEq K] (A B : Finset K) (z : ℕ)
    (hcard : A.card + B.card ≤ 2 * z)
    (hchar : ∀ k, Odd k → k ≤ 2 * z - 1 → (k : K) ≠ 0)
    (hA : ∀ x ∈ A, -x ∉ A) (hB : ∀ x ∈ B, -x ∉ B)
    (hp : ∀ j, Odd j → j ≤ 2 * z - 1 → ∑ x ∈ A, x ^ j = ∑ x ∈ B, x ^ j) :
    A = B := by
  set s : Multiset K := A.val + B.val.map Neg.neg with hs
  have hscard : Multiset.card s ≤ 2 * z := by
    simpa [hs] using hcard
  have hsp : ∀ j, Odd j → j ≤ 2 * z - 1 → (s.map (fun x => x ^ j)).sum = 0 := by
    intro j hj hjm
    have h1 : (A.val.map (fun x => x ^ j)).sum = ∑ x ∈ A, x ^ j := rfl
    have h2 : ((B.val.map Neg.neg).map (fun x => x ^ j)).sum = -∑ x ∈ B, x ^ j := by
      rw [Multiset.map_map]
      have : (fun x : K => x ^ j) ∘ Neg.neg = fun x => -(x ^ j) := by
        funext x
        simp [hj.neg_pow]
      rw [this, ← Finset.sum_neg_distrib]
      rfl
    rw [hs, Multiset.map_add, Multiset.sum_add, h1, h2, hp j hj hjm, add_neg_cancel]
  have hsym := map_neg_eq_self s z hscard hchar hsp
  have hsym' : A.val.map Neg.neg + B.val = A.val + B.val.map Neg.neg := by
    have : s.map Neg.neg = A.val.map Neg.neg + B.val := by
      rw [hs, Multiset.map_add, Multiset.map_map]
      congr 1
      have : (Neg.neg : K → K) ∘ Neg.neg = id := by
        funext x
        simp
      rw [this, Multiset.map_id]
    rw [← this, hsym]
  have hneg : ∀ (C : Finset K) (x : K), x ∈ C.val.map Neg.neg → -x ∈ C := by
    intro C x hx
    obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hx
    have : y = -x := by rw [← hyx, neg_neg]
    exact this ▸ hy
  ext x
  constructor
  · intro hx
    have h1 : x ∈ A.val.map Neg.neg + B.val := by
      rw [hsym']
      exact Multiset.mem_add.mpr (Or.inl hx)
    rcases Multiset.mem_add.mp h1 with h | h
    · exact absurd (hneg A x h) (hA x hx)
    · exact h
  · intro hx
    have h1 : x ∈ A.val + B.val.map Neg.neg := by
      rw [← hsym']
      exact Multiset.mem_add.mpr (Or.inr hx)
    rcases Multiset.mem_add.mp h1 with h | h
    · exact h
    · exact absurd (hneg B x h) (hB x hx)

end S16L17OddNewton

#print axioms S16L17OddNewton.newton_multiset
#print axioms S16L17OddNewton.esymm_odd_eq_zero
#print axioms S16L17OddNewton.map_neg_eq_self
#print axioms S16L17OddNewton.eq_zero_of_no_antipodal
#print axioms S16L17OddNewton.finset_eq_of_odd_psum_eq
