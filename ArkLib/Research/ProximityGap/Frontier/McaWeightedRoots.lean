/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted order of a monic polynomial from its linear factors

Maintain the last index attaining the minimum as factors are adjoined.
This avoids a choice of uniformizer or assumptions on the residue field.
-/

set_option autoImplicit false
namespace ProximityGap.McaWeightedRoots

open Polynomial Finset

variable {K ι : Type*} [Field K]

/-- Closed and open valuation balls in additive notation. -/
def Low (v : K → ℚ) (t : ℚ) (x : K) : Prop := x ≠ 0 → t ≤ v x
def High (v : K → ℚ) (t : ℚ) (x : K) : Prop := x ≠ 0 → t < v x

/-- The valuation of zero is never read. -/
structure LocalOrder (v : K → ℚ) : Prop where
  one : v 1 = 0
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  closed : ∀ {x y t}, Low v t x → Low v t y → Low v t (x-y)
  opened : ∀ {x y t}, High v t x → High v t y → High v t (x-y)

/-- The k-th coefficient is the last one attaining the minimum d
for variable weight r. -/
structure Last (v : K → ℚ) (r : ℚ) (p : K[X]) (d : ℚ) (k : ℕ) : Prop where
  bound : ∀ i : ℕ, Low v (d-r*i) (p.coeff i)
  hit : ¬ High v (d-r*k) (p.coeff k)
  tail : ∀ i : ℕ, k < i → High v (d-r*i) (p.coeff i)

variable {v : K → ℚ} {r d : ℚ} {p : K[X]} {k : ℕ}

private theorem low_zero (t : ℚ) : Low v t 0 := fun h => (h rfl).elim
private theorem high_zero (t : ℚ) : High v t 0 := fun h => (h rfl).elim

private theorem lastX (h : Last v r p d k) : Last v r (p*X) (d+r) (k+1) := by
  have shift (i : ℕ) : d+r-r*((i+1 : ℕ) : ℚ) = d-r*i := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  constructor
  · rintro (_ | i)
    · rw [coeff_mul_X_zero]
      exact low_zero _
    · rw [coeff_mul_X, shift]
      exact h.bound i
  · rw [coeff_mul_X, shift]
    exact h.hit
  · intro i hi
    cases i with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ i =>
      rw [coeff_mul_X, shift]
      exact h.tail i (Nat.lt_of_succ_lt_succ hi)

private theorem lastC (ord : LocalOrder v) (h : Last v r p d k)
    {a : K} (ha : a ≠ 0) : Last v r (p*C a) (d+v a) k := by
  constructor
  · intro i
    rw [coeff_mul_C]
    intro hne
    have hi : p.coeff i ≠ 0 := left_ne_zero_of_mul hne
    rw [ord.mul _ _ hi ha]
    linarith only [h.bound i hi]
  · rw [coeff_mul_C]
    intro hs
    apply h.hit
    intro hi
    have ht := hs (mul_ne_zero hi ha)
    rw [ord.mul _ _ hi ha] at ht
    linarith only [ht]
  · intro i hi
    rw [coeff_mul_C]
    intro hne
    have ht : p.coeff i ≠ 0 := left_ne_zero_of_mul hne
    rw [ord.mul _ _ ht ha]
    linarith only [h.tail i hi ht]

private theorem relax {t u : ℚ} {x : K} (h : Low v u x) (htu : t ≤ u) :
    Low v t x := fun hx => htu.trans (h hx)

private theorem strict {t u : ℚ} {x : K} (h : Low v u x) (htu : t < u) :
    High v t x := fun hx => htu.trans_le (h hx)

private theorem subLeft (ord : LocalOrder v) {q : K[X]} {e : ℚ}
    (hp : Last v r p d (k+1)) (hq : Last v r q e k) (he : d ≤ e) :
    Last v r (p-q) d (k+1) := by
  have tail (i : ℕ) (hi : k < i) : High v (d-r*i) (q.coeff i) :=
    fun hx => lt_of_le_of_lt (show d-r*i ≤ e-r*i by linarith only [he]) (hq.tail i hi hx)
  constructor
  · intro i
    rw [coeff_sub]
    exact ord.closed (hp.bound i) (relax (hq.bound i) (by linarith only [he]))
  · rw [coeff_sub]
    intro hs
    apply hp.hit
    have hn := ord.opened (high_zero (v := v) _) (tail _ (Nat.lt_succ_self k))
    have ht := ord.opened hs hn
    rw [zero_sub, sub_neg_eq_add, sub_add_cancel] at ht
    exact ht
  · intro i hi
    rw [coeff_sub]
    exact ord.opened (hp.tail i hi) (tail i (lt_trans (Nat.lt_succ_self k) hi))

private theorem subRight (ord : LocalOrder v) {q : K[X]} {e : ℚ}
    (hp : Last v r p d (k+1)) (hq : Last v r q e k) (he : e < d) :
    Last v r (p-q) e k := by
  have all (i : ℕ) : High v (e-r*i) (p.coeff i) :=
    strict (hp.bound i) (by linarith only [he])
  constructor
  · intro i
    rw [coeff_sub]
    exact ord.closed (relax (hp.bound i) (by linarith only [he])) (hq.bound i)
  · rw [coeff_sub]
    intro hs
    apply hq.hit
    have ht := ord.opened (all k) hs
    rw [sub_sub_cancel] at ht
    exact ht
  · intro i hi
    rw [coeff_sub]
    exact ord.opened (all i) (hq.tail i hi)

/-- A zero root contributes the full variable weight. -/
def root [DecidableEq K] (v : K → ℚ) (r : ℚ) (a : K) : ℚ :=
  if a = 0 then r else min (v a) r

theorem linear [DecidableEq K] (ord : LocalOrder v) (h : Last v r p d k) (a : K) :
    ∃ j, Last v r (p*(X-C a)) (d + root v r a) j := by
  unfold root
  by_cases ha : a = 0
  · subst a
    simpa using (show ∃ j, Last v r (p*X) (d+r) j from ⟨_, lastX h⟩)
  rw [ite_eq_right ha, mul_sub]
  rcases le_or_gt r (v a) with hr | hr
  · rw [min_eq_right hr]
    exact ⟨_, subLeft ord (lastX h) (lastC ord h ha) (by linarith only [hr])⟩
  · rw [min_eq_left hr.le]
    exact ⟨_, subRight ord (lastX h) (lastC ord h ha) (by linarith only [hr])⟩

/-- Weighted Gauss order formula for a product, allowing repeated roots. -/
theorem weighted [DecidableEq K] (ord : LocalOrder v) (s : Finset ι)
    (x : ι → K) (r : ℚ) :
    ∃ j, Last v r (∏ i ∈ s, (X-C (x i))) (∑ i ∈ s, root v r (x i)) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    refine ⟨0, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · simp [Low, ord.one]
      · simp [Low, coeff_one]
    · simp [High, ord.one]
    · rintro (_ | i) hi
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [High, coeff_one]
  | @insert i s hi ih =>
    obtain ⟨j, hj⟩ := ih
    rw [prod_insert hi, sum_insert hi, mul_comm, add_comm]
    exact linear ord hj (x i)

#print axioms linear
#print axioms weighted

end ProximityGap.McaWeightedRoots
