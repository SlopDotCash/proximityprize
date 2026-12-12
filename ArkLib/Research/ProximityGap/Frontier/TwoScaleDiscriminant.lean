/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discriminant cost at two scales

Splitting a normalized root weight into its lower and upper halves
strengthens the pair bound by the square of the difference of the
two multiplicities. The shifted population estimate uses integral
multiplicities and a supporting line for each ordinate degree.
-/

namespace ProximityGap.TwoScaleDiscriminant

open Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Lower half, scaled to have range [0,1]. -/
def low (x : R) : R := min 1 (2 * x)

/-- Upper half with the same normalization. -/
def high (x : R) : R := 2 * x - low x

theorem half_bounds {x : R} (hx : 0 ≤ x ∧ x ≤ 1) :
    x ≤ low x ∧ low x ≤ 1 ∧ 0 ≤ high x ∧ high x ≤ 1 := by
  unfold high low
  rcases le_total 1 (2*x) with h | h
  · rw [min_eq_left h]
    exact ⟨hx.2, le_rfl, sub_nonneg.mpr h, by linarith [hx.2]⟩
  · rw [min_eq_right h, sub_self]
    exact ⟨by linarith [hx.1], h, le_rfl, zero_le_one⟩

/-- The two products pay for at most twice the smaller weight. -/
theorem two_products {x y : R} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    low x * low y + high x * high y ≤ 2 * min x y := by
  obtain ⟨hxl, hxl', hxh, hxh'⟩ := half_bounds hx
  obtain ⟨hyl, hyl', hyh, hyh'⟩ := half_bounds hy
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact (add_le_add (mul_le_of_le_one_right (hx.1.trans hxl) hyl')
      (mul_le_of_le_one_right hxh hyh')).trans_eq (by unfold high; ring)
  · rw [min_eq_right h]
    exact (add_le_add (mul_le_of_le_one_left (hy.1.trans hyl) hxl')
      (mul_le_of_le_one_left hyh hxh')).trans_eq (by unfold high; ring)

/-- Ordered sum of minima over distinct indices. -/
def pairMin (S : Finset ι) (w : ι → R) : R :=
  (∑ i ∈ S, ∑ j ∈ S, min (w i) (w j)) - ∑ i ∈ S, w i

/-- The lower and upper sums are b+y and b−y. Include the diagonal
while summing the two products, then deduct its exact cost b. -/
theorem pair_bound (S : Finset ι) (w : ι → R) {b y : R}
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hb : b = ∑ i ∈ S, w i) (hy : y = (∑ i ∈ S, low (w i)) - b) :
    b * (b - 1) + y ^ 2 ≤ pairMin S w := by
  have h := sum_le_sum fun i hi => sum_le_sum fun j hj => two_products (hw i hi) (hw j hj)
  have hlow : (∑ i ∈ S, low (w i)) = b + y := by rw [hy]; ring
  have hhigh : (∑ i ∈ S, high (w i)) = b - y := by
    simp only [high, sum_sub_distrib, ← mul_sum, ← hb, hlow]
    ring
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hlow, hhigh] at h
  unfold pairMin
  rw [← hb]
  linarith only [h]

/-- Root valuation truncated to the unit interval. -/
def weight (v : R) : R := min 1 (max 0 v)

/-- The lower half computes the multiplicity at scale two. -/
theorem low_weight (v : R) : low (weight v) = min 1 (2 * max 0 v) := by
  unfold low weight
  rcases le_total 1 (max 0 v) with h | h
  · rw [min_eq_left h, min_eq_left (show (1 : R) ≤ 2 * 1 by linarith),
      min_eq_left (show (1 : R) ≤ 2 * max 0 v by linarith)]
  · rw [min_eq_right h]

/-- The difference lies between zero and the smaller of b and u−b. -/
theorem difference_range (S : Finset ι) (w : ι → R) {b y : R}
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hb : b = ∑ i ∈ S, w i) (hy : y = (∑ i ∈ S, low (w i)) - b) :
    0 ≤ y ∧ y ≤ b ∧ b + y ≤ S.card := by
  have h₁ := sum_le_sum fun i hi => (half_bounds (hw i hi)).1
  have h₂ := sum_le_sum fun i hi => (half_bounds (hw i hi)).2.1
  have h₃ : (∑ i ∈ S, low (w i)) ≤ ∑ i ∈ S, 2 * w i :=
    sum_le_sum fun _ _ => min_le_right _ _
  rw [sum_const, nsmul_eq_mul, mul_one] at h₂
  rw [← mul_sum] at h₃
  constructor
  · linarith only [hy, hb, h₁]
  exact ⟨by linarith only [hy, hb, h₃], by linarith only [hy, h₂]⟩

private theorem adjusted_min {x y d : R} (h : min x y ≤ d) :
    min (weight x) (weight y) ≤ d + max 0 (-x) + max 0 (-y) := by
  have hx := le_max_left (0 : R) (-x)
  have hy := le_max_left (0 : R) (-y)
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy] at h
    refine (min_le_left _ _).trans ((min_le_right _ _).trans (max_le ?_ ?_))
    · linarith only [h, hy, le_max_right (0 : R) (-x)]
    · linarith only [h, hx, hy]
  · rw [min_eq_right hyx] at h
    refine (min_le_right _ _).trans ((min_le_right _ _).trans (max_le ?_ ?_))
    · linarith only [h, hx, le_max_right (0 : R) (-y)]
    · linarith only [h, hx, hy]

/-- The two Gauss identities, leading valuation, ultrametric inequality and
discriminant formula give the two-scale bound including negative valuations. -/
theorem discriminant (S : Finset ι) (v : ι → R) (d : ι → ι → R)
    {lead b m ord : R}
    (hd : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → min (v i) (v j) ≤ d i j)
    (hbase : lead = ∑ i ∈ S, max 0 (-v i))
    (hb : b = ∑ i ∈ S, weight (v i))
    (hm : m = ∑ i ∈ S, min 1 (2 * max 0 (v i)))
    (ho : (∑ i ∈ S, ∑ j ∈ S, d i j) - (∑ i ∈ S, d i i) +
      2 * ((S.card : R) - 1) * lead ≤ ord) :
    b * (b - 1) + (m - b) ^ 2 ≤ ord := by
  classical
  let w (i : ι) := weight (v i)
  have hw (i : ι) (_ : i ∈ S) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  refine (pair_bound S w hw hb (by simp only [w, low_weight, hm])).trans ?_
  let e (i j : ι) := d i j + max 0 (-v i) + max 0 (-v j)
  calc
    pairMin S w ≤ (∑ i ∈ S, ∑ j ∈ S, e i j) - ∑ i ∈ S, e i i := by
      unfold pairMin
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      have he := sum_erase_eq_sub (s := S) (f := fun j => min (w i) (w j)) hi
      rw [min_self] at he
      rw [← he, ← sum_erase_eq_sub (f := e i) hi]
      refine sum_le_sum fun j hj => ?_
      exact adjusted_min (hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
    _ = (∑ i ∈ S, ∑ j ∈ S, d i j) - (∑ i ∈ S, d i i) +
        2 * ((S.card : R) - 1) * lead := by
      simp only [e, hbase, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ ord := ho

/-- Twelve times the excess-height slope, indexed by k = u−1. -/
def slope (k : ℕ) : ℕ :=
  if k = 1 ∨ k = 2 then 12 else if k = 4 then 16 else if k = 5 then 15 else 18

private theorem small_degree :
    ∀ k : Fin 8, 0 < k.val → ∀ b y : Fin 9, y.val ≤ b.val → b.val + y.val ≤ k.val + 1 →
      6 * k.val * (8 * b.val + 2 * y.val - 3 * (k.val + 1)) +
          slope k.val * k.val * (k.val + 1) ≤
        18 * k.val * (k.val + 1) + 2 * slope k.val * (b.val * (b.val - 1) + y.val ^ 2) := by
  decide +kernel

/-- Above degree eight, completing two squares works without the upper bounds
on the two multiplicities. The remaining quadratic is k²−6k−9. -/
private theorem large_degree {k : ℕ} (hk : 8 ≤ k) (b y : ℕ) :
    k * (8 * b + 2 * y - 3 * (k + 1)) ≤ 6 * (b * (b - 1) + y ^ 2) := by
  have he : b * (b - 1) + b = b * b := by
    cases b with
    | zero => simp
    | succ b => rw [Nat.succ_sub_one]; ring
  have h : (k : ℤ) * (8 * b + 2 * y) + 6 * b ≤
      6 * ((b : ℤ) * b + y ^ 2) + 3 * k * (k + 1) := by
    have hp : 0 ≤ (k : ℤ) - 8 := by omega
    linarith only [hp, sq_nonneg ((k : ℤ) - 8),
      sq_nonneg (6 * (b : ℤ) - (4 * k + 3)), sq_nonneg (6 * (y : ℤ) - k)]
  have h' : k * (8 * b + 2 * y) + 6 * b ≤ 6 * (b * b + y ^ 2) + 3 * k * (k + 1) := by
    exact_mod_cast h
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  linarith only [he, h']

/-- Local supporting line with denominators cleared for all u = k+1 ≥ 2.
Natural subtraction takes the positive part of the shifted charge. -/
theorem supporting_line {k b y c : ℕ} (hk : 0 < k) (hy : y ≤ b)
    (hu : b + y ≤ k + 1) (hc : b * (b - 1) + y ^ 2 ≤ c) :
    6 * k * (8 * b + 2 * y - 3 * (k + 1)) + slope k * k * (k + 1) ≤
      18 * k * (k + 1) + 2 * slope k * c := by
  by_cases h : k < 8
  · have hs := small_degree ⟨k, h⟩ hk ⟨b, by omega⟩ ⟨y, by omega⟩ hy hu
    exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
  · have hs : slope k = 18 := by
      unfold slope
      split_ifs <;> omega
    rw [hs]
    linarith only [large_degree (k := k) (by omega) b y, hc]

/-- Summing the shifted charges gives 3nu/8 + 3(H−uD)/2 before
clearing the denominator eight. This uses only 2D ≤ n. -/
theorem sum_shift (sites : Finset ι) (b y ord : ι → ℕ) {H D k : ℕ}
    (hk : 0 < k) (hn : 2 * D ≤ sites.card) (hh : (k + 1) * D ≤ H)
    (hy : ∀ i ∈ sites, y i ≤ b i ∧ b i + y i ≤ k + 1)
    (ho : ∀ i ∈ sites, b i * (b i - 1) + y i ^ 2 ≤ ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    (∑ i ∈ sites, (8 * b i + 2 * y i - 3 * (k + 1))) ≤
      3 * sites.card * (k + 1) + 12 * (H - (k + 1) * D) := by
  have hl := sum_le_sum fun i hi =>
    supporting_line hk (hy i hi).1 (hy i hi).2 (ho i hi)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, ← mul_sum] at hl
  simp only [nsmul_eq_mul, Nat.cast_id] at hl
  have hs : slope k ≤ 18 := by unfold slope; split_ifs <;> decide
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_sub_cancel_left]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 * k by positivity)
  linarith only [hl, Nat.mul_le_mul_left (2 * slope k) hdeg,
    Nat.mul_le_mul_right (slope k * k * (k + 1)) hn, Nat.mul_le_mul_right (k * x) hs]

/-- Convert the root estimates into the natural-number hypotheses of the
shifted counting theorem, using ordinary b and weight-two m. -/
theorem site_inputs (S : Finset ι) (v : ι → R) (d : ι → ι → R)
    {lead : R} {b m ord : ℕ}
    (hd : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → min (v i) (v j) ≤ d i j)
    (hbase : lead = ∑ i ∈ S, max 0 (-v i))
    (hb : (b : R) = ∑ i ∈ S, weight (v i))
    (hm : (m : R) = ∑ i ∈ S, min 1 (2 * max 0 (v i)))
    (ho : (∑ i ∈ S, ∑ j ∈ S, d i j) - (∑ i ∈ S, d i i) +
      2 * ((S.card : R) - 1) * lead ≤ ord) :
    b ≤ m ∧ (m - b ≤ b ∧ b + (m - b) ≤ S.card) ∧
      b * (b - 1) + (m - b) ^ 2 ≤ ord := by
  have hw (i : ι) (_ : i ∈ S) : 0 ≤ weight (v i) ∧ weight (v i) ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨h₀, h₁, h₂⟩ := difference_range S _ (y := (m : R) - b) hw hb
    (by simp only [low_weight, hm])
  have hbm : b ≤ m := Nat.cast_le.mp (sub_nonneg.mp h₀)
  refine ⟨hbm, ⟨?_, ?_⟩, ?_⟩
  · apply (Nat.cast_le (α := R)).mp
    rwa [Nat.cast_sub hbm]
  · apply (Nat.cast_le (α := R)).mp
    rwa [Nat.cast_add, Nat.cast_sub hbm]
  · have h := discriminant S v d hd hbase hb hm ho
    apply (Nat.cast_le (α := R)).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hbm]
    cases b with
    | zero => simpa using h
    | succ b => rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h

#print axioms site_inputs
#print axioms supporting_line
#print axioms sum_shift
#print axioms half_bounds
#print axioms two_products
#print axioms pair_bound
#print axioms low_weight
#print axioms difference_range
#print axioms discriminant
end ProximityGap.TwoScaleDiscriminant
