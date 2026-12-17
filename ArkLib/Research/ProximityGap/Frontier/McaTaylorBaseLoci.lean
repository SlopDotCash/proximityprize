/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Weighted vanishing of the regular MCA terminal numerators

The generators have weights 3, 2, 1, 1 respectively. The derivative proof
uses just the product rule and the identities on S and R. This formalizes
the linear last-jet filtration. The capped Hilbert and deformation arguments
are written separately in `mca-taylor-base-loci.md`.
-/

set_option autoImplicit false

namespace ProximityGap.McaTaylorBaseLoci

variable {K : Type*} [CommRing K]

/-- Span of products divisible by a monomial of at least the indicated weight. -/
inductive Order (S R A B : K) : ℕ → K → Prop where
  | zero (x : K) : Order S R A B 0 x
  | add {n x y} : Order S R A B n x → Order S R A B n y → Order S R A B n (x + y)
  | mul {n x y} : Order S R A B n x → Order S R A B n (y * x)
  | lower {n m x} : n ≤ m → Order S R A B m x → Order S R A B n x
  | s {n x} : Order S R A B n x → Order S R A B (n + 3) (S * x)
  | r {n x} : Order S R A B n x → Order S R A B (n + 2) (R * x)
  | a {n x} : Order S R A B n x → Order S R A B (n + 1) (A * x)
  | b {n x} : Order S R A B n x → Order S R A B (n + 1) (B * x)

variable {S R A B : K}

/-- Each occurrence of V on a coefficient introduces at least two units. -/
private theorem coefficient {V : K → K} (coeff : ∀ y, ∃ a b, V y = S * a + R * b)
    {x : K} {n : ℕ} (hx : Order S R A B n x) (y : K) :
    Order S R A B (n + 2) (V y * x) := by
  obtain ⟨a, b, h⟩ := coeff y
  rw [h, add_mul, mul_assoc, mul_assoc]
  exact .add (.lower (by omega : n + 2 ≤ n + 3) (.s (.mul hx))) (.r (.mul hx))

/-- The linear case of the product filtration, with no independence hypothesis. -/
theorem raises (V : K → K) (add : ∀ x y, V (x + y) = V x + V y)
    (prod : ∀ x y, V (x * y) = V x * y + x * V y)
    (coeff : ∀ y, ∃ a b, V y = S * a + R * b)
    (vs : V S = S * A) (vr : ∃ c, V R = S * c - R * B)
    {x : K} {n : ℕ} (hx : Order S R A B n x) :
    Order S R A B (n + 1) (V x) := by
  induction hx with
  | zero x =>
    have h := coefficient coeff (Order.zero (S := S) (R := R) (A := A) (B := B) 1) x
    rw [mul_one] at h
    exact .lower (by decide : 0 + 1 ≤ 0 + 2) h
  | add h₁ h₂ i₁ i₂ => rw [add]; exact .add i₁ i₂
  | @mul n x y h ih =>
    rw [prod]
    exact .add (.lower (by omega : n + 1 ≤ n + 2) (coefficient coeff h y)) (.mul ih)
  | lower h _ ih => exact .lower (Nat.add_le_add_right h _) ih
  | s h ih =>
    rw [prod, vs, mul_assoc]
    exact .add (.s (.a h)) (.s ih)
  | r h ih =>
    obtain ⟨c, hc⟩ := vr
    rw [prod, hc, sub_mul, mul_assoc, mul_assoc, sub_eq_add_neg, ← neg_one_mul]
    exact .add (.add (.s (.mul h)) (.mul (.r (.b h)))) (.r ih)
  | a h ih =>
    rw [prod]
    exact .add (coefficient coeff h _) (.a ih)
  | b h ih =>
    rw [prod]
    exact .add (coefficient coeff h _) (.b ih)

/-- The stronger starting order of the first numerator survives all subsequent steps. -/
theorem numerator (V N : ℕ → K) (D : K → K)
    (rise : ∀ n x, Order S R A B n x → Order S R A B (n + 1) (D x))
    (start : N 1 = -R)
    (step : ∀ i, N (i + 1) = D (N i) - V i * (A * N i)) (j : ℕ) :
    Order S R A B (j + 2) (N (j + 1)) := by
  induction j with
  | zero =>
    rw [start, ← mul_neg_one]
    exact .r (.zero _)
  | succ j ih =>
    rw [step, sub_eq_add_neg, ← neg_mul]
    exact .add (rise _ _ ih) (.mul (.a ih))

/-- The graph-coordinate numerator of the extra quadratic generator. -/
theorem quadratic_identity (C U W Z u : K) :
    C * (Z - (U + W) * u + C * u^2) = C * Z - (U + W) * (C * u) + (C * u)^2 := by ring

/-- Integer check of all three normalized costs using a common denominator. -/
def price (k a t j den : ℕ) : ℕ :=
  ((k + 2)^4 * (6 * t) - (k - a - 1)^4 * j + (6 * den - 1)) / (6 * den)

theorem prices :
    price (2^27) 1 3573025 4386521 8 = 115282718335872448338277821101482534223 ∧
    price (2^26) 2 (3 * 524715875) (8 * 250680410) 216 =
      116427353016181800195975831607471290029 ∧
    price (2^26) 2 (3 * 522365035) (8 * 249557324) 216 =
      115905731404308491931513742811125910829 := by decide

/-- A removal using the whole index leaves no room for another strict
factor, even if the total was only bounded from above. -/
theorem full_index_excludes_other {total active remainder : ℕ}
    (budget : active + remainder ≤ total) (full : total ≤ active) :
    remainder = 0 := by omega

/-- Given the exclusive alternatives, there is no second charge alongside
the source that removes the whole product. -/
theorem exclusive_price {reservedFee isolated prior final bill : ℕ}
    (h : bill ≤ reservedFee + isolated ∨ bill ≤ reservedFee + prior + final) :
    bill ≤ reservedFee + max isolated (prior + final) := by omega

/-- Arithmetic at the two new complete bills. These are supplied bounds
from the full finite replays. The kernel checks the sums and thresholds. -/
theorem budgets :
    154086482398767576553496486494948977537 + 8705223191079875325668031952546948 =
      (154095187621958656428822154526901524485 : ℕ) ∧
    151007618054719530578668461998874870313 + 3087569567239125850153692528026654172 =
      (154095187621958656428822154526901524485 : ℕ) ∧
    2^30 - 321941105 + 1 = (751800720 : ℕ) ∧
    2^30 - 213588320 + 1 = (860153505 : ℕ) := by decide

/-- An affine interpolation of the unnormalized root and excess prices
preserves a strict root contradiction. The weights absorb the two positive
endpoint denominators as well as the distances to the opposite endpoints. -/
theorem interpolate_root_gap {m n a b p q sites roots : ℕ}
    (positive : 0 < m + n) (lo : a * sites < p * roots) (hi : b * sites < q * roots) :
    (m * a + n * b) * sites < (m * p + n * q) * roots := by
  simp only [Nat.add_mul, Nat.mul_assoc]
  by_cases hm : 0 < m
  · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lo hm)
      (Nat.mul_le_mul_left n hi.le)
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left m lo.le)
      (Nat.mul_lt_mul_of_pos_left hi (by omega))

/-- The two endpoint root comparisons for E3 and the uniform E2d comparison.
The E3 lower-height comparison reverses one agreement lower. -/
theorem offcore_root_prices :
    (2 * 65927 - 115) * 2^30 < (2 * 887723 * (4 * 321908073 - 9 * 134217727) : ℕ) ∧
    (65927 - 418) * 2^30 < (886276 * (4 * 321908073 - 9 * 134217727) : ℕ) ∧
    (65927 - 500) * 2^30 < (886800 * (4 * 321908073 - 9 * 134217727) : ℕ) ∧
    2 * 887723 * (4 * 321908072 - 9 * 134217727) < ((2 * 65928 - 115) * 2^30 : ℕ) ∧
    2^30 - 321908073 + 1 = (751833752 : ℕ) := by decide

/-- Two sides of the weighted surplus comparison, clearing the slope
denominator and the half-integral baseline. The pair is cost and income. -/
def weightedContactBill (hits twiceBaseline fourthPrice : ℕ) : ℕ × ℕ :=
  let sites := 2^30
  let degree := 2^27 - 1
  let r := 10^6
  let b := 4 * r
  let h := 10^13
  let layers := (b + 1) * (h + 1) - b * (b + 1) / 2
  let moment := (h + 1) * b * (b + 1) / 2 - b * (b + 1) * (2 * b + 1) / 6
  let single := (h + 1) * (r * (r + 1) / 2)
  let extra := (h + 1) * (b * (b + 1) / 2) - single
  let slope := sites * 123977
  let gap := slope - 10^8 * fourthPrice
  let gain := 3 * layers * r - extra
  let allowance := 2 * (321974000 - hits) - twiceBaseline
  (2 * gap * (degree * moment + sites * single) +
    gain * (2 * slope * (9 * degree) + 10^8 * sites * allowance),
   2 * gap * layers * r * hits + gain * 2 * slope * (4 * hits))

/-- The left and right endpoint prices for E3 and the common E2d price.
The first E3 comparison fails at the next error count. -/
theorem weighted_contact_prices :
    let left := weightedContactBill 321904828 115 887723
    let r := weightedContactBill 321904828 836 886276
    let p := weightedContactBill 321904828 1000 886800
    let prev := weightedContactBill 321904827 115 887723
    left.1 < left.2 ∧ r.1 < r.2 ∧ p.1 < p.2 ∧ prev.2 ≤ prev.1 ∧
    2^30 - 321904828 + 1 = (751836997 : ℕ) ∧
    154093507554144523969230563360510234138 + 1680067814132459591591166391290347 =
      (154095187621958656428822154526901524485 : ℕ) := by decide

/-! ## Vertical orders away from a repeated linear factor

Remove the core of a fourth or fifth power. The remaining primitive
polynomial has degree at most three or one respectively. The geometric
inputs are an upper order from this degree, the order-four chart identity,
the two global budgets and the off-core lower bound from complementary
interpolation. See `dual-contact-eighth.md` and `mca-taylor-dual.md`.
-/

/-- Charge `t` units on every site outside the core. The degree `d` of
the remaining primitive polynomial permits at most `d` extra orders. -/
theorem vertical_sum {ι : Type*} (S T : Finset ι) (hsub : T ⊆ S)
    (v g order : ι → ℕ) (c : ι → ℚ) (t d : ℕ) (p : ℚ)
    (hp : 0 ≤ p) (hd : 2 * t + d ≤ 5) (ht : (t : ℚ) * p ≤ 2686000)
    (hprim : ∀ i ∈ T, order i ≤ 2 * v i + d)
    (hchart : ∀ i ∈ T, 4 ≤ g i → 4 ≤ order i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hlow : ∀ i ∈ T, g i < 4 → 2686000 ≤ c i) :
    (T.card : ℚ) * (t * p) ≤ (∑ i ∈ S, (v i : ℚ)) * p + ∑ i ∈ S, c i := by
  have point (i : ι) (hi : i ∈ T) : (t : ℚ) * p ≤ (v i : ℚ) * p + c i := by
    by_cases hg : g i < 4
    · exact (ht.trans (hlow i hi hg)).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp))
    have h₁ := hprim i hi
    have h₂ := hchart i hi (by omega)
    have hv : (t : ℚ) ≤ v i := by exact_mod_cast (show t ≤ v i by omega)
    exact (mul_le_mul_of_nonneg_right hv hp).trans (le_add_of_nonneg_right (hc i (hsub hi)))
  calc
    _ = ∑ _i ∈ T, ((t : ℚ) * p) := by simp
    _ ≤ ∑ i ∈ T, ((v i : ℚ) * p + c i) := Finset.sum_le_sum point
    _ ≤ ∑ i ∈ S, ((v i : ℚ) * p + c i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) (hc i hi)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- The vertical and slope budgets absorb the contact charges on the full grid. -/
theorem one_five_budget (m v c u excess A D n slope : ℚ)
    (hu : 0 ≤ u) (he : 0 ≤ excess) (hs : 886694 ≤ n * slope)
    (hoff : 2 * A - 3 * D - (A - 2 * D) / 1024 - 2 * u ≤ m)
    (hdegree : v + 5 * u ≤ 2 * D + excess)
    (hcount : m * (2 * 886694) ≤ v * 886694 + c)
    (hprice : c + n * slope * excess ≤ n * (321974000 - A)) :
    (4 - 1 / 512) * (A - 2 * D) * 886694 ≤ n * (321974000 - A) := by
  linarith only [hu, hoff, hdegree, hcount, hprice, mul_le_mul_of_nonneg_right hs he]

/-- First integral agreement at which the isolated comparison is strict.
Availability of the geometric inputs at that agreement is a separate question. -/
theorem one_five_threshold :
    let left (a : ℚ) := 1073741824 * (321974000 - a)
    let right (a : ℚ) := (4 - 1 / 512) * (a - 2 * 134217727) * 886694
    left 321797820 < right 321797820 ∧ right 321797819 ≤ left 321797819 := by
  norm_num

/-- Exclusion under explicit chart, contact, degree and off-core hypotheses.
The lower bound on `T.card` is only needed in the large off-family branch. -/
theorem one_five_exclusion {ι : Type*} (S T : Finset ι) (hsub : T ⊆ S)
    (hn : S.card = 2 ^ 30) (v g order : ι → ℕ) (c : ι → ℚ) (u excess A : ℚ)
    (ha : 321797820 ≤ A) (hu : 0 ≤ u) (he : 0 ≤ excess)
    (hprim : ∀ i ∈ T, order i ≤ 2 * v i + 1)
    (hchart : ∀ i ∈ T, 4 ≤ g i → 4 ≤ order i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hlow : ∀ i ∈ T, g i < 4 → 2686000 ≤ c i)
    (hdegree : (∑ i ∈ S, (v i : ℚ)) + 5 * u ≤ 2 * 134217727 + excess)
    (hprice : (∑ i ∈ S, c i) + (S.card : ℚ) * (123977 / 10^8) * excess ≤
      (S.card : ℚ) * (321974000 - A))
    (hoff : 2 * A - 3 * 134217727 - (A - 2 * 134217727) / 1024 - 2 * u ≤ (T.card : ℚ)) :
    False := by
  have hsum := vertical_sum S T hsub v g order c 2 1 886694
    (by norm_num) (by decide) (by norm_num) hprim hchart hc hlow
  norm_num at hsum
  have hs : (886694 : ℚ) ≤ (S.card : ℚ) * (123977 / 10^8) := by rw [hn]; norm_num
  have h := one_five_budget T.card (∑ i ∈ S, (v i : ℚ)) (∑ i ∈ S, c i) u excess A
    134217727 S.card (123977 / 10^8) hu he hs hoff hdegree (by norm_num; exact hsum) hprice
  rw [hn] at h
  norm_num at h
  linarith only [ha, h]

/-- A cubic remainder and the fourth power use one unit at the larger price. -/
theorem cubic_four_exclusion {ι : Type*} (S T : Finset ι) (hsub : T ⊆ S)
    (hn : S.card = 2 ^ 30) (v g order : ι → ℕ) (c : ι → ℚ) (u excess A : ℚ)
    (ha : 321867189 ≤ A) (hu : 0 ≤ u) (he : 0 ≤ excess)
    (hprim : ∀ i ∈ T, order i ≤ 2 * v i + 3)
    (hchart : ∀ i ∈ T, 4 ≤ g i → 4 ≤ order i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hlow : ∀ i ∈ T, g i < 4 → 2686000 ≤ c i)
    (hdegree : (∑ i ∈ S, (v i : ℚ)) + 4 * u ≤ 134217727 + excess)
    (hprice : (∑ i ∈ S, c i) + (S.card : ℚ) * (1 / 1000) * excess ≤
      (S.card : ℚ) * (321974000 - A))
    (hoff : 2 * A - 3 * 134217727 - (A - 2 * 134217727) / 1024 - 2 * u ≤ (T.card : ℚ)) :
    False := by
  have hsum := vertical_sum S T hsub v g order c 1 3 1073741
    (by norm_num) (by decide) (by norm_num) hprim hchart hc hlow
  rw [hn] at hprice
  norm_num at hprice hsum
  linarith only [ha, hu, he, hdegree, hprice, hoff, hsum]

#print axioms vertical_sum
#print axioms cubic_four_exclusion
#print axioms one_five_budget
#print axioms one_five_threshold
#print axioms one_five_exclusion

#print axioms raises
#print axioms numerator
#print axioms quadratic_identity
#print axioms prices
#print axioms full_index_excludes_other
#print axioms exclusive_price
#print axioms budgets
#print axioms interpolate_root_gap
#print axioms offcore_root_prices
#print axioms weighted_contact_prices

end ProximityGap.McaTaylorBaseLoci
