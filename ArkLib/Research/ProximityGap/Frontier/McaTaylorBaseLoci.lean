/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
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

#print axioms raises
#print axioms numerator
#print axioms quadratic_identity
#print axioms prices
#print axioms full_index_excludes_other
#print axioms exclusive_price
#print axioms budgets

end ProximityGap.McaTaylorBaseLoci
