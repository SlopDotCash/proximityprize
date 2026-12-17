/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Full three-line pencils on 32 distinct sites

This file checks the two normalized eleven-site obstructions, proves the
line prices for arbitrary finite pencils, and bounds near-extremal pencils.
The projection, plane profile enumeration and propagation between planes
are separate arguments in `docs/research/proximity-gap/affine-line-pencils.md`.
-/

set_option autoImplicit false

namespace ProximityGap.AffineLinePencils

section Packing

variable {F : Type*} [Field F]

/-- When the two used low pairs share one high point, the normalized
coordinates force the high points 5 and 6 to coincide. -/
theorem shared_high (y u v t s : F) (odd : (2 : F) ≠ 0) (hne : u ≠ v)
    (a : 0 = 1-u+t) (b : y = 1-v+t)
    (c : -u = y-1+s) (d : -v = -1+s) : False := by
  have h : (2 : F) * (u-v) = 0 := by linear_combination a - b - c + d
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left odd))

/-- If the two high points differ, the two parallel classes give
opposite horizontal differences. -/
theorem distinct_high (x y t : F) (odd : (2 : F) ≠ 0) (ht : t ≠ 0) (hx : x ≠ 1)
    (ab : y = 1+t*(1-x)) (cd : y = 1+t*(x-1)) : False := by
  have h : (2 : F) * t * (x-1) = 0 := by linear_combination ab - cd
  exact hx (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero odd ht)))

end Packing

/-- Four times lcm(1,...,15), a common denominator for all line charges. -/
def scale : ℕ := 1441440

/-- Reciprocal site charge, in units of `1 / scale`. -/
def debit (d : ℕ) : ℕ := 17 * scale / (4*d)

/-- The price paid to a full three-line by a plane with c other incident lines. -/
def price (c : ℕ) : ℕ :=
  match c with
  | 0 => 0
  | 1 => 3*scale/4
  | 2 => 11*scale/10
  | 3 => 29*scale/20
  | 4 => 9*scale/5
  | 5 => 49*scale/24
  | k =>
    let m := k/3+1
    let r := k%3
    7*scale - ((3-r)*debit m + r*debit (m+1))

private def slope (m : ℕ) : ℕ := debit m - debit (m+1)

private theorem at_index {n i : ℕ} {p : ℕ → Bool}
    (t : (List.range n).all p = true) (h : i < n) : p i = true :=
  List.all_eq_true.mp t i (List.mem_range.mpr h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem price_table :
    (List.range 43).all (fun k => (List.range (k+1)).all
      (fun i => decide (price k ≤ price i + price (k-i)))) = true := by
  decide +kernel

/-- Subadditivity holds across the complete range of a three-line pencil. -/
theorem price_add (i j : ℕ) (h : i+j ≤ 42) : price (i+j) ≤ price i + price j := by
  have aux := at_index (at_index price_table (show i+j < 43 by omega))
    (show i < i+j+1 by omega)
  simpa using of_decide_eq_true aux

set_option maxRecDepth 4096 in
private theorem secant_table :
    (List.range 15).all (fun i => (List.range 15).all (fun j =>
      let m := i+1
      let d := j+1
      decide (debit m + m*slope m ≤ debit d + d*slope m))) = true := by
  decide +kernel

private theorem secant (m d : ℕ) (hm : m ∈ Set.Icc 1 15) (hd : d ∈ Set.Icc 1 15) :
    debit m + m*slope m ≤ debit d + d*slope m := by
  obtain ⟨hm1,hm2⟩ := hm
  obtain ⟨hd1,hd2⟩ := hd
  have aux := at_index (at_index secant_table (show m-1 < 15 by omega))
    (show d-1 < 15 by omega)
  simpa only [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hd1] using of_decide_eq_true aux

private theorem balanced_table :
    (List.range 43).all (fun k =>
      let m := k/3+1
      decide (7*scale + (k+3)*slope m ≤
        price k + 3*(debit m + m*slope m))) = true := by
  decide +kernel

/-- The point degrees need not actually be balanced. -/
theorem point_bill (k a b c : ℕ) (ha : a ∈ Set.Icc 1 15) (hb : b ∈ Set.Icc 1 15)
    (hc : c ∈ Set.Icc 1 15) (hs : k+3 = a+b+c) :
    7*scale ≤ price k + debit a + debit b + debit c := by
  have hk : k < 43 := by
    have := ha.2
    have := hb.2
    have := hc.2
    omega
  have hm : k/3+1 ∈ Set.Icc 1 15 := by constructor <;> omega
  have h := of_decide_eq_true (at_index balanced_table hk)
  rw [hs, Nat.add_mul, Nat.add_mul] at h
  have := secant _ _ hm ha
  have := secant _ _ hm hb
  have := secant _ _ hm hc
  omega

open Finset

/-- Finite plane pencils, including any number of zero-cost incident planes. -/
theorem pencil_price {ι : Type*} (P : Finset ι) (w : ι → ℕ)
    (h : ∑ i ∈ P, w i ≤ 42) : price (∑ i ∈ P, w i) ≤ ∑ i ∈ P, price (w i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [price]
  | @insert i P hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi]
    exact (price_add _ _ h).trans (Nat.add_le_add_left (ih (by omega)) _)

/-- The combined charge per full line, with each covered site paying
one reciprocal term for every incident line. -/
theorem line_bill {ι : Type*} (P : Finset ι) (w : ι → ℕ)
    (a b c : ℕ) (ha : a ∈ Set.Icc 1 15) (hb : b ∈ Set.Icc 1 15)
    (hc : c ∈ Set.Icc 1 15) (hs : (∑ i ∈ P, w i)+3 = a+b+c) :
    7*scale ≤ (∑ i ∈ P, price (w i)) + debit a + debit b + debit c := by
  have h := point_bill _ _ _ _ ha hb hc hs
  have hP := pencil_price P w (by
    have := ha.2
    have := hb.2
    have := hc.2
    omega)
  omega

theorem reciprocal_cancellation (d : ℕ) (hd : d ∈ Set.Icc 1 15) :
    d * debit d = 17 * scale / 4 := by
  obtain ⟨_,_⟩ := hd
  interval_cases d <;> decide

/-- Lower bounds on the plane surplus by its positive local intersection count.
The seven rows of the plane check are the geometric input. -/
def nearCharge (c b : ℕ) : Prop :=
  (c = 1 ∧ scale/2 ≤ b) ∨ (c = 3 ∧ scale/5 ≤ b) ∨
  c = 5 ∨ ((c = 6 ∨ c = 7) ∧ scale/24 ≤ b) ∨ c = 8 ∨ c = 9

/-- A common affine minorant, tight at one and five. -/
theorem active_charge (c b : ℕ) (h : nearCharge c b) :
    1516515 + 285285*c ≤ price c + b := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | rfl | ⟨rfl|rfl,h⟩ | rfl | rfl <;>
    norm_num [price, debit, scale] at * <;> omega

private theorem site_charge (d : ℕ) (hd : d ∈ Set.Icc 1 15) :
    2366364 ≤ debit d + 285285*(d-1) := by
  obtain ⟨_,_⟩ := hd
  interval_cases d <;> decide

/-- Restrict P to active planes. A unit of global slack cannot pay for
three active planes through a common line, even ignoring all other costs. -/
theorem at_most_two {ι : Type*} (P : Finset ι) (w b : ι → ℕ)
    (x y z : ℕ) (hx : x ∈ Set.Icc 1 15) (hy : y ∈ Set.Icc 1 15)
    (hz : z ∈ Set.Icc 1 15) (hs : (∑ i ∈ P, w i)+3 = x+y+z)
    (planes : ∀ i ∈ P, nearCharge (w i) (b i))
    (cap : (∑ i ∈ P, (price (w i) + b i)) + debit x + debit y + debit z ≤ 8 * scale) :
    P.card ≤ 2 := by
  have h := sum_le_sum (s := P) (fun i hi => active_charge _ _ (planes i hi))
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← Finset.mul_sum] at h
  have := site_charge x hx
  have := site_charge y hy
  have := site_charge z hz
  have := hx.1
  have := hy.1
  have := hz.1
  unfold scale at cap
  omega

/-- An uncovered site alone would cost 17/4. -/
theorem coverage (M U : ℕ) (hu : U ≤ 32) (hm : 1375 ≤ M)
    (priceBound : 4*M ≤ 4*1240 + 17*U) : U = 32 := by omega

/-- Closing the global account with the three possible component sizes.
Each 9-site component costs at least three quarters of a unit. -/
theorem covered_cap (M n₇ n₉ n₁₀ : ℕ) (sites : 7*n₇ + 9*n₉ + 10*n₁₀ = 32)
    (balance : 4*M + 3*n₉ ≤ 4*1376) : M ≤ 1374 := by
  have h : n₁₀ ≤ 3 := by omega
  interval_cases n₁₀ <;> omega

end ProximityGap.AffineLinePencils
