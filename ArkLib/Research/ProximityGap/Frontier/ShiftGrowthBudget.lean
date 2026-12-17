/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the shifted locator count

The counting argument and its polynomial application are in
shift-growth-budget.md. Here the two numerical tests use integer arithmetic
with cleared denominators. The larger kernel calculation runs once per row
of the surplus table.
-/

namespace ProximityGap.ShiftGrowthBudget

/-- Dropping one factor in a binomial coefficient has a uniform price. -/
theorem step (b M i : ℕ) (hi : i < M) :
    (b + M - (i + 1)).choose b * (b + M) ≤ (b + M - i).choose b * M := by
  let m := M - (i + 1)
  have h : M = m + 1 + i := by unfold m; omega
  have eq : (b + m).choose b * (b + m + 1) = (b + m + 1).choose b * (m + 1) := by
    rw [Nat.choose_mul_succ_eq, show b + m + 1 - b = m + 1 by omega]
  rw [show b + M - (i + 1) = b + m by omega, show b + M - i = b + m + 1 by omega,
    h, show b + (m + 1 + i) = b + m + 1 + i by omega, Nat.mul_add, eq, Nat.mul_add _ (m + 1) i]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right i (Nat.choose_le_succ _ _)) _

/-- The coefficient majorant after a degree charge i. -/
theorem geometric_majorant (b M i : ℕ) (hi : i ≤ M) :
    (b + M - i).choose b * (b + M)^i ≤ (b + M).choose b * M^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = (b + M - (i + 1)).choose b * (b + M) * (b + M)^i := by
        rw [pow_succ', ← mul_assoc]
      _ ≤ (b + M - i).choose b * M * (b + M)^i :=
        Nat.mul_le_mul_right _ (step b M i hi)
      _ = (b + M - i).choose b * (b + M)^i * M := by rw [Nat.mul_right_comm]
      _ ≤ (b + M).choose b * M^i * M := Nat.mul_le_mul_right M (ih (by omega))
      _ = _ := by rw [pow_succ, mul_assoc]

/-- Moving one unit from a smaller exponent to a larger one decreases
the product of the two denominators. -/
theorem transfer {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) (hx : 0 ≤ x) (hx' : x ≤ 1) (a b : ℕ) (hab : a ≤ b) :
    (1 - x^a) * (1 - x^(b+1)) ≤ (1 - x^(a+1)) * (1 - x^b) := by
  have hpow : x^b ≤ x^a := pow_le_pow_of_le_one hx hx' hab
  have h := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hpow)
  rw [pow_succ, pow_succ]
  exact sub_nonneg.mp (by
    convert h using 1
    ring)

#print axioms geometric_majorant
#print axioms transfer


def budget : ℕ := 154095187621958656428822154526901524485

def binom (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n - j).factorial) else 0

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  unfold binom
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹j ≤ n›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Lower bounds on the excess dimension of the message products, indexed
by the multiplier degree and the message dimension minus 55. -/
def excess (t r : ℕ) : ℕ :=
  let values : List ℕ := match t with
  | 3 => [8,8,8,8,8,7,7,7,7,7,8,8,8,8,8,9,9,10,10,11,12,13,14,15,16]
  | 4 => [10,10,10,10,10,10,10,10,10,10,10,10,11,11,12,12,13,13,14,15,16,17,18,19,20]
  | 5 => [12,12,12,12,12,12,12,12,12,13,13,13,13,14,14,15,16,16,17,18,19,20,21,23,24]
  | 6 => [14,14,14,14,14,14,14,14,15,15,15,16,16,17,17,18,19,19,20,21,23,24,25,27,28]
  | 7 => [16,16,16,16,16,16,16,17,17,17,18,18,19,19,20,21,21,22,23,25,26,27,29,30,32]
  | _ => []
  values[r-55]?.getD 0

/-- The column thresholds for k, w and q respectively. -/
def targets : ℕ → ℕ × ℕ × ℕ
  | 3 => (7, 13, 159)
  | 4 => (10, 18, 167)
  | 5 => (12, 21, 175)
  | 6 => (14, 24, 182)
  | 7 => (16, 27, 190)
  | _ => (0, 0, 0)

def required (t r : ℕ) : ℕ :=
  max (targets t).2.1 ((targets t).2.2 - (134 + t + excess t r))

/-- Product of the denominators of the geometric factors for u shifts.
Start at excess one on each shift and concentrate any remaining excess
in entries of size t. -/
def factors (t u k N M : ℕ) : ℕ :=
  let a := (k-u) / (t-1)
  let j := (k-u) % (t-1)
  let d := if j = 0 then 0 else 1
  (N^(t+1) - M^(t+1))^a * (N^2 - M^2)^(u-a-d) *
    (N^(j+2) - M^(j+2))^d

/-- At (4,70,3) all three charges are at least five. Keep the exact
binomials for this row instead of passing to a geometric majorant. -/
def exceptional : ℕ :=
  ((List.range 18).map (fun j => binom (j+2) 2 * binom (152-5*j) 67)).sum

/-- The multiplier degree, number of directions and message dimension
determine the price at the last excluded locator degree. -/
def ratio (t u r : ℕ) : ℕ × ℕ :=
  let k := if u = 10 then u else max u (excess t r)
  let b := r-u
  let M := 134-r+(required t r-1)+t
  let N := b+M
  if t = 4 ∧ r = 70 ∧ u = 3 then (exceptional, binom 71 4)
  else (binom N b * N^(k+u), binom (b+t) t * factors t u k N M)

def tested (t u r : ℕ) : Prop :=
  1 ≤ u ∧ u ≤ 10 ∧ (u = 10 ∨ excess t r ≤ t*u)

instance (t u r : ℕ) : Decidable (tested t u r) := by
  unfold tested
  infer_instance

def row (t r : ℕ) : Bool :=
  decide ((targets t).1 ≤ excess t r ∧ 0 < required t r ∧
    binom (134 + 2*t + excess t r - 1) (134-r) ≤ budget * binom (134-r+t) t) &&
  (List.range 10).all (fun i =>
    decide (tested t (i+1) r → (ratio t (i+1) r).1 ≤ budget * (ratio t (i+1) r).2))

def checked (t : ℕ) : Bool :=
  (List.range 25).all fun i => row t (55+i)

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem surplus_four : checked 3 = true := by decide +kernel
theorem surplus_five : checked 4 = true := by decide +kernel
theorem surplus_six : checked 5 = true := by decide +kernel
theorem surplus_seven : checked 6 = true := by decide +kernel
theorem surplus_eight : checked 7 = true := by decide +kernel

theorem row_bounds {t r u : ℕ} (ht : 3 ≤ t) (ht' : t ≤ 7) (hr : 55 ≤ r) (hr' : r ≤ 79)
    (hu : tested t u r) :
    (targets t).1 ≤ excess t r ∧ 0 < required t r ∧
    (134 + 2*t + excess t r - 1).choose (134-r) ≤ budget * (134-r+t).choose t ∧
    (ratio t u r).1 ≤ budget * (ratio t u r).2 := by
  have h : checked t = true := by
    have hcases : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact surplus_four
    · exact surplus_five
    · exact surplus_six
    · exact surplus_seven
    · exact surplus_eight
  unfold checked at h
  have hrow := List.all_eq_true.mp h (r-55) (List.mem_range.mpr (by omega))
  rw [show 55 + (r-55) = r by omega] at hrow
  unfold row at hrow
  obtain ⟨hnum, hrat⟩ := Bool.and_eq_true _ _ |>.mp hrow
  obtain ⟨hk, hw, hc⟩ := of_decide_eq_true hnum
  rw [binom_eq, binom_eq] at hc
  have hv := List.all_eq_true.mp hrat (u-1) (List.mem_range.mpr (by have := hu.2.1; omega))
  rw [show u-1+1=u by have := hu.1; omega] at hv
  exact ⟨hk, hw, hc, of_decide_eq_true hv hu⟩

/-- Reading the three bounds after the two counting inequalities. -/
theorem thresholds {t r k w q : ℕ} (ht : 3 ≤ t) (ht' : t ≤ 7) (hr : 55 ≤ r)
    (hr' : r ≤ 79) (hk : excess t r ≤ k) (hw : required t r ≤ w)
    (hq : 134 + t + k + w ≤ q) :
    (targets t).1 ≤ k ∧ (targets t).2.1 ≤ w ∧ (targets t).2.2 ≤ q := by
  have hk' := (row_bounds ht ht' hr hr' (u := 10) ⟨by decide, le_rfl, Or.inl rfl⟩).1
  unfold required at hw
  omega

/-- The dimension and site bounds from the two population counts.
The mixed tensor estimate is needed only at an excluded locator degree. -/
theorem thresholds_of_counts {t r k w q M ν : ℕ} (ht : 3 ≤ t) (ht' : t ≤ 7)
    (hr : 55 ≤ r) (hr' : r ≤ 79) (hM : budget < M) (hν : ν ≤ k)
    (hsep : M * (134-r+t).choose t ≤ (134+2*t+ν).choose (134-r))
    (hmix : w < required t r → ∃ u, 1 ≤ u ∧ u ≤ 10 ∧ (u = 10 ∨ ν ≤ t*u) ∧
      0 < (ratio t u r).2 ∧ M * (ratio t u r).2 ≤ (ratio t u r).1)
    (hq : 134 + t + k + w ≤ q) :
    (targets t).1 ≤ k ∧ (targets t).2.1 ≤ w ∧ (targets t).2.2 ≤ q := by
  have low : excess t r ≤ ν := by
    by_contra! h
    have hc := (row_bounds ht ht' hr hr' (u := 10) ⟨by decide, le_rfl, Or.inl rfl⟩).2.2.1
    have hle : 134+2*t+ν ≤ 134 + 2*t + excess t r - 1 := by omega
    have hfalse := hsep.trans ((Nat.choose_le_choose _ hle).trans hc)
    exact (Nat.not_lt_of_ge hfalse) (Nat.mul_lt_mul_of_pos_right hM (Nat.choose_pos (by omega)))
  have loc : required t r ≤ w := by
    by_contra! h
    obtain ⟨u, hu, hu', hu'', hd, he⟩ := hmix h
    have htest : tested t u r := ⟨hu, hu', hu''.imp_right low.trans⟩
    have hfalse := he.trans (row_bounds ht ht' hr hr' htest).2.2.2
    exact (Nat.not_lt_of_ge hfalse) (Nat.mul_lt_mul_of_pos_right hM hd)
  exact thresholds ht ht' hr hr' (low.trans hν) loc hq

#print axioms thresholds_of_counts
#print axioms row_bounds
#print axioms thresholds

end ProximityGap.ShiftGrowthBudget
