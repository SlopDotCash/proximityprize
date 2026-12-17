/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging a compressed eliminant to two polynomial degrees

The multiplicity e of a factor in the original equation and its guaranteed
multiplicity b in the compressed equation can pay for one resultant.
The input to this file is the individual degree estimate from projection.
-/

namespace ProximityGap.EliminantBudget

open Finset

/-- Common denominator of the four prices. -/
abbrev scale : ℕ := 252572518800

/-- Cost of one unit of the compressed degree. -/
abbrev base : ℕ := 414733200

/-- Coefficient of the original degree above the cost of the last variable. -/
abbrev excess : ℕ := 26103352400

/-- A certificate for one coefficient of a resultant. -/
def Price (T t H x : ℕ) : Prop :=
  ∀ e b : ℕ, 1 ≤ b → 5 * e / 2436 ≤ b →
    (e < 2037 → 4 * scale * T ≤
      (2436 - e) * (base * T * b + x * e) + 4 * scale * t * e) ∧
    (2037 ≤ e → scale * H ≤ base * T * b + x * e)

private theorem chord {e l r : ℕ} (lo : l ≤ e) (hi : e ≤ r) :
    e * e + l * r ≤ (l + r) * e := by
  have h := Nat.mul_le_mul_right (r - e) lo
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have h₁ := Nat.mul_le_mul_left l hi
  have h₂ := Nat.mul_le_mul_left e hi
  rw [Nat.add_mul, Nat.mul_comm r e]
  omega

private theorem test (T t H x : ℕ)
    (h₁ : ∀ e : ℕ, e ≤ 974 → e * e ≤ 974 * e →
      4 * scale * T + e * (base * T + x * e) ≤
        2436 * (base * T + x * e) + 4 * scale * t * e)
    (h₂ : ∀ e : ℕ, 975 ≤ e → e ≤ 1461 → e * e + 975 * 1461 ≤ (975 + 1461) * e →
      4 * scale * T + e * (base * T * 2 + x * e) ≤
        2436 * (base * T * 2 + x * e) + 4 * scale * t * e)
    (h₃ : ∀ e : ℕ, 1462 ≤ e → e ≤ 1948 → e * e + 1462 * 1948 ≤ (1462 + 1948) * e →
      4 * scale * T + e * (base * T * 3 + x * e) ≤
        2436 * (base * T * 3 + x * e) + 4 * scale * t * e)
    (h₄ : ∀ e : ℕ, 1949 ≤ e → e ≤ 2036 → e * e + 1949 * 2036 ≤ (1949 + 2036) * e →
      4 * scale * T + e * (base * T * 4 + x * e) ≤
        2436 * (base * T * 4 + x * e) + 4 * scale * t * e)
    (h₅ : scale * H ≤ base * T * 4 + x * 2037) :
    Price T t H x := by
  intro e b hb he
  constructor
  · intro ht
    have step (j : ℕ) (hj : j ≤ b)
        (h : 4 * scale * T + e * (base * T * j + x * e) ≤
          2436 * (base * T * j + x * e) + 4 * scale * t * e) :
        4 * scale * T ≤ (2436 - e) * (base * T * b + x * e) + 4 * scale * t * e := by
      apply le_trans _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left (2436 - e) (Nat.add_le_add_right
          (Nat.mul_le_mul_left (base * T) hj) (x * e))) _)
      rw [Nat.sub_mul]
      omega
    by_cases a : e ≤ 974
    · apply step 1 hb
      simpa using h₁ e a (Nat.mul_le_mul_right e a)
    by_cases c : e ≤ 1461
    · exact step 2 (by omega) (h₂ e (by omega) c (chord (by omega) c))
    by_cases d : e ≤ 1948
    · exact step 3 (by omega) (h₃ e (by omega) d (chord (by omega) d))
    exact step 4 (by omega) (h₄ e (by omega) (by omega) (chord (by omega) (by omega)))
  · intro ht
    exact le_trans h₅ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ ht))

/-- Coefficient on the excess grading of a factor. -/
theorem priceU : Price 29000 1 401 excess := by
  apply test
  all_goals unfold scale base excess
  all_goals intros
  all_goals linarith

/-- Last degree price for total degree. -/
theorem priceD : Price 342000 1 3317 143074960812 := by
  apply test
  all_goals unfold scale base
  all_goals intros
  all_goals linarith

/-- The weight price also pays for slack in the original last degree. -/
theorem priceW : Price 189000 4 1843 104413409600 := by
  apply test
  all_goals unfold scale base
  all_goals intros
  all_goals linarith

/-- Last degree price for discounted degree. -/
theorem priceH : Price 184456217720965 536870907 1790559999999 77173110566485286829 := by
  apply test
  all_goals unfold scale base
  all_goals intros
  all_goals linarith

/-- One direct factor or a projected factor with multiplicity-dependent cost. -/
def Charge (T t H e q u cost : ℕ) : Prop :=
  (q = 0 ∧ cost ≤ u) ∨
  (e < 2037 ∧ (2436 - e) * cost + 4 * e * (t * q + u) ≤ 4 * (T * q + 29000 * u)) ∨
  (2037 ≤ e ∧ cost ≤ H * q + 401 * u)

/-- Combine the two coefficient tests without assuming q is positive. -/
theorem single {T t H x e b q u cost : ℕ} (pr : Price T t H x)
    (hb : 1 ≤ b) (he : 5 * e / 2436 ≤ b) (hc : Charge T t H e q u cost) :
    scale * cost ≤ (base * T * b + x * e) * q + (base * 29000 * b + excess * e) * u := by
  obtain ⟨q₁, q₂⟩ := pr e b hb he
  obtain ⟨u₁, u₂⟩ := priceU e b hb he
  rcases hc with ⟨rfl, hc⟩ | ⟨lt, hc⟩ | ⟨ge, hc⟩
  · rw [Nat.mul_zero, Nat.zero_add]
    exact Nat.mul_le_mul (by unfold base scale; omega) hc
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2436 - e by omega)
    have a := Nat.mul_le_mul_right q (q₁ lt)
    have d := Nat.mul_le_mul_right u (u₁ lt)
    have c := Nat.mul_le_mul_left scale hc
    linarith only [a, d, c]
  · have a := Nat.mul_le_mul_right q (q₂ ge)
    have d := Nat.mul_le_mul_right u (u₂ ge)
    have c := Nat.mul_le_mul_left scale hc
    linarith only [a, d, c]

/-- Unused last degree can only decrease the total bound when both
residual coefficients are nonnegative. -/
theorem aggregate {ι : Type*} (S : Finset ι) (e b q u cost : ι → ℕ)
    {T t H x P A B : ℕ} (pr : Price T t H x)
    (eqA : base * T = A + base * 29000 * t) (eqB : x = B + excess * t)
    (hb : ∀ i ∈ S, 1 ≤ b i) (he : ∀ i ∈ S, 5 * e i / 2436 ≤ b i)
    (hc : ∀ i ∈ S, Charge T t H (e i) (q i) (u i) (cost i))
    (bq : ∑ i ∈ S, b i * q i ≤ 59)
    (bt : ∑ i ∈ S, b i * (t * q i + u i) ≤ P)
    (eq : ∑ i ∈ S, e i * q i ≤ 29000)
    (et : ∑ i ∈ S, e i * (t * q i + u i) ≤ T) :
    scale * (∑ i ∈ S, cost i) ≤ A * 59 + base * 29000 * P + B * 29000 + excess * T := by
  have point (i : ι) (h : i ∈ S) :
      scale * cost i ≤ A * (b i * q i) + base * 29000 * (b i * (t * q i + u i)) +
        B * (e i * q i) + excess * (e i * (t * q i + u i)) := by
    refine le_trans (single pr (hb i h) (he i h) (hc i h)) ?_
    rw [eqA, eqB]
    exact le_of_eq (by ring)
  have h := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum] at h
  exact le_trans h (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left A bq) (Nat.mul_le_mul_left (base * 29000) bt))
    (Nat.mul_le_mul_left B eq)) (Nat.mul_le_mul_left excess et))

/-- Rounding the three single-factor charges and adding the pair allowances. -/
theorem half {d w h : ℕ}
    (degree : scale * d ≤ 129811491600000 * 59 + base * 29000 * 701 +
      116971608412 * 29000 + excess * 342000)
    (weight : scale * w ≤ 30275523600000 * 59 + base * 29000 * 387 + excess * 189000)
    (height : scale * h ≤ 70043029947149161938000 * 59 + base * 29000 * 378604716176 +
      63158980087756660029 * 29000 + excess * 184456217720965) :
    d + 246 ≤ 112726 ∧ w + 40 ≤ 45073 ∧ h + 136577542254 ≤ 60842521857112 := by
  unfold scale base excess at *
  omega

#print axioms priceU
#print axioms priceD
#print axioms priceW
#print axioms priceH
#print axioms single
#print axioms aggregate
#print axioms half

end ProximityGap.EliminantBudget
