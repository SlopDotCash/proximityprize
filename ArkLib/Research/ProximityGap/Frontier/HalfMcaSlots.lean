/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FineGridFirstOrderSecurity

/-! # Evaluating the half-rate slot sums in five intervals

Each piece has a cubic summand. Pair consecutive terms in the region with
division by four. Telescoping twelve times the sum keeps the coefficients
integral, independently of the 62,091 terms in each sum.
-/
set_option autoImplicit false
namespace ProximityGap.HalfMcaSlots
open Finset FineGridFirstOrderSecurity

private def cumulative (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i

private theorem step (f : ℕ → ℕ) (P : ℤ → ℤ) (a n : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+n → 12 * (f i : ℤ) = P (i+1) - P i) :
    12 * (cumulative f (a+n) : ℤ) =
    12 * (cumulative f a : ℤ) + P (↑(a+n)) - P a := by
  unfold cumulative
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, sum_range_succ, Nat.cast_add, mul_add,
      ih (fun i hi hi' => h i hi (by omega)), h (a+n) (by omega) (by omega),
      Nat.cast_succ]
    ring

private theorem pair (f : ℕ → ℕ) (P : ℤ → ℤ) (a n : ℕ)
    (h : ∀ i : ℕ, i < n →
      12 * ((f (a+2*i) : ℤ) + f (a+2*i+1)) = P (i+1) - P i) :
    12 * (cumulative f (a+2*n) : ℤ) =
    12 * (cumulative f a : ℤ) + P n - P 0 := by
  unfold cumulative
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a+2*(n+1) = a+2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      Nat.cast_add, Nat.cast_add]
    have hh := ih (fun i hi => h i (by omega))
    have hh' := h n (by omega)
    rw [Nat.cast_succ]
    linarith

private def rows (i : ℕ) : ℕ :=
  1073741824 * cappedTent (45000-(i-13955)) (min i 13955+1) * (1023197828-i)

private def cols (i : ℕ) : ℕ :=
  (min i 13955+1) * ((45000*740778353-536870912*i) * (1023197828-i))

private theorem even_div (x : ℕ) : (2*x)^2/4 = x^2 := by
  rw [mul_pow, show (2:ℕ)^2 = 4 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

private theorem odd_div (x : ℕ) : (2*x+1)^2/4 = x*(x+1) := by
  rw [show (2*x+1)^2 = 4*(x*(x+1))+1 by ring]
  omega

set_option maxHeartbeats 3000000 in
-- Normalizing the five polynomial differences includes fourth powers of large integers.
/-- The exact half-rate interpolation surplus is positive. -/
theorem slots :
    rowSlots (2^30) 45000 13955 62090 1023197827 <
    columnSlots 536870912 740778353 45000 13955 62090 1023197827 := by
  have r := step rows (fun i => 3221225472*i^4 - 4394794484274036736*i^3 +
      296635581580377512214528*i^2 + 296639976374865007476736*i) 0 13956 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (show i ≤ 13955 by omega),
      Nat.sub_zero, ite_eq_left (by omega)]
    push_cast [Nat.cast_sub (show i ≤ 45000 by omega),
      Nat.cast_sub (show i ≤ 1023197828 by omega)]
    ring)
  have s := step rows (fun i => 59940563582976*i^3 - 92000627778748107718656*i^2 +
      8279784353699305839321415680*i) 13956 17090 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_right (by omega)]
    have he : cappedTent (45000-(i-13955)) (13955+1) = 13956*(45000-i) := by
      unfold cappedTent
      split
      · rw [show 45000-(i-13955)+1-(13955+1) = 45000-i by omega]
      · have hi' : i = 31045 := by omega
        subst i
        decide
    unfold cappedTent at he
    rw [he]
    push_cast [Nat.cast_sub (show i ≤ 45000 by omega), Nat.cast_sub (show i ≤ 1023197828 by omega)]
    ring)
  have t := pair rows (fun i => -12884901888*i^4 + 8789415237120950272*i^3 -
      367960405032746769973248*i^2 + 5134909402062275212658868224*i) 31046 13955 (by
    intro i h
    have he : cappedTent (45000-(31046+2*i-13955)) (min (31046+2*i) 13955+1) =
        (13955-i)^2 := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 45000-(31046+2*i-13955)+1 = 2*(13955-i) by omega, even_div]
    have ho : cappedTent (45000-(31046+2*i+1-13955)) (min (31046+2*i+1) 13955+1) =
        (13954-i)*(13955-i) := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 45000-(31046+2*i+1-13955)+1 = 2*(13954-i)+1 by omega, odd_div,
        show 13954-i+1 = 13955-i by omega]
    unfold rows
    rw [he, ho]
    push_cast [Nat.cast_sub (show i ≤ 13955 by omega), Nat.cast_sub (show i ≤ 13954 by omega),
      Nat.cast_sub (show 31046+2*i ≤ 1023197828 by omega),
      Nat.cast_sub (show 31046+2*i ≤ 1023197827 by omega)]
    ring)
  have z := step rows (fun _ => 0) 58956 3135 (by
    intro i hi h
    unfold rows cappedTent
    rw [show 45000-(i-13955) = 0 by omega, min_eq_right (by omega), ite_eq_right (by omega)]
    norm_num)
  have u := step cols (fun i => 1610612736*i^4 - 2197433945476398368*i^3 +
      204649956491133056067264*i^2 + 204652153925080143078368*i) 0 13956 (by
    intro i hi h
    unfold cols
    rw [min_eq_left (by omega)]
    push_cast [Nat.cast_sub (show 536870912*i ≤ 45000*740778353 by omega),
      Nat.cast_sub (show i ≤ 1023197828 by omega)]
    ring)
  have v := step cols (fun i => 29970281791488*i^3 - 46001082237080634779328*i^2 +
      5712235586662757926725147840*i) 13956 48135 (by
    intro i hi h
    unfold cols
    rw [min_eq_right (by omega)]
    push_cast [Nat.cast_sub (show 536870912*i ≤ 45000*740778353 by omega),
      Nat.cast_sub (show i ≤ 1023197828 by omega)]
    ring)
  change cumulative rows 62091 < cumulative cols 62091
  have zero (f : ℕ → ℕ) : cumulative f 0 = 0 := by simp [cumulative]
  norm_num only [zero] at r s t z u v
  omega

#print axioms slots

end ProximityGap.HalfMcaSlots
