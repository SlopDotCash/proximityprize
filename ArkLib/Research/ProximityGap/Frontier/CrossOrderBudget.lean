/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Std

/-!
# Combining the two jet orders

The weighted degrees of the exceptional factors sum to at most a common
bound. We prove the aggregation of their individual charges and check
the numerical inequalities for the four profiles in cross-order-lists.md.
The two dimensions and rank bounds are inputs to each arithmetic test.
-/

namespace ProximityGap.CrossOrderBudget

/-- Extended graph factor for a three-dimensional section of an order-four
equation. The separate factors j and jp come from the two initial cuts. -/
def graph (b j : Nat) : Nat :=
  let e := max 10 (j - 10 - 3 * b)
  e ^ 2 * (e + 3 * (j + b))

theorem graph_mono (b : Nat) {i j : Nat} (h : i ≤ j) : graph b i ≤ graph b j := by
  have he : max 10 (i - 10 - 3 * b) ≤ max 10 (j - 10 - 3 * b) := by omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left he _) (Nat.add_le_add he
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)))

private theorem sum_le (b jp J : Nat) (l : List Nat) (h : l.sum ≤ J) :
    (l.map (fun j => j * jp * graph b j)).sum ≤ l.sum * jp * graph b J := by
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.sum_cons] at h
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (graph_mono b (by omega))) (ih (by omega))

theorem aggregate (b jp J : Nat) (l : List Nat) (h : l.sum ≤ J) :
    (l.map (fun j => j * jp * graph b j)).sum ≤ J * jp * graph b J :=
  Nat.le_trans (sum_le b jp J l h) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2 ^ 128

/-- Arithmetic checks with the rank allowances and source dimensions supplied. -/
def fits (den A m W v l b L r s m3 W3 v3 L3 r3 s3 : Nat) : Bool :=
  let n := 2 ^ 30
  let k := n / den
  let J := 10 * v + b * W
  let w := 10 + 4 * b
  let M := 10 * (10 + b) * (10 + 2 * b) * (10 + 3 * b) * w
  let U := (2 * J + l - 1) / l
  let V := 2 * v / l
  let E := w + k * (b + U)
  let D := w + k * (b + 2 * J)
  let R := w + k * (b + 2 * U)
  let C := E ^ 2 * (E + 3 * k * (U + b))
  let z := J ^ 3 * (D ^ 2 + J * D + J ^ 2) + U ^ 2 * (C + U * (R ^ 2 + U * R + U ^ 2))
    + w * (U * C + V * U ^ 2 * R ^ 2) + M * V * (V + 1) * (2 * k * V) ^ 2
  let j := 10 * (v / l) + b * (W / l)
  let jp := 10 * v3 + b * W3
  decide (n % den = 0 ∧ 6 ≤ k ∧ k < A ∧ A < n ∧ 4 ≤ l ∧ l ≤ m ∧
    l ^ 3 ≤ 108 * (l - 3) ^ 2 ∧ 10 ≤ b ∧ 2 ≤ V ∧ w ≤ j ∧
    max (l * J) (max n (max (2 * W3 + v3 + 1) (4 * v3))) < bls ∧
    (k - 1) * v < L ∧ L + (l - 1) * (A - (k - 1)) ≤ m * A ∧ n * r + L < s ∧
    (k - 1) * v3 < L3 ∧ L3 ≤ m3 * A ∧ n * r3 < s3 ∧
    (2 * z + k ^ 3 * (j * jp * graph b j)) * n ^ 3 < bls * M * A ^ 3)

#print axioms aggregate

theorem rate_2 :
    fits 2 725427625 2330 1601 3110 47 47 1681425800869
      17703153093236396 19008615892886839420589917
      136080 81199 182639 98716191202318
      75122175534731974880364 80661821781512774616543764719361 = true := by
  decide +kernel

theorem rate_4 :
    fits 4 478566241 2330 2202 4102 66 46 1101272824914
      52750564278261367 56640487105235453174387670
      221032 180295 393631 105778453378757
      1886764475337013395874756 2025897929206795011067332309004278 = true := by
  decide +kernel

theorem rate_8 :
    fits 8 316018007 2850 3249 6585 92 52 883951493696
      335658704321552491 360410789420403170576798562
      204000 206694 480310 64467673425545
      2095566829204016278055239 2250097749503487074711291405798187 = true := by
  decide +kernel

theorem rate_16 :
    fits 16 209772898 2850 3734 8714 92 60 584828520867
      546480556776579697 586779029815952220043669782
      180300 220164 563546 37822053507337
      1788795705108400107944353 1920704763166495928260333996601239 = true := by
  decide +kernel

#print axioms rate_2
#print axioms rate_4
#print axioms rate_8
#print axioms rate_16

end ProximityGap.CrossOrderBudget
