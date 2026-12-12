/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Std

/-!
# Cancelling local ranks in a chain of quotient problems

Here S is the sequence of dimensions of the spaces of possible equations,
B that of global multiples (indexed by the *next* stage), and R the
sums of the exact ranks of the local maps. The starting rank needs only
an upper bound. These are dimension and contact lemmas, with arithmetic
checks on supplied rank, moment and loss counts.
-/

namespace ProximityGap.TelescopingQuotient

/-- At one degree, reducing the strict cutoff by a further gap loses at most
the gap, including when one of the widths becomes zero. -/
theorem width_bound (limit shift gap degree : Nat) :
    limit - shift - degree ≤ (limit - (shift + gap) - degree) + gap := by
  omega

def total (z : Nat → Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => total z h + z (h + 1)

/-- In the absence of a strict dimension gain, every intermediate rank
cancels. The loss depends on the widths of the smaller supports. -/
theorem telescope (S B R Z : Nat → Nat) (gap h : Nat)
    (cost : ∀ i < h, B (i + 1) ≤ S (i + 1) + gap * Z (i + 1))
    (bad : ∀ i < h, S i + R (i + 1) ≤ R i + B (i + 1)) :
    S 0 + R h ≤ R 0 + S h + gap * total Z h := by
  induction h with
  | zero => simp [total, Nat.add_comm]
  | succ h ih =>
    have sub := ih (fun i hi => cost i (by omega)) (fun i hi => bad i (by omega))
    have last := bad h (by omega)
    have bound := cost h (by omega)
    rw [total, Nat.mul_add]
    omega

/-- A gain at some stage follows without knowing any reduced local ranks. -/
theorem exists_cut (S B R Z : Nat → Nat) (gap h allowance : Nat)
    (empty : S h = 0) (rank : R 0 ≤ allowance)
    (cost : ∀ i < h, B (i + 1) ≤ S (i + 1) + gap * Z (i + 1))
    (surplus : allowance + gap * total Z h < S 0) :
    ∃ i < h, R i + B (i + 1) < S i + R (i + 1) := by
  apply Classical.byContradiction
  intro hn
  have fail : ∀ i < h, S i + R (i + 1) ≤ R i + B (i + 1) := by
    intro i hi
    exact Nat.le_of_not_gt (fun g => hn ⟨i, hi, g⟩)
  have eq := telescope S B R Z gap h cost fail
  omega

/-- Truncated loss of local order over the chosen hits. -/
theorem hit_sum (m i : Nat) (hits : List Nat) :
    m * hits.length ≤ (hits.map (fun g => m - i * g)).sum + i * hits.sum := by
  induction hits with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- The sum of the orders remaining after division covers the new cutoff. -/
theorem hit_cutoff (m i height gap : Nat) (hits : List Nat)
    (sep : hits.sum ≤ height + gap) :
    m * hits.length - i * (height + gap) ≤ (hits.map (fun g => m - i * g)).sum := by
  have hr := hit_sum m i hits
  have hs := Nat.mul_le_mul_left i sep
  omega

/-- Below derivative weight seven the highest coefficient cannot involve
slot three. For a contribution from that coefficient at positive offset,
the offset spent on its lower slots exceeds the required denominator
power by at least one. -/
theorem slot_saving {r j : Nat} (hr : 0 < r) (hj : j ≤ 2) :
    (j + r - 3) + 1 ≤ r := by omega

#print axioms exists_cut
#print axioms hit_cutoff
#print axioms slot_saving
def graph (b j : Nat) : Nat :=
  let e := max 10 (j - 10 - 3 * b)
  e ^ 2 * (e + 3 * (j + b))

def bls : Nat :=
  52435875175126190479447740508185965837690552500527637822603658699938581184513 / 2 ^ 128

/-- Test the two chart bounds with a common integer multiplier.
The slot-three pole case needs weight at least seven. -/
def chart (n k A cost : Nat) (entry : Nat × Nat × Nat) : Bool :=
  let (w, d, step) := entry
  let e := max 10 (10 * (d - 1) + (w - 3) * step)
  let M := 10 * (10 + step) * (10 + 2 * step) * (10 + 3 * step)
  decide (4 ≤ w ∧ 1 ≤ d ∧ 10 + 4 * step < bls ∧ e ^ 4 ≤ cost * M ∧
    (w < 7 ∨ (10 + 4 * step ≤ 4 * e ∧ k * (d + 1) < bls ∧
      A * (10 * d + w * step) * e ^ 4 ≤ cost * M * n * (10 + 4 * step))))

/-- The input counts are checked by the integer verifier. In addition to the
proper sections, reserve cost times the fourth power of the incidence factor
for the last linear equation. -/
def fits (den A m W v l b L r s Waux vaux Raux jets moment loss cost : Nat)
    (limits : List (Nat × Nat × Nat)) : Bool :=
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
  let jp := 10 * vaux + b * Waux
  let D0 := k - 1
  decide (n % den = 0 ∧ 6 ≤ k ∧ k < A ∧ A < n ∧ 4 ≤ l ∧ l ≤ m ∧
    l ^ 3 ≤ 108 * (l - 3) ^ 2 ∧ 10 ≤ b ∧ 2 ≤ V ∧ w ≤ j ∧
    max (l * J) (max n (2 * Waux + vaux + 1)) < bls ∧
    D0 * v < L ∧ L + (l - 1) * (A - D0) ≤ m * A ∧ n * r + L < s ∧
    D0 * moment + n * Raux + (A - D0) * loss < 8000 * A * jets ∧
    (2 * z + k ^ 3 * (j * jp * graph b j)) * n ^ 3 * A + M * cost * (k * n) ^ 4 < bls * M * A ^ 4 ∧
    limits.all (chart n k A cost) = true)

theorem rate_2 :
    fits 2 724885733 2330 1601 3110 41 47 1681425800869
      17703153093236396 19008615892886839420589917
      5600 10809 30018687466966826313 14276410660637254
      93393041345509766102 2222185264912396076 307
      [(4, 18, 484), (5, 15, 184), (6, 10, 68), (7, 4, 4)] =
      true := by
  decide +kernel

#print axioms rate_2

theorem rate_4 :
    fits 4 476825494 2330 2202 4102 47 46 1101272824914
      52750564278261367 56640487105235453174387670
      7520 14262 81581427492131557187 60278984198127579
      522024179520439771687 10620768191350994552 868
      [(4, 22, 604), (5, 20, 260), (6, 17, 136), (7, 12, 60), (8, 6, 8)] =
      true := by
  decide +kernel

#print axioms rate_4

theorem rate_8 :
    fits 8 314262204 2850 3249 6585 65 52 883951493696
      335658704321552491 360410789420403170576798562
      9040 18836 142774924200608960378 158584604202747981
      1789314396347286706728 29082025035521924135 2168
      [(4, 29, 816), (5, 26, 352), (6, 24, 204), (7, 20, 120), (8, 15, 60), (9, 9, 16), (10, 1, 0)] =
      true := by
  decide +kernel

#print axioms rate_8

theorem rate_16 :
    fits 16 208457708 2850 3734 8714 66 60 584828520867
      546480556776579697 586779029815952220043669782
      10600 25006 251701845385126477478 415404435047012375
      6104172269771094201604 90889955846127212289 2366
      [(4, 32, 904), (5, 29, 396), (6, 26, 224), (7, 22, 132), (8, 16, 68), (9, 8, 12)] =
      true := by
  decide +kernel

#print axioms rate_16

end ProximityGap.TelescopingQuotient
