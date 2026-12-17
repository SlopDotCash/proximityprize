/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient

/-!
# Simultaneous local orders for two derivative constraints

The two bounds refer to the same hit set. Their common weighted
combination gives an order at each site, independent of the message.
-/

namespace ProximityGap.JointHitOrders

open TelescopingQuotient

/-- The rebate is earned on exactly the sites with contact at least ten. -/
def high (g : Nat) : Nat := if 10 ≤ g then 1 else 0

/-- Starting order at a site. -/
def order (m b r g : Nat) : Nat := m + r * high g - b * g

/-- The truncations at the initial step and again after division
can only increase the available sum. -/
theorem total_orders (m b r j : Nat) (hits : List Nat) :
    m * hits.length + r * (hits.map high).sum ≤
    (hits.map (fun g => order m b r g - j * g)).sum + (b + j) * hits.sum := by
  induction hits with
  | nil => simp
  | cons g gs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add,
      Nat.mul_one, Nat.add_mul, order] at *
    omega

/-- An allowance H for the first derivative and a saving D on the
second derivative give a simultaneous cutoff through every stage j. -/
theorem simultaneous (m b r j H D : Nat) (hits : List Nat) (hr : r ≤ b)
    (first : hits.sum ≤ H) (second : hits.sum + D ≤ H + (hits.map high).sum) :
    m * hits.length + r * D - (b + j) * H ≤
      (hits.map (fun g => order m b r g - j * g)).sum := by
  have first' := Nat.mul_le_mul_left (b - r + j) first
  have second' := Nat.mul_le_mul_left r second
  have h := total_orders m b r j hits
  have he : b + j = b - r + j + r := by omega
  rw [he, Nat.add_mul] at h ⊢
  rw [Nat.mul_add, Nat.mul_add] at second'
  omega

/-- The two exact prices used in the weight-nine calculation. -/
theorem middle (j H : Nat) (hits : List Nat) (first : hits.sum ≤ H)
    (second : hits.sum + 536870907 ≤ H + (hits.map high).sum) :
    67753 * hits.length + 64424508840 - (417 + j) * H ≤
      (hits.map (fun g => order 67753 417 120 g - j * g)).sum :=
  simultaneous 67753 417 120 j H 536870907 hits (by decide) first second

/-- Local rank differences can be summed before comparing the terminal
dimension. Both endpoint inequalities supplied here are one-sided. -/
theorem stopped (S B R Z : Nat → Nat) (gap J debit : Nat)
    (loss : ∀ i < J, B (i + 1) ≤ S (i + 1) + gap * Z (i + 1))
    (diff : R 0 ≤ R J + debit)
    (gain : debit + S J + gap * total Z J < S 0) :
    ∃ i < J, R i + B (i + 1) < S i + R (i + 1) := by
  apply Classical.byContradiction
  intro hn
  have bad : ∀ i < J, S i + R (i + 1) ≤ R i + B (i + 1) :=
    fun i hi => Nat.le_of_not_gt (fun g => hn ⟨i, hi, g⟩)
  have := telescope S B R Z gap J loss bad
  omega

#print axioms total_orders
#print axioms simultaneous
#print axioms middle
#print axioms stopped

end ProximityGap.JointHitOrders
