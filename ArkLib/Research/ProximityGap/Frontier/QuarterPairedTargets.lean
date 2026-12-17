/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReservedCollisionBudget
import ArkLib.Research.ProximityGap.Frontier.QuarterBlockAnchor
import ArkLib.Research.ProximityGap.Support.BinaryPower
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Unequal sibling targets for quarter-rate MCA

The external tree count and the physical construction are described in
`docs/research/proximity-gap/quarter-paired-targets.md`. This module proves
the product-class arithmetic, the evaluation theorem using shared roots,
and the existence of a smooth prime field in the enlarged interval.
-/

namespace ProximityGap.QuarterPairedTargets
open Finset
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

/-- Lower bound from the integer tree computation, before the product pigeonhole. -/
def covered : ℕ := 25868528749973588925570028571332787377736

/-- Number of masks guaranteed in some common product class. -/
def masks : ℕ := 202097880859168663481015848213537401389

/-- Strict upper bound on field order. We can afford thirteen lost labels. -/
def cutoff : ℕ := (masks - 13) * 2 ^ 128

/-- Two sibling pairs may each use consecutive targets. Their total parity
still vanishes. The four indicators here are the two mark counts per block,
aggregated below two adjacent tree nodes. -/
theorem even_total {r s k : ℕ} (h : r + s = 2 * k) (a b : ℕ) :
    2 ∣ (a + (a + r)) + (b + (b + s)) := by
  exact ⟨a + b + k, by omega⟩

/-- If opposite sites are regrouped, an even quadruple still has even total.
When each of the two occupancy differences has size at most one, both
differences vanish, forcing the opposite indicators to coincide. -/
theorem opposite {a b c d : ℕ} (even : 2 ∣ a + b + c + d)
    (ab : a + b ≤ c + d + 1) (cd : c + d ≤ a + b + 1)
    (ad : a + d ≤ b + c + 1) (bc : b + c ≤ a + d + 1) :
    a = c ∧ b = d := by
  obtain ⟨k, hk⟩ := even
  omega

/-- A certificate of at least this many covered masks pays for the new bound. -/
theorem product_floor (largest : ℕ) (h : covered ≤ 128 * largest) :
    masks ≤ largest := by
  unfold covered at h
  unfold masks
  omega

theorem arithmetic :
    covered + 2 * 2209685603939107405072835555092435548 +
      4 * 607820674061586576463812529727709276 =
      4 * 6468844850969428371671507373140470771484 ∧
    masks = (covered + 127) / 128 ∧
    cutoff = 68770345248463737470024803523479887446975366909187226323555075791077513363456 ∧
    QuarterBlockAnchor.cutoff < cutoff ∧ cutoff < 2 ^ 256 ∧
    4 * (2 ^ 22 - 2 * 1572864) ≥ 2 ^ 22 - 1 ∧
    2 ^ 30 - 67 * 2 ^ 22 = 792723456 := by
  decide

/-- The linear majorant uses the same maximum mask count for every field. -/
theorem interval {q t : ℕ} (ht : t + 256 = q) (lo : 2 ^ 254 ≤ q) (hi : q < cutoff) :
    let K := q / 2 ^ 128 + 14
    K ≤ masks ∧ 11772 * masks * K + 504 * K < 7056 * t := by
  unfold cutoff masks at hi
  dsimp [masks]
  constructor <;> omega

/-- At some trial point outside the quotient grid more labels survive
than the budget permits. Each candidate marks 66 of the 252 ordinary
points, and every common mark already consumes a root of the difference. -/
theorem many {A B I J : Type*} [LinearOrder A] [DecidableEq B] [DecidableEq J]
    (S : Finset A) (T : Finset I) (V : Finset J) (f : I → A → B) (c : A → Finset J)
    {q : ℕ} (hs : masks ≤ S.card) (ht : T.card + 256 = q) (hv : V.card = 252)
    (lo : 2 ^ 254 ≤ q) (hi : q < cutoff)
    (sub : ∀ x ∈ S, c x ⊆ V) (size : ∀ x ∈ S, (c x).card = 66)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card + (c x ∩ c y).card ≤ 64) :
    ∃ i ∈ T, q / 2 ^ 128 < (S.image (f i)).card := by
  obtain ⟨cap, room⟩ := interval ht lo hi
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq (cap.trans hs)
  by_contra! bad
  have hh := ReservedCollisionBudget.count U T V f c
    (fun x hx => sub x (hu hx)) (fun x hx => size x (hu hx))
    (fun x hx y hy hne => pair x (hu hx) y (hu hy) hne)
    (fun i h => (card_le_card (image_mono (f i) hu)).trans (bad i h))
  rw [hU, hv, show q / 2 ^ 128 + 14 - q / 2 ^ 128 = 14 by omega] at hh
  have sq := Nat.mul_le_mul_right (q / 2 ^ 128 + 14) cap
  linarith only [sq, hh, room]

/-- A field order beyond the former cutoff. -/
abbrev P : ℕ := 19313 * 2 ^ 241 + 1

set_option maxRecDepth 12000 in
/-- Complete Lucas certificate, using the factorization of 19313. -/
theorem prime : Nat.Prime P := by
  have hmain : (3 : ZMod P) ^ (P - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality P 3 hmain ?_
  intro v hv hd
  rw [show P - 1 = 2 ^ 241 * (7 * (31 * 89)) by decide] at hd
  rcases hv.dvd_mul.mp hd with htwo | hodd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow htwo)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hodd with h7 | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 7)).mp h7
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with h31 | h89
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 31)).mp h31
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 89)).mp h89
        rw [← binaryPow_eq_pow]
        decide

instance : Fact (Nat.Prime P) := ⟨prime⟩

set_option maxRecDepth 12000 in
/-- A generator of the required subgroup in this field. -/
theorem primitive : IsPrimitiveRoot
    (48076662365974735657300358678461679748956150897687402110794535985093324178614 : ZMod P)
    (2 ^ 30) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 29)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem example_interval :
    QuarterBlockAnchor.cutoff < P ∧ P < cutoff ∧ 2 ^ 255 < P ∧ P < 2 ^ 256 := by
  decide

end ProximityGap.QuarterPairedTargets
#print axioms ProximityGap.QuarterPairedTargets.even_total
#print axioms ProximityGap.QuarterPairedTargets.opposite
#print axioms ProximityGap.QuarterPairedTargets.product_floor
#print axioms ProximityGap.QuarterPairedTargets.arithmetic
#print axioms ProximityGap.QuarterPairedTargets.interval
#print axioms ProximityGap.QuarterPairedTargets.many
#print axioms ProximityGap.QuarterPairedTargets.prime
#print axioms ProximityGap.QuarterPairedTargets.primitive
#print axioms ProximityGap.QuarterPairedTargets.example_interval
