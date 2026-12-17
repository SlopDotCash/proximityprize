/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReservedCollisionBudget
import ArkLib.Research.ProximityGap.Support.BinaryPower
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Quarter-rate multiple-hit arithmetic and same-support obstruction

The finite locator census and its geometric interpretation are an external
certificate and written proof. No unconditional threshold theorem is asserted
by this module. See `quarter-multihit-staircase.md`.
-/
namespace ProximityGap.QuarterMultiHitStaircase
open Finset
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

def covered : ℕ := 12841904502772399841556365557730417883436
def masks : ℕ := 100327378927909373762159105919768889715
def cutoff : ℕ := (masks - 127) * 2 ^ 128

/-- This converts a supplied census inequality, rather than asserting it. -/
theorem product_floor (largest : ℕ) (h : covered ≤ 128 * largest) :
    masks ≤ largest := by
  unfold covered at h
  unfold masks
  omega

theorem allocation_arithmetic :
    masks = (covered + 127) / 128 ∧
    cutoff = 34139637968562887330542428132017158847831967947978157083548567206281900720128 ∧
    2 ^ 254 < cutoff ∧ cutoff < 2 ^ 255 ∧
    4 * (2 ^ 22 - 4 * 786432) ≥ 2 ^ 22 - 1 ∧
    4 * 786432 ≤ 2 ^ 22 ∧
    2 ^ 30 - (67 * 2 ^ 22 - 1 + 2) = 792723455 := by decide

/-- Integer constraints for the new field-size staircase. -/
theorem staircase_arithmetic :
    (∀ s g : ℕ, (s, g) ∈
      [(1345,1169), (2876,546), (6217,252), (13380,117), (28825,54),
       (62492,25), (136256,11), (297202,5), (651800,2), (1438525,1)] →
      2 * g * s ≤ 2 ^ 22 ∧ 4 * (2 ^ 22 - 2 * g * s) ≥ 2 ^ 22 - 1) := by
  intro s g h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl⟩ <;> decide

/-- A stronger shared-grid collision bound also certifies our 128-surplus
choice. The interval includes all q >= 2^200 below the stated cutoff. -/
theorem interval {q t : ℕ} (ht : t + 256 = q) (lo : 2 ^ 200 ≤ q) (hi : q < cutoff) :
    let K := q / 2 ^ 128 + 128
    K ≤ masks ∧ 11772 * masks * K + 504 * K < 64512 * t := by
  unfold cutoff masks at hi
  dsimp [masks]
  constructor <;> omega

/-- All finite support and collision hypotheses are explicit. -/
theorem many {A B I J : Type*} [LinearOrder A] [DecidableEq B] [DecidableEq J]
    (S : Finset A) (T : Finset I) (V : Finset J) (f : I → A → B) (c : A → Finset J)
    {q : ℕ} (hs : masks ≤ S.card) (ht : T.card + 256 = q) (hv : V.card = 252)
    (lo : 2 ^ 200 ≤ q) (hi : q < cutoff)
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
  rw [hU, hv, show q / 2 ^ 128 + 128 - q / 2 ^ 128 = 128 by omega] at hh
  have sq := Nat.mul_le_mul_right (q / 2 ^ 128 + 128) cap
  linarith only [sq, hh, room]

/-- The new witnesses exceed 65m-1 sites, enough for this uniform
same-support nonjointness obstruction. -/
theorem nonjoint {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (H b : Polynomial F) (z : F) (S : Finset F)
    (hH : H ≠ 0) (hdegH : H.natDegree < m) (hdegb : b.natDegree < 64 * m)
    (hsize : 65 * m ≤ S.card)
    (hfit : ∀ x ∈ S, (x ^ m - z) * b.eval x = H.eval x) : False := by
  let Q : Polynomial F := (Polynomial.X ^ m - Polynomial.C z) * b - H
  have hmul : ((Polynomial.X ^ m - Polynomial.C z) * b).natDegree ≤
      m + b.natDegree := by
    calc
      _ ≤ (Polynomial.X ^ m - Polynomial.C z).natDegree + b.natDegree :=
        Polynomial.natDegree_mul_le
      _ = m + b.natDegree := by rw [Polynomial.natDegree_X_pow_sub_C]
  have hQ : Q.natDegree < 65 * m := by
    have hs := Polynomial.natDegree_sub_le
      ((Polynomial.X ^ m - Polynomial.C z) * b) H
    change Q.natDegree ≤ _ at hs
    omega
  have hzero : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S
    · intro x hx
      simpa [Q, sub_eq_zero] using hfit x hx
    · omega
  have heq : (Polynomial.X ^ m - Polynomial.C z) * b = H := sub_eq_zero.mp hzero
  have hb : b ≠ 0 := by
    intro hb
    simp only [hb, mul_zero] at heq
    exact hH heq.symm
  have hd := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul (Polynomial.X_pow_sub_C_ne_zero hm z) hb,
    Polynomial.natDegree_X_pow_sub_C] at hd
  omega

abbrev P : ℕ := 18163 * 2 ^ 240 + 1

set_option maxRecDepth 12000 in
theorem prime : Nat.Prime P := by
  have hmain : (3 : ZMod P) ^ (P - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality P 3 hmain ?_
  intro v hv hd
  rw [show P - 1 = 2 ^ 240 * (41 * 443) by decide] at hd
  rcases hv.dvd_mul.mp hd with hfactor | hrest
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 2)).mp
      (hv.dvd_of_dvd_pow hfactor)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hrest with hfactor | hfactor
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 41)).mp hfactor
      rw [← binaryPow_eq_pow]
      decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 443)).mp hfactor
      rw [← binaryPow_eq_pow]
      decide

instance : Fact (Nat.Prime P) := ⟨prime⟩

set_option maxRecDepth 12000 in
theorem primitive : IsPrimitiveRoot
    (17828332525811731281341590916880011158976609918016630039154269454799258757283 : ZMod P)
    (2 ^ 30) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 29)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem example_interval : 2 ^ 254 < P ∧ P < cutoff ∧ P < 2 ^ 255 := by decide

#print axioms product_floor
#print axioms allocation_arithmetic
#print axioms staircase_arithmetic
#print axioms interval
#print axioms many
#print axioms nonjoint
#print axioms prime
#print axioms primitive
#print axioms example_interval
end ProximityGap.QuarterMultiHitStaircase
