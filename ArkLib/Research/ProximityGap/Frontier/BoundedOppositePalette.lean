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
# Bounded opposite palettes

Arithmetic, the coupled-prefix identity, a label-count consequence, and a
smooth prime field beyond the previous quarter-rate cutoff. The support
census is an external exact certificate, not a hypothesis silently admitted
here. See `docs/research/proximity-gap/bounded-opposite-palette.md`.
-/

namespace ProximityGap.BoundedOppositePalette
open Finset
open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

/-- External certificate's union lower bound. -/
def covered : ℕ := 25872432904566934272488052751923735567948

/-- Guaranteed population in one product class, conditional on the census. -/
def masks : ℕ := 202128382066929174003812912124404184125

def cutoff : ℕ := (masks - 13) * 2 ^ 128

def previousCutoff : ℕ :=
  68770345248463737470024803523479887446975366909187226323555075791077513363456

/-- Swapping sibling occupancies transports both prefixes, not just a
local difference. The common opposite prefix cancels from the difference. -/
theorem prefix_difference (A B x y a b : ℤ) :
    (B + y + a) - (B + x + b) =
      ((A + x + a) - (A + y + b)) - 2 * (x - y) := by
  ring

/-- The new bounds remove impossible opposite leaves even when the old
local difference condition is satisfied. -/
theorem bounded_prefix {B x y a b t v : ℕ}
    (left : 2 ≤ B + y + a) (right : 2 ≤ B + x + b)
    (leftTop : B + y + a + t ≤ 5) (rightTop : B + x + b + v ≤ 5) :
    2 ≤ B + y + a + t ∧ B + y + a ≤ 5 ∧
    2 ≤ B + x + b + v ∧ B + x + b ≤ 5 := by
  omega

theorem product_floor (largest : ℕ) (h : covered ≤ 128 * largest) :
    masks ≤ largest := by
  unfold covered at h
  unfold masks
  omega

theorem arithmetic :
    covered + 2 * 131137984913629198582763202927759962 +
      4 * 607800253048587564272050349013062236 =
      4 * 6468781595387238970285576619931410834204 ∧
    masks = (covered + 127) / 128 ∧
    cutoff = 68780724271634431287498827087055125251718281701899335370446535927681171587072 ∧
    previousCutoff < cutoff ∧ cutoff < 2 ^ 256 ∧
    4 * (2 ^ 22 - 2 * 1572864) ≥ 2 ^ 22 - 1 ∧
    2 ^ 30 - 67 * 2 ^ 22 = 792723456 := by
  decide

theorem interval {q t : ℕ} (ht : t + 256 = q) (lo : 2 ^ 254 ≤ q) (hi : q < cutoff) :
    let K := q / 2 ^ 128 + 14
    K ≤ masks ∧ 11772 * masks * K + 504 * K < 7056 * t := by
  unfold cutoff masks at hi
  dsimp [masks]
  constructor <;> omega

/-- The shared-root inequality turns the externally certified population
into an over-budget evaluation. All finite-set hypotheses are explicit. -/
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

/-- The second received row cannot have a low-degree explanation on a
67m-point support. This is uniform in the field, the coset, and the pole. -/
theorem nonjoint {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    (H b : Polynomial F) (z : F) (S : Finset F)
    (hH : H ≠ 0) (hdegH : H.natDegree < m) (hdegb : b.natDegree < 64 * m)
    (hsize : 67 * m ≤ S.card)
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

/-- A prime order lying strictly between the old and new cutoffs. -/
abbrev P : ℕ :=
  68770345248463817565500601983747279229724825202192197455637953623951404957697

set_option maxRecDepth 12000 in
theorem prime_37643 : Nat.Prime 37643 := by
  have hmain : (2 : ZMod 37643) ^ (37643 - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality 37643 2 hmain ?_
  intro v hv hd
  rw [show 37643 - 1 = 2 * (11 * (29 * (59))) by decide] at hd
  rcases hv.dvd_mul.mp hd with hfactor | hrest
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 2)).mp hfactor
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hrest with hfactor | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 11)).mp hfactor
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hfactor | hrest
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 29)).mp hfactor
        rw [← binaryPow_eq_pow]
        decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 59)).mp hrest
        rw [← binaryPow_eq_pow]
        decide

set_option maxRecDepth 12000 in
theorem prime_4315092377 : Nat.Prime 4315092377 := by
  have hmain : (3 : ZMod 4315092377) ^ (4315092377 - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality 4315092377 3 hmain ?_
  intro v hv hd
  rw [show 4315092377 - 1 = 2 ^ 3 * (7 * (23 * (89 * (37643)))) by decide] at hd
  rcases hv.dvd_mul.mp hd with hfactor | hrest
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 2)).mp (hv.dvd_of_dvd_pow hfactor)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hrest with hfactor | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 7)).mp hfactor
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hfactor | hrest
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 23)).mp hfactor
        rw [← binaryPow_eq_pow]
        decide
      · rcases hv.dvd_mul.mp hrest with hfactor | hrest
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 89)).mp hfactor
          rw [← binaryPow_eq_pow]
          decide
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv prime_37643).mp hrest
          rw [← binaryPow_eq_pow]
          decide

set_option maxRecDepth 12000 in
theorem prime : Nat.Prime P := by
  have hmain : (3 : ZMod P) ^ (P - 1) = 1 := by
    rw [← binaryPow_eq_pow]
    decide
  refine lucas_primality P 3 hmain ?_
  intro v hv hd
  rw [show P - 1 = 2 ^ 200 * (59 * (107 * (1571 * (4315092377)))) by decide] at hd
  rcases hv.dvd_mul.mp hd with hfactor | hrest
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 2)).mp (hv.dvd_of_dvd_pow hfactor)
    rw [← binaryPow_eq_pow]
    decide
  · rcases hv.dvd_mul.mp hrest with hfactor | hrest
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 59)).mp hfactor
      rw [← binaryPow_eq_pow]
      decide
    · rcases hv.dvd_mul.mp hrest with hfactor | hrest
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 107)).mp hfactor
        rw [← binaryPow_eq_pow]
        decide
      · rcases hv.dvd_mul.mp hrest with hfactor | hrest
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv (by decide : Nat.Prime 1571)).mp hfactor
          rw [← binaryPow_eq_pow]
          decide
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hv prime_4315092377).mp hrest
          rw [← binaryPow_eq_pow]
          decide

instance : Fact (Nat.Prime P) := ⟨prime⟩

set_option maxRecDepth 12000 in
theorem primitive : IsPrimitiveRoot
    (32494020437481500026347507220901662743653608395321430528203793778904914120209 : ZMod P)
    (2 ^ 30) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime_pow (p := 2) (n := 29)
  all_goals rw [← binaryPow_eq_pow]; decide

theorem example_interval :
    previousCutoff < P ∧ P < cutoff ∧ 2 ^ 255 < P ∧ P < 2 ^ 256 ∧
    P = 42795890914497571 * 2 ^ 200 + 1 := by
  decide

end ProximityGap.BoundedOppositePalette
#print axioms ProximityGap.BoundedOppositePalette.prefix_difference
#print axioms ProximityGap.BoundedOppositePalette.bounded_prefix
#print axioms ProximityGap.BoundedOppositePalette.product_floor
#print axioms ProximityGap.BoundedOppositePalette.arithmetic
#print axioms ProximityGap.BoundedOppositePalette.interval
#print axioms ProximityGap.BoundedOppositePalette.many
#print axioms ProximityGap.BoundedOppositePalette.prime_37643
#print axioms ProximityGap.BoundedOppositePalette.prime_4315092377
#print axioms ProximityGap.BoundedOppositePalette.prime
#print axioms ProximityGap.BoundedOppositePalette.primitive
#print axioms ProximityGap.BoundedOppositePalette.example_interval

#print axioms ProximityGap.BoundedOppositePalette.nonjoint
