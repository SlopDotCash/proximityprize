/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Root contacts and discriminant costs

The discriminant counts each unordered pair twice. We therefore work with
ordered off-diagonal sums, allowing repeated valuations and zero weights.
Removing a root of maximal weight gives every integral supporting line of
the local cost function, without sorting or choosing a floor in the field.
-/

namespace ProximityGap.WeightedRootContact

open Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sum over ordered pairs of different indices, with no equality instance
needed on the index type. -/
def pairs (S : Finset ι) (d : ι → ι → R) : R :=
  (∑ i ∈ S, ∑ j ∈ S, d i j) - ∑ i ∈ S, d i i

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem pairs_erase [DecidableEq ι] (S : Finset ι) (d : ι → ι → R) :
    pairs S d = ∑ i ∈ S, ∑ j ∈ S.erase i, d i j := by
  rw [pairs, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  exact (eq_sub_of_add_eq (sum_erase_add _ _ hi)).symm

private theorem pairs_le (S : Finset ι) (d e : ι → ι → R)
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → d i j ≤ e i j) :
    pairs S d ≤ pairs S e := by
  classical
  rw [pairs_erase, pairs_erase]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    h i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1

omit [IsStrictOrderedRing R] in
private theorem remove_max [DecidableEq ι] (S : Finset ι) (w : ι → R) (a : ι)
    (ha : a ∉ S) (hm : ∀ i ∈ S, w i ≤ w a) :
    pairs (insert a S) (fun i j => min (w i) (w j)) =
      pairs S (fun i j => min (w i) (w j)) + 2 * ∑ i ∈ S, w i := by
  have hl : ∑ i ∈ S, min (w a) (w i) = ∑ i ∈ S, w i :=
    sum_congr rfl fun i hi => min_eq_right (hm i hi)
  have hr : ∑ i ∈ S, min (w i) (w a) = ∑ i ∈ S, w i :=
    sum_congr rfl fun i hi => min_eq_left (hm i hi)
  simp only [pairs, sum_insert ha, sum_add_distrib, hl, hr]
  ring

/-- For normalized root weights with sum M, the doubled sum of pair minima
is at least 2sM − s(s+1) for every natural s, even when s exceeds M. -/
theorem pair_minima (S : Finset ι) (w : ι → R) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (s : ℕ) :
    2 * (s : R) * (∑ i ∈ S, w i) - (s : R) * (s + 1) ≤
      pairs S (fun i j => min (w i) (w j)) := by
  classical
  induction s generalizing S with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, pairs_erase]
    exact sum_nonneg fun i hi => sum_nonneg fun j hj =>
      le_min (hw i hi).1 (hw j (mem_erase.mp hj).2).1
  | succ s ih =>
    obtain h | h := S.eq_empty_or_nonempty
    · subst S
      simp only [pairs, sum_empty, mul_zero, sub_zero, zero_sub]
      exact neg_nonpos.mpr (by positivity)
    obtain ⟨a, ha, hmax⟩ := exists_max_image S w h
    have hi := ih (S.erase a) (fun i hmem => hw i (mem_erase.mp hmem).2)
    have hm := remove_max (S.erase a) w a (notMem_erase _ _)
      (fun i hmem => hmax i (mem_erase.mp hmem).2)
    rw [insert_erase ha] at hm
    rw [hm, ← sum_erase_add _ w ha, Nat.cast_succ]
    calc
      _ ≤ 2 * ((s : R) + 1) * ((∑ i ∈ S.erase a, w i) + 1) -
          ((s : R) + 1) * ((s : R) + 1 + 1) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add_right (hw a ha).2 _)
          (by positivity)) _
      _ = 2 * (s : R) * (∑ i ∈ S.erase a, w i) - (s : R) * (s + 1) +
          2 * ∑ i ∈ S.erase a, w i := by ring
      _ ≤ _ := add_le_add_left hi _

/-- Normalized contribution of a translated root of valuation v. -/
def weight (L v : R) : R := min 1 (L * max 0 v)

private theorem min_weight (L x y d : R) (hl : 0 ≤ L) (hd : min x y ≤ d) :
    min (weight L x) (weight L y) ≤ L * (d + max 0 (-x) + max 0 (-y)) := by
  have hb (a : R) : max 0 a ≤ a + max 0 (-a) := by
    apply max_le
    · exact neg_le_iff_add_nonneg'.mp (le_max_right _ _)
    · exact le_add_of_nonneg_right (le_max_left _ _)
  rcases le_total x y with h | h
  · rw [min_eq_left h] at hd
    refine (min_le_left _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hl))
    exact (hb x).trans ((add_le_add_left hd _).trans
      (le_add_of_nonneg_right (le_max_left _ _)))
  · rw [min_eq_right h] at hd
    refine (min_le_right _ _).trans ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hl))
    exact (hb y).trans (add_le_add_left (hd.trans
      (le_add_of_nonneg_right (le_max_left _ _))) _)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem pairs_adjusted (S : Finset ι) (L : R) (d : ι → ι → R) (b : ι → R) :
    pairs S (fun i j => L * (d i j + b i + b j)) =
      L * (pairs S d + 2 * ((S.card : R) - 1) * ∑ i ∈ S, b i) := by
  simp only [pairs, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- Local discriminant inequality including the negative root valuations.
The inputs are the ultrametric bound on difference valuations d, the Gauss
identities for the leading valuation and weighted multiplicity, and the
discriminant valuation formula (an upper budget suffices). -/
theorem discriminant (S : Finset ι) (v : ι → R) (d : ι → ι → R)
    {L lead M ord : R} (hl : 0 ≤ L)
    (hd : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → min (v i) (v j) ≤ d i j)
    (hbase : lead = ∑ i ∈ S, max 0 (-v i))
    (hm : M = ∑ i ∈ S, weight L (v i))
    (ho : pairs S d + 2 * ((S.card : R) - 1) * lead ≤ ord) (s : ℕ) :
    2 * (s : R) * M - (s : R) * (s + 1) ≤ L * ord := by
  rw [hm]
  refine (pair_minima S (fun i => weight L (v i)) (fun i _ =>
    ⟨le_min zero_le_one (mul_nonneg hl (le_max_left _ _)), min_le_left _ _⟩) s).trans ?_
  have hp := pairs_le S (fun i j => min (weight L (v i)) (weight L (v j)))
    (fun i j => L * (d i j + max 0 (-v i) + max 0 (-v j)))
    (fun i hi j hj hne => min_weight _ _ _ _ hl (hd i hi j hj hne))
  rw [pairs_adjusted S L d (fun i => max 0 (-v i)), ← hbase] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left ho hl)

/-- Summing the slope u−1 for arbitrary λ. Here k = u−1, n is the
number of sites, and the conclusion is doubled to avoid division. -/
theorem sum_slope (sites : Finset ι) (M ord : ι → R) {H D : R} {L : R} (hl : 0 ≤ L) (k : ℕ)
    (hk : 0 < k)
    (hs : ∀ a ∈ sites, 2 * (k : R) * M a - (k : R) * (k + 1) ≤ L * ord a)
    (hdeg : ∑ a ∈ sites, ord a ≤ (k : R) * (2 * H - (k + 1) * D)) :
    2 * (∑ a ∈ sites, M a) ≤ 2 * L * H + ((k : R) + 1) * ((sites.card : R) - L * D) := by
  have h := sum_le_sum hs
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ (show (0 : R) < k from Nat.cast_pos.mpr hk)
  have h' := h.trans (mul_le_mul_of_nonneg_left hdeg hl)
  rw [sub_le_iff_le_add] at h'
  calc
    _ = 2 * (k : R) * ∑ a ∈ sites, M a := by ring
    _ ≤ _ := h'
    _ = _ := by ring

/-- Summing the slope u−1 for λ = 2. Here k = u−1, n is the
number of sites, and the conclusion is doubled to avoid division. -/
theorem sum_two (sites : Finset ι) (M ord : ι → R) {H D : R} (k : ℕ)
    (hk : 0 < k)
    (hs : ∀ a ∈ sites, 2 * (k : R) * M a - (k : R) * (k + 1) ≤ 2 * ord a)
    (hdeg : ∑ a ∈ sites, ord a ≤ (k : R) * (2 * H - (k + 1) * D)) :
    2 * (∑ a ∈ sites, M a) ≤ 4 * H + ((k : R) + 1) * ((sites.card : R) - 2 * D) := by
  have h := sum_slope sites M ord (L := 2) (by positivity) k hk hs hdeg
  rwa [show (2 : R) * 2 = 4 by ring] at h

/-- The same supporting line at λ = 3. -/
theorem sum_three (sites : Finset ι) (M ord : ι → R) {H D : R} (k : ℕ)
    (hk : 0 < k)
    (hs : ∀ a ∈ sites, 2 * (k : R) * M a - (k : R) * (k + 1) ≤ 3 * ord a)
    (hdeg : ∑ a ∈ sites, ord a ≤ (k : R) * (2 * H - (k + 1) * D)) :
    2 * (∑ a ∈ sites, M a) ≤ 6 * H + ((k : R) + 1) * ((sites.card : R) - 3 * D) := by
  have h := sum_slope sites M ord (L := 3) (by positivity) k hk hs hdeg
  rwa [show (2 : R) * 3 = 6 by ring] at h

/-- The weight-three 7/8 bound, with all denominators cleared. -/
theorem normalized_three {n H D u total : R} (hd : 0 ≤ D) (hn : 4 * D ≤ n)
    (hh : u * D ≤ H) (hu : 0 ≤ u) (hs : 2 * total ≤ 6 * H + u * (n - 3 * D)) :
    8 * D * total ≤ 7 * n * H := by
  have hH := (mul_nonneg hu hd).trans hh
  have hx : 0 ≤ 7 * H - 4 * (u * D) := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hh (show (0 : R) ≤ 4 by positivity)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hH))
  calc
    _ = 4 * D * (2 * total) := by ring
    _ ≤ 4 * D * (6 * H + u * (n - 3 * D)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 4 * D * (6 * H + u * (n - 3 * D)) +
          ((n - 4 * D) * (7 * H - 4 * (u * D)) + 4 * D * (H - u * D)) :=
      le_add_of_nonneg_right (add_nonneg (mul_nonneg (sub_nonneg.mpr hn) hx)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hh)))
    _ = _ := by ring

/-- Division-free form of the safe normalized weight-two bound for
D ≤ n/4 and H ≥ uD. No rounding of D to n/4 is required. -/
theorem normalized_two {n H D u total : R} (hd : 0 ≤ D) (hn : 4 * D ≤ n)
    (hh : u * D ≤ H) (hu : 0 ≤ u) (hs : 2 * total ≤ 4 * H + u * (n - 2 * D)) :
    4 * D * total ≤ 2 * n * H + n * u * D := by
  have hx : 0 ≤ 2 * H - u * D := sub_nonneg.mpr
    (hh.trans (by rw [two_mul]; exact le_add_of_nonneg_right ((mul_nonneg hu hd).trans hh)))
  calc
    _ = 2 * D * (2 * total) := by ring
    _ ≤ 2 * D * (4 * H + u * (n - 2 * D)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 2 * D * (4 * H + u * (n - 2 * D)) + (n - 4 * D) * (2 * H - u * D) :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hn) hx)
    _ = _ := by ring

/-- Clear the denominators in the local estimate for λ = 5/2 and m = 2M,
using the slope ⌊M⌋. The right side is integral even for ramified roots. -/
theorem order_five_halves {L M : R} {m c : ℕ} (hl : 2 * L = 5) (hm : 2 * M = m)
    (h : ∀ s : ℕ, 2 * (s : R) * M - (s : R) * (s + 1) ≤ L * c) :
    2 * (m / 2) * (m - m / 2 - 1) ≤ 5 * c := by
  by_cases h0 : m = 0
  · simp [h0]
  apply (Nat.cast_le (α := R)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m - m / 2),
    Nat.cast_sub (by omega : m / 2 ≤ m), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ← hm, ← hl]
  calc
    _ = 2 * (2 * (↑(m / 2) : R) * M - (↑(m / 2) : R) * (↑(m / 2) + 1)) := by ring
    _ ≤ 2 * (L * c) := mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ = _ := by ring

/-- The rational slopes α for λ = 5/2, stored as 1500α and indexed by
k = u−1. Only the ten entries for 1 ≤ k ≤ 10 are used. -/
private def slope : ℕ → ℕ
  | 1 => 1500
  | 2 | 3 => 750
  | 4 => 500
  | 5 => 486
  | 6 => 375
  | 7 => 300
  | 8 | 9 => 250
  | 10 => 243
  | _ => 0

/-- With m = 2M and s = ⌊M⌋, the local cost rounded up to an integer. -/
def cost (m : ℕ) : ℕ := (2 * (m / 2) * (m - m / 2 - 1) + 4) / 5

private theorem finite_cost :
    ∀ k : Fin 11, 0 < k.val → slope k.val * k.val ≤ 2430 ∧
    ∀ m : Fin 23, m.val ≤ 2 * (k.val + 1) → (m.val % 2 = 0 ∨ 5 ≤ m.val) →
      3000 * m.val + slope k.val * k.val * (k.val + 1) ≤
        4860 * (k.val + 1) + 4 * slope k.val * cost m.val := by
  decide +kernel

/-- Aggregate a rational supporting line after clearing its denominators.
The excess H − (k+1)D is charged using the slope bound 2ak ≤ C. -/
private theorem sum_line (sites : Finset ι) (m ord : ι → ℕ) {H D k a B C : ℕ}
    (hn : 4 * D ≤ sites.card) (hh : (k + 1) * D ≤ H) (hb : 2 * (a * k) ≤ C)
    (hlocal : ∀ i ∈ sites, B * m i + a * k * (k + 1) ≤ C * (k + 1) + 4 * a * ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    B * D * (∑ i ∈ sites, m i) ≤ C * sites.card * H := by
  have hs := sum_le_sum hlocal
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, ← mul_sum] at hs
  simp only [nsmul_eq_mul, Nat.cast_id] at hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hc : ∑ i ∈ sites, ord i ≤ k * (k + 1) * D + 2 * k * t := by
    apply Nat.le_of_add_le_add_right (b := k * (k + 1) * D)
    exact hdeg.trans_eq (by ring)
  have hs' : B * (∑ i ∈ sites, m i) ≤
      sites.card * (C * (k + 1)) + 8 * a * k * t := by
    apply Nat.le_of_add_le_add_right (b := sites.card * (a * k * (k + 1)))
    calc
      _ ≤ _ := hs
      _ ≤ sites.card * (C * (k + 1)) + 4 * a * (k * (k + 1) * D + 2 * k * t) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
      _ = sites.card * (C * (k + 1)) + 8 * a * k * t + 4 * D * (a * k * (k + 1)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _
  have hcoef : 8 * D * (a * k) ≤ C * sites.card := by
    calc
      _ = 2 * (a * k) * (4 * D) := by ring
      _ ≤ _ := Nat.mul_le_mul hb hn
  calc
    _ = D * (B * (∑ i ∈ sites, m i)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left D hs'
    _ = D * (sites.card * (C * (k + 1))) + 8 * D * (a * k) * t := by ring
    _ ≤ D * (sites.card * (C * (k + 1))) + C * sites.card * t :=
      Nat.add_le_add_left (Nat.mul_le_mul_right t hcoef) _
    _ = _ := by ring

/-- The 81/100 estimate for λ = 5/2 in degrees u = k+1 from two to
eleven. Multiplicities m are doubled. The site hypotheses are exactly
the allowed half-integers and the local lower bound on 5 times the order. -/
theorem sum_five_halves (sites : Finset ι) (m ord : ι → ℕ) {H D k : ℕ}
    (hk : 0 < k) (hu : k ≤ 10) (hn : 4 * D ≤ sites.card) (hh : (k + 1) * D ≤ H)
    (hm : ∀ i ∈ sites, m i ≤ 2 * (k + 1) ∧ (m i % 2 = 0 ∨ 5 ≤ m i))
    (ho : ∀ i ∈ sites, 2 * (m i / 2) * (m i - m i / 2 - 1) ≤ 5 * ord i)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    50 * D * (∑ i ∈ sites, m i) ≤ 81 * sites.card * H := by
  obtain ⟨hb, ht⟩ := finite_cost ⟨k, by omega⟩ hk
  let a := slope k
  change a * k ≤ 2430 at hb
  have hlocal (i : ι) (hi : i ∈ sites) :
      3000 * m i + a * k * (k + 1) ≤ 4860 * (k + 1) + 4 * a * ord i := by
    obtain ⟨hi₁, hi₂⟩ := hm i hi
    have hco : cost (m i) ≤ ord i := by
      unfold cost
      have h := ho i hi
      omega
    exact (ht ⟨m i, by omega⟩ hi₁ hi₂).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hco) _)
  have hsum := sum_line sites m ord hn hh (by omega : 2 * (a * k) ≤ 4860) hlocal hdeg
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 60)
  calc
    _ = 3000 * D * (∑ i ∈ sites, m i) := by ring
    _ ≤ _ := hsum
    _ = _ := by ring

/-- The weight-15/7 slopes scaled by 462, indexed by k = u−1. -/
private def slope15 : ℕ → ℕ
  | 1 => 462
  | 2 => 231
  | 3 | 4 => 154
  | 5 => 132
  | 6 => 99
  | 7 | 8 => 77
  | 9 | 10 => 66
  | 11 => 63
  | _ => 0

/-- Lower bound on 15 times the order, with m = 7M and s = ⌊M⌋. -/
def charge15 (m : ℕ) : ℕ := m / 7 * (2 * m - 7 * (m / 7 + 1))

theorem order_fifteen_sevenths {L M : R} {m c : ℕ} (hl : 7 * L = 15) (hm : 7 * M = m)
    (h : ∀ s : ℕ, 2 * (s : R) * M - (s : R) * (s + 1) ≤ L * c) :
    charge15 m ≤ 15 * c := by
  unfold charge15
  by_cases hs : m / 7 = 0
  · simp [hs]
  apply (Nat.cast_le (α := R)).mp
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 7 * (m / 7 + 1) ≤ 2 * m),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  simp only [Nat.cast_ofNat, ← hm, ← hl]
  calc
    _ = 7 * (2 * (↑(m / 7) : R) * M - (↑(m / 7) : R) * (↑(m / 7) + 1)) := by ring
    _ ≤ 7 * (L * c) := mul_le_mul_of_nonneg_left (h _) (by positivity)
    _ = _ := by ring

/-- Since 15 is congruent to one modulo seven, a value 15i + 7j
is at least 15 times its residue. This reduces the finite test to a
single index for the multiplicity. -/
private theorem finite_cost15 :
    ∀ k : Fin 12, 0 < k.val → 2 * (slope15 k.val * k.val) ≤ 1386 ∧
    ∀ m : Fin 85, m.val ≤ 7 * (k.val + 1) → 15 * (m.val % 7) ≤ m.val →
      264 * m.val + slope15 k.val * k.val * (k.val + 1) ≤
        1386 * (k.val + 1) + 4 * slope15 k.val * ((charge15 m.val + 14) / 15) := by
  decide +kernel

/-- For u = k+1 from two to twelve, the λ = 15/7 bound
∑ M ≤ 3nH/(4D), with m = 7M. -/
theorem sum_fifteen_sevenths (sites : Finset ι) (m ord : ι → ℕ) {H D k : ℕ}
    (hk : 0 < k) (hu : k ≤ 11) (hn : 4 * D ≤ sites.card) (hh : (k + 1) * D ≤ H)
    (hm : ∀ a ∈ sites, m a ≤ 7 * (k + 1) ∧ ∃ i j : ℕ, m a = 15 * i + 7 * j)
    (ho : ∀ a ∈ sites, charge15 (m a) ≤ 15 * ord a)
    (hdeg : (∑ i ∈ sites, ord i) + k * (k + 1) * D ≤ 2 * k * H) :
    4 * D * (∑ i ∈ sites, m i) ≤ 21 * sites.card * H := by
  obtain ⟨hb, ht⟩ := finite_cost15 ⟨k, by omega⟩ hk
  let a := slope15 k
  change 2 * (a * k) ≤ 1386 at hb
  have hlocal (b : ι) (h : b ∈ sites) :
      264 * m b + a * k * (k + 1) ≤ 1386 * (k + 1) + 4 * a * ord b := by
    obtain ⟨hbound, i, j, hij⟩ := hm b h
    have hr : 15 * (m b % 7) ≤ m b := by
      rw [hij, Nat.add_mul_mod_self_left, Nat.mul_mod, show 15 % 7 = 1 by decide, one_mul,
        Nat.mod_mod]
      exact (Nat.mul_le_mul_left 15 (Nat.mod_le i 7)).trans (Nat.le_add_right _ _)
    have hc : (charge15 (m b) + 14) / 15 ≤ ord b := by
      have := ho b h
      omega
    exact (ht ⟨m b, by omega⟩ hbound hr).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)
  have hsum := sum_line sites m ord hn hh hb hlocal hdeg
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 66)
  calc
    _ = 264 * D * (∑ i ∈ sites, m i) := by ring
    _ ≤ _ := hsum
    _ = _ := by ring

#print axioms order_fifteen_sevenths
#print axioms sum_fifteen_sevenths
#print axioms order_five_halves
#print axioms sum_five_halves
#print axioms normalized_three
#print axioms sum_three
#print axioms normalized_two
#print axioms sum_two
#print axioms discriminant
#print axioms pair_minima
end ProximityGap.WeightedRootContact
