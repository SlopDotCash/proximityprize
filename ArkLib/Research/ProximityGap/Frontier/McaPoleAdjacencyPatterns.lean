/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaPoleAdjacency
import ArkLib.Research.ProximityGap.Frontier.McaPolePatterns

/-! # Choosing masks by the prices of signed differences

The rotated path sum is determined by the signed differences of the
siblings. Use all patterns in the first band and choose the most
populous signatures from a second, disjoint band by averaging.
-/

set_option autoImplicit false

set_option maxRecDepth 10000
namespace ProximityGap.McaPoleAdjacency
open Finset QuotientSignatureCensus QuotientMaskSelections QuotientMaskBudget

/-- A digit encodes the right occupancy minus the left occupancy, biased by two. -/
private def Pattern : ℕ → Type
  | 0 => Unit
  | d+1 => Fin 5 × Pattern d × Pattern d

private instance patternFintype : (d : ℕ) → Fintype (Pattern d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => let _ := patternFintype d
           inferInstanceAs (Fintype (Fin 5 × Pattern d × Pattern d))

private def digitCost (i : Fin 5) : ℕ := (2 - i.val) + (i.val - 2)

private def patternWeight : (d : ℕ) → Bool → Pattern d → ℕ
  | 0, _, _ => 0
  | d+1, prev, (i,l,r) =>
    fee (d + 1) prev (digitCost i) +
      (patternWeight d (decide (i.val = 3)) l + patternWeight d (decide (i.val = 1)) r)

/-- The running value is the target plus the rotated minus original path sum. -/
private def render : (d : ℕ) → ℤ → Pattern d → Leaves ℕ (d + 1)
  | 0, z, _ => flat 1 z.toNat
  | d+1, z, (i,l,r) =>
    (render d (z + i.val - 2) l, render d (z + 2 - i.val) r)

private theorem encode (d x y : ℕ) (prev : Bool) (m : Mask (d + 1))
    (h : (traces (d + 1) x y m).1 = flat (d + 1) 7) :
    ∃ p : Pattern d, patternWeight d prev p = cost (d + 1) prev m ∧
      render d (7 + (y : ℤ) - x) p = (traces (d + 1) x y m).2 := by
  induction d generalizing x y prev with
  | zero =>
    rcases m with ⟨_,l,r⟩
    change (x + occ l, x + occ r) = (7, 7) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    refine ⟨(), ?_, ?_⟩
    · change 0 = fee 0 prev (occ l - occ r + (occ r - occ l)) + (0 + 0)
      rw [show occ l - occ r + (occ r - occ l) = 0 by omega]
      rfl
    · change ((7 + (y : ℤ) - x).toNat, (7 + (y : ℤ) - x).toNat) =
        (y + occ r, y + occ l)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  | succ d ih =>
    rcases m with ⟨_,l,r⟩
    let a := occ (root (d + 1) l)
    let b := occ (root (d + 1) r)
    change ((traces (d + 1) (x+a) (y+b) l).1, (traces (d + 1) (x+b) (y+a) r).1) =
      (flat (d + 1) 7, flat (d + 1) 7) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    obtain ⟨p,hp,ep⟩ := ih _ _ (lower a b) l hl
    obtain ⟨q,hq,eq⟩ := ih _ _ (lower b a) r hr
    have bound : ∀ c : Choice, occ c ≤ 2 := by decide
    have ha : a ≤ 2 := bound _
    have hb : b ≤ 2 := bound _
    let i : Fin 5 := ⟨2 + b - a, by omega⟩
    refine ⟨(i,p,q), ?_, ?_⟩
    · change fee (d + 1) prev (digitCost i) +
        (patternWeight d (decide (i.val = 3)) p +
          patternWeight d (decide (i.val = 1)) q) =
        fee (d + 1) prev (a - b + (b - a)) +
          (cost (d + 1) (lower a b) l + cost (d + 1) (lower b a) r)
      have hlower : decide (i.val = 3) = lower a b := by
        unfold lower
        simp only [decide_eq_decide]; dsimp only [i]; omega
      have hupper : decide (i.val = 1) = lower b a := by
        unfold lower
        simp only [decide_eq_decide]; dsimp only [i]; omega
      rw [show digitCost i = a - b + (b - a) by dsimp only [digitCost, i]; omega,
        hlower, hupper, hp, hq]
    · change (render d (7 + (y : ℤ) - x + i.val - 2) p,
        render d (7 + (y : ℤ) - x + 2 - i.val) q) =
        ((traces (d + 1) (x+a) (y+b) l).2, (traces (d + 1) (x+b) (y+a) r).2)
      rw [← ep, ← eq]
      dsimp only [i]
      congr 2 <;> omega

private def pack : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 1
  | d+1, B, prev =>
    (1 + 2 * B^70) * (pack d B false)^2 +
      2 * B ^ fee (d + 1) prev 1 * (pack d B false * pack d B true)

private theorem pattern_mass (d B : ℕ) (prev : Bool) :
    (∑ p : Pattern d, B ^ patternWeight d prev p) = pack d B prev := by
  induction d generalizing prev with
  | zero =>
    change (∑ _ : Unit, B ^ 0) = 1
    simp
  | succ d ih =>
    change (∑ u : Fin 5 × Pattern d × Pattern d,
      B ^ (fee (d + 1) prev (digitCost u.1) +
        (patternWeight d (decide (u.1.val = 3)) u.2.1 +
         patternWeight d (decide (u.1.val = 1)) u.2.2))) = _
    rw [Fintype.sum_prod_type]
    trans ∑ i : Fin 5,
      B ^ fee (d + 1) prev (digitCost i) *
        (pack d B (decide (i.val = 3)) * pack d B (decide (i.val = 1)))
    · apply sum_congr rfl
      intro i _
      rw [← ih, ← ih]
      simp only [Fintype.sum_prod_type, pow_add, ← mul_sum]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    · rw [Fin.sum_univ_five, pack]
      simp [digitCost, fee]
      ring

private def base : ℕ := 5^31 + 1

private theorem pattern_count (d B : ℕ) (roomB : pack d 1 false < B) (s : Finset ℕ) :
    (univ.filter fun p : Pattern d => patternWeight d false p ∈ s).card =
      ∑ k ∈ s, pack d B false / B^k % B := by
  have room : (univ : Finset (Pattern d)).card < B := by
    have h := pattern_mass d 1 false
    simp only [one_pow, sum_const, smul_eq_mul, mul_one] at h
    exact h.trans_lt roomB
  rw [← sum_card_fiberwise_eq_card_filter univ s (patternWeight d false)]
  apply sum_congr rfl
  intro k _
  rw [← digit_count univ (patternWeight d false) B k room, pattern_mass]

open scoped Classical in
private theorem render_band (d : ℕ) (s : Finset ℕ)
    (A : Finset (Mask (d + 1)))
    (ha : ∀ m ∈ A, ((signatures (d + 1) m).1 = flat (d + 1) 7 ∧
      count (d + 1) m = 131) ∧ cost (d + 1) false m ∈ s) :
    ∃ P : Finset (Leaves ℕ (d + 1)),
      P.card ≤ (univ.filter fun p : Pattern d => patternWeight d false p ∈ s).card ∧
      ∀ m ∈ A, (signatures (d + 1) m).2 ∈ P := by
  refine ⟨(univ.filter fun p : Pattern d => patternWeight d false p ∈ s).image (render d 7),
    card_image_le, ?_⟩
  intro m hm
  obtain ⟨⟨hf,_⟩,hc⟩ := ha m hm
  obtain ⟨p,hp,ep⟩ := encode d (occ (root (d + 1) m)) (occ (root (d + 1) m)) false m hf
  rw [add_sub_cancel_right] at ep
  rw [← hp] at hc
  exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hc⟩, ep⟩

-- The concrete mask is a nested product with 127 entries.
set_option linter.constructorNameAsVariable false in
private theorem band_spec (s : Finset ℕ) (m : Mask 6) (hm : m ∈ band s) :
    ((signatures 6 m).1 = flat 6 7 ∧ count 6 m = 131) ∧ cost 6 false m ∈ s := by
  classical
  rw [band, mem_filter, whole, mem_filter] at hm
  exact ⟨⟨hm.1.2, hm.2.1⟩, hm.2.2⟩

set_option linter.constructorNameAsVariable false in
private theorem palette (s : Finset ℕ) :
    ∃ P : Finset (Leaves ℕ 6), P.card ≤ (∑ k ∈ s, pack 5 base false / base ^ k % base) ∧
      ∀ m ∈ band s, (signatures 6 m).2 ∈ P := by
  rw [← pattern_count 5 base (by decide +kernel)]
  exact render_band 5 s (band s) (band_spec s)

set_option maxHeartbeats 4000000 in
private theorem sizes :
    (∑ i ∈ primary, pack 5 base false / base ^ i % base) = 104139 ∧
    (∑ i ∈ ({53} : Finset ℕ), pack 5 base false / base ^ i % base) = 10080 ∧
    (∑ i ∈ lowerBand, pack 5 base false / base ^ i % base) = 28859 ∧
    (∑ i ∈ ({66} : Finset ℕ), pack 5 base false / base ^ i % base) = 19296 := by
  simp only [primary, lowerBand, sum_filter, sum_singleton, sum_range_succ, sum_range_zero]
  decide +kernel

set_option linter.constructorNameAsVariable false in
/-- The primary band plus up to 10080 additional signatures at price 53. -/
theorem select {k B : ℕ} (hk : k ≤ 10080)
    (hc : 10080 * (256 * (B + 256)) ≤
      10080 * 86760049213658200505705942209282707739872 +
      k * 5528352360945206907837522227323240366080) :
    ∃ A : Finset (Mask 6), ∃ P : Finset (Leaves ℕ 6),
      256 * (B + 256) ≤ A.card ∧ P.card ≤ 104139 + k ∧
      (∀ x ∈ A, (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131) ∧
      (∀ x ∈ A, (signatures 6 x).2 ∈ P) := by
  exact McaPoleMass.select_bands (priceCount := fun i => pack 5 base false / base ^ i % base)
    band (fun x => (signatures 6 x).2) (cost 6 false)
    (fun x => (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131)
    band_spec palette (s := primary) (t := {53}) (by
      apply disjoint_left.mpr
      intro x hx hy
      simp only [primary, mem_filter, mem_singleton, mem_range] at hx hy
      omega) (by decide : 0 < 10080) hk sizes.1 sizes.2.1 (by
        rw [masses.1, masses.2.1]
        exact hc)

set_option linter.constructorNameAsVariable false in
/-- The lower band plus up to 19296 additional signatures at price 66. -/
theorem select_lower {k B : ℕ} (hk : k ≤ 19296)
    (hc : 19296 * (256 * (B + 256)) ≤
      19296 * 36212123455340369842722243670659468557536 +
      k * 14640886041803200201353223894189267673088) :
    ∃ A : Finset (Mask 6), ∃ P : Finset (Leaves ℕ 6),
      256 * (B + 256) ≤ A.card ∧ P.card ≤ 28859 + k ∧
      (∀ x ∈ A, (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131) ∧
      (∀ x ∈ A, (signatures 6 x).2 ∈ P) := by
  exact McaPoleMass.select_bands (priceCount := fun i => pack 5 base false / base ^ i % base)
    band (fun x => (signatures 6 x).2) (cost 6 false)
    (fun x => (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131)
    band_spec palette (s := lowerBand) (t := {66}) (by
      apply disjoint_left.mpr
      intro x hx hy
      simp only [lowerBand, mem_filter, mem_singleton, mem_range] at hx hy
      omega) (by decide : 0 < 19296) hk sizes.2.2.1 sizes.2.2.2 (by
        rw [masses.2.2.1, masses.2.2.2]
        exact hc)

set_option linter.constructorNameAsVariable false in
/-- Mask supply for gain twenty at the full production budget. -/
theorem gain_twenty :
    ∃ A : Finset (Mask 6), ∃ P : Finset (Leaves ℕ 6),
      256 * (2^128 + 256) ≤ A.card ∧ P.card ≤ 104782 ∧
      (∀ x ∈ A, (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131) ∧
      (∀ x ∈ A, (signatures 6 x).2 ∈ P) := by
  exact select (k := 643) (B := 2^128) (by decide) (by decide +kernel)

#print axioms gain_twenty
#print axioms select_lower
end ProximityGap.McaPoleAdjacency
