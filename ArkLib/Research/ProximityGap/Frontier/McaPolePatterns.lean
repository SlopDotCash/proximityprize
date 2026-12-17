/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaPoleMass
import ArkLib.Research.ProximityGap.Frontier.McaAnchorLiftAveragingFour

/-! # Choosing masks by the prices of signed differences

The rotated path sum is determined by the signed differences of the
siblings. Use all patterns in the first band and choose the most
populous signatures from a second, disjoint band by averaging.
-/

set_option autoImplicit false

set_option maxRecDepth 10000
namespace ProximityGap.McaPoleMass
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

private def patternWeight : (d : ℕ) → Pattern d → ℕ
  | 0, _ => 0
  | d+1, (i,l,r) => fee (d + 1) (digitCost i) + (patternWeight d l + patternWeight d r)

/-- The running value is the target plus the rotated minus original path sum. -/
private def render : (d : ℕ) → ℤ → Pattern d → Leaves ℕ (d + 1)
  | 0, z, _ => flat 1 z.toNat
  | d+1, z, (i,l,r) =>
    (render d (z + i.val - 2) l, render d (z + 2 - i.val) r)

private theorem encode (d x y : ℕ) (m : Mask (d + 1))
    (h : (traces (d + 1) x y m).1 = flat (d + 1) 7) :
    ∃ p : Pattern d, patternWeight d p = cost (d + 1) m ∧
      render d (7 + (y : ℤ) - x) p = (traces (d + 1) x y m).2 := by
  induction d generalizing x y with
  | zero =>
    rcases m with ⟨_,l,r⟩
    change (x + occ l, x + occ r) = (7, 7) at h
    obtain ⟨hl,hr⟩ := Prod.mk.inj h
    refine ⟨(), ?_, ?_⟩
    · change 0 = fee 0 (occ l - occ r + (occ r - occ l)) + (0 + 0)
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
    obtain ⟨p,hp,ep⟩ := ih _ _ l hl
    obtain ⟨q,hq,eq⟩ := ih _ _ r hr
    have bound : ∀ c : Choice, occ c ≤ 2 := by decide
    have ha : a ≤ 2 := bound _
    have hb : b ≤ 2 := bound _
    let i : Fin 5 := ⟨2 + b - a, by omega⟩
    refine ⟨(i,p,q), ?_, ?_⟩
    · change fee (d + 1) (digitCost i) + (patternWeight d p + patternWeight d q) =
        fee (d + 1) (a - b + (b - a)) + (cost (d + 1) l + cost (d + 1) r)
      rw [hp, hq]
      rw [show digitCost i = a - b + (b - a) by dsimp only [digitCost, i]; omega]
    · change (render d (7 + (y : ℤ) - x + i.val - 2) p,
        render d (7 + (y : ℤ) - x + 2 - i.val) q) =
        ((traces (d + 1) (x+a) (y+b) l).2, (traces (d + 1) (x+b) (y+a) r).2)
      rw [← ep, ← eq]
      dsimp only [i]
      congr 2 <;> omega

private theorem digit_mass (d B : ℕ) :
    (∑ i : Fin 5, B ^ fee d (digitCost i)) = 1 + 2 * B ^ fee d 1 + 2 * B^20 := by
  rw [Fin.sum_univ_five]
  change B^20 + B^(fee d 1) + B^0 + B^(fee d 1) + B^20 = _
  ring

private def pack : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, B => (1 + 2 * B ^ fee (d + 1) 1 + 2 * B^20) * (pack d B)^2

private theorem pattern_mass (d B : ℕ) :
    (∑ p : Pattern d, B ^ patternWeight d p) = pack d B := by
  induction d with
  | zero =>
    change (∑ _ : Unit, B ^ 0) = 1
    simp
  | succ d ih =>
    change (∑ u : Fin 5 × Pattern d × Pattern d,
      B ^ (fee (d + 1) (digitCost u.1) + (patternWeight d u.2.1 + patternWeight d u.2.2))) = _
    rw [pack, sq, ← ih, ← digit_mass]
    simp only [Fintype.sum_prod_type, pow_add, ← mul_sum, ← sum_mul]

private def base : ℕ := 5^31 + 1

private theorem pattern_count (d B : ℕ) (roomB : pack d 1 < B) (s : Finset ℕ) :
    (univ.filter fun p : Pattern d => patternWeight d p ∈ s).card =
      ∑ k ∈ s, pack d B / B^k % B := by
  have room : (univ : Finset (Pattern d)).card < B := by
    have h := pattern_mass d 1
    simp only [one_pow, sum_const, smul_eq_mul, mul_one] at h
    exact h.trans_lt roomB
  rw [← sum_card_fiberwise_eq_card_filter univ s (patternWeight d)]
  apply sum_congr rfl
  intro k _
  rw [← digit_count univ (patternWeight d) B k room, pattern_mass]

private theorem small_pack :
    (∑ k ∈ range 17, pack 5 base / base ^ k % base) = 41803 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  decide +kernel

private theorem extra_pack :
    (∑ k ∈ ({17, 19} : Finset ℕ), pack 5 base / base ^ k % base) = 116480 := by
  rw [sum_insert (show (17 : ℕ) ∉ ({19} : Finset ℕ) by decide), sum_singleton]
  decide +kernel

open scoped Classical in
private theorem render_band (d : ℕ) (s : Finset ℕ)
    (A : Finset (Mask (d + 1)))
    (ha : ∀ m ∈ A, ((signatures (d + 1) m).1 = flat (d + 1) 7 ∧
      count (d + 1) m = 131) ∧ cost (d + 1) m ∈ s) :
    ∃ P : Finset (Leaves ℕ (d + 1)),
      P.card ≤ (univ.filter fun p : Pattern d => patternWeight d p ∈ s).card ∧
      ∀ m ∈ A, (signatures (d + 1) m).2 ∈ P := by
  refine ⟨(univ.filter fun p : Pattern d => patternWeight d p ∈ s).image (render d 7),
    card_image_le, ?_⟩
  intro m hm
  obtain ⟨⟨hf,_⟩,hc⟩ := ha m hm
  obtain ⟨p,hp,ep⟩ := encode d (occ (root (d + 1) m)) (occ (root (d + 1) m)) m hf
  rw [add_sub_cancel_right] at ep
  rw [← hp] at hc
  exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hc⟩, ep⟩

-- The concrete mask is a nested product with 127 entries.
set_option linter.constructorNameAsVariable false in
private theorem band_spec (s : Finset ℕ) (m : Mask 6) (hm : m ∈ band s) :
    ((signatures 6 m).1 = flat 6 7 ∧ count 6 m = 131) ∧ cost 6 m ∈ s := by
  classical
  rw [band, mem_filter, whole, mem_filter] at hm
  exact ⟨⟨hm.1.2, hm.2.1⟩, hm.2.2⟩

set_option linter.constructorNameAsVariable false in
private theorem palette (s : Finset ℕ) :
    ∃ P : Finset (Leaves ℕ 6), P.card ≤ (∑ k ∈ s, pack 5 base / base ^ k % base) ∧
      ∀ m ∈ band s, (signatures 6 m).2 ∈ P := by
  rw [← pattern_count 5 base (by decide +kernel)]
  exact render_band 5 s (band s) (band_spec s)

/-- A full price band and the most populous part of a disjoint band suffice
whenever their combined mass at the average price covers the target. -/
theorem select_bands {α β : Type} (S : Finset ℕ → Finset α)
    (f : α → β) (c : α → ℕ) (R : α → Prop)
    (hs : ∀ s, ∀ x ∈ S s, R x ∧ c x ∈ s)
    {priceCount : ℕ → ℕ}
    (hp : ∀ s, ∃ P : Finset β, P.card ≤ (∑ k ∈ s, priceCount k) ∧
      ∀ m ∈ S s, f m ∈ P)
    {s t : Finset ℕ} (disj : Disjoint s t)
    {u v k B : ℕ} (hv : 0 < v) (hk : k ≤ v)
    (hu : (∑ i ∈ s, priceCount i) = u)
    (hpv : (∑ i ∈ t, priceCount i) = v)
    (hc : v * (256 * (B + 256)) ≤ v * (S s).card + k * (S t).card) :
    ∃ A : Finset α, ∃ P : Finset β,
      256 * (B + 256) ≤ A.card ∧ P.card ≤ u + k ∧
      (∀ x ∈ A, R x) ∧ (∀ x ∈ A, f x ∈ P) := by
  classical
  obtain ⟨P,hP,cp⟩ := hp s
  obtain ⟨Q,hQ,cq⟩ := hp t
  have pa : P.card ≤ u := hP.trans_eq hu
  have pb : Q.card ≤ v := hQ.trans_eq hpv
  obtain ⟨T,W,hT,hW,ht,ct⟩ := McaAnchorLift.best_part (S t) Q f cq pb hk
  have dis : Disjoint (S s) T := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp disj (hs _ x hx).2 (hs _ x (hT hy)).2
  refine ⟨S s ∪ T, P ∪ W, ?_, (card_union_le _ _).trans
    (Nat.add_le_add pa hW), ?_, ?_⟩
  · rw [card_union_of_disjoint dis]
    apply Nat.le_of_mul_le_mul_left _ hv
    rw [Nat.mul_add v (S s).card]
    exact hc.trans (Nat.add_le_add_left ht _)
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hs _ x h).1
    · exact (hs _ x (hT h)).1
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (cp x h)
    · exact mem_union_right _ (ct x h)

set_option linter.constructorNameAsVariable false in
/-- Retain enough masks to fix two locator values, with at most
`41803 + k` possible rotated signatures. -/
theorem select {k B : ℕ} (hk : k ≤ 116480)
    (hc : 116480 * (256 * (B + 256)) ≤
      116480 * 38354145794695107825885773332065708414176 +
      k * 69721873651525764515415753901416370786304) :
    ∃ A : Finset (Mask 6), ∃ P : Finset (Leaves ℕ 6),
      256 * (B + 256) ≤ A.card ∧ P.card ≤ 41803 + k ∧
      (∀ x ∈ A, (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131) ∧
      (∀ x ∈ A, (signatures 6 x).2 ∈ P) := by
  exact select_bands (priceCount := fun i => pack 5 base / base ^ i % base)
    band (fun x => (signatures 6 x).2) (cost 6)
    (fun x => (signatures 6 x).1 = flat 6 7 ∧ count 6 x = 131)
    band_spec palette (s := range 17) (t := {17, 19}) (by
      apply disjoint_left.mpr
      intro x hx hy
      simp only [mem_insert, mem_singleton, mem_range] at hx hy
      omega) (by decide : 0 < 116480) hk small_pack extra_pack (by
        rw [two_masses.1, two_masses.2]
        exact hc)

#print axioms select_bands
#print axioms select
end ProximityGap.McaPoleMass
