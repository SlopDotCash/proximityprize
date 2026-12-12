/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderAllWidthLists
import ArkLib.Research.ProximityGap.Frontier.SecondOrderOriginBlocks

/-! # Order-two lists at length `2^30` with large multiplicity

For primes `p` below the BLS12-381 scalar prime the budget `⌊p/2^128⌋` can be as small as
`2^118` (`p ≥ 2^246`). Order three is then budget-limited to multiplicities near `30`, while the
order-two charge stays far below the budget at every practical multiplicity. This file
instantiates the order-two partition profile directly at `n = 2^30` with multiplicities
`300, 256, 240, 220`, using the actual-stage common-order charge
`directJetCommonOrderSum (2^30) A k k v 2`. All four charges are below `2^96`, so the bounds hold
for every prime `p ≥ 2^224`.

The rank and support counts are `SecondOrderOriginBlocks.origin_rank` and `source_card_lower`;
the kernel replays the block sum over the blocks with a nonempty row range (`fastBlock2`).

## Main statements

* `Sound2.scalar`, `Sound2.all_width`: an order-two profile whose rank, source and charge
  conditions hold for `B` bounds every list at radius `1 - A/2^30` by `B`, over every field of
  characteristic `0` or at least `2^30`, and over every prime field at every width.
* `production_budget`: for every prime `p ≥ 2^224`, the lists of `profiles` are at most
  `⌊p/2^128⌋` at 340,677,306 / 583,726,647 / 745,667,914 / 852,782,123 errors (`errors`).
* `gain`: these exceed the order-two floors of `SecondOrderAllWidthLists` by
  1,725,114 / 1,766,967 / 1,703,242 / 2,124,843 errors.
-/

namespace ProximityGap.SecondOrderSponsorLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts SecondOrderOriginBlocks
open ThirdOrderAllWidthLists (sumTo sumTo_eq Profile)

/-! ### Kernel-evaluable sums -/

/-- The order-two block budget restricted to blocks with a nonempty row range. -/
def fastBlock2 (m W v : ℕ) : ℕ :=
  sumTo (fun t => sumTo (fun z =>
    min (countBelow t (W+m-(z+t)) - countBelow t (W-(z+t)))
      (countBelow t (W+1) - countBelow t (W-z))) (W+m-t)) (v+1)

theorem fastBlock2_eq (m W v : ℕ) : fastBlock2 m W v = blockBudget m W v := by
  rw [fastBlock2, sumTo_eq, blockBudget]
  apply sum_congr rfl
  intro t _
  rw [sumTo_eq, ← sum_subset (range_mono (Nat.sub_le (W+m) t)) ?_]
  intro z _ hz
  rw [mem_range, not_lt] at hz
  simp only [show W+m-(z+t) = 0 by omega, ThirdOrderOriginBlocks.countBelow_zero, Nat.zero_sub,
    Nat.zero_min]

/-- The order-two source budget as a left-to-right sum. -/
def fastSource2 (D L W v : ℕ) : ℕ :=
  sumTo (fun t => countBelow t (W+1) * (L-D*t)) (v+1)

theorem fastSource2_eq (D L W v : ℕ) : fastSource2 D L W v = sourceBudget D L W v := by
  rw [fastSource2, sumTo_eq, sourceBudget]

/-- The order-two common-order sum through one natural stage sum. -/
theorem common2_eq (n A k K v : ℕ) :
    directJetCommonOrderSum n A k K v 2 =
      dimensionSensitiveIncidenceProduct n A k 1 2 *
        ((sumTo (fun j => j*(1+2*K*(j-1))^2) (v+1) : ℕ) : ℚ) := by
  rw [directJetCommonOrderSum, sumTo_eq, Nat.cast_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

/-! ### Sound order-two profiles -/

/-- The arithmetic side conditions under which an order-two profile certifies the list budget
`B`: message dimension `k`, agreement `A`, multiplicity `m`, derivative budget `W`, jet cap `v`,
rank bound `r` and source lower bound `N`, with coarse degree `k-1` and cutoff `m·A`. -/
structure Sound2 (c : Profile) (B : ℕ) : Prop where
  kA : c.k ≤ c.A
  An : c.A ≤ 2^30
  three : 3 ≤ c.k
  kn : c.k ≤ 2^30
  vn : c.v < 2^30
  cut : c.m*c.A ≤ (c.k-1)*(c.v+1)
  block : blockBudget c.m c.W c.v = c.r
  source : sourceBudget (c.k-1) (c.m*c.A) c.W c.v = c.N
  surplus : 2^30*c.r < c.N
  budget : directJetCommonOrderSum (2^30) c.A c.k c.k c.v 2 ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem Sound2.scalar {c : Profile} {B : ℕ} (h : Sound2 c B) {F : Type} [Field F]
    (hchar : ringChar F = 0 ∨ 2^30 ≤ ringChar F) (dom : Fin (2^30) ↪ F) :
    Code.Lambda (code dom c.k : Set (Fin (2^30) → F)) (1-(c.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  classical
  let g : ℝ := ((c.A-c.k:ℕ):ℝ)/2^30
  have hD : 0<c.k-1 := by have := h.three; omega
  have hv := ThirdOrderOriginBlocks.jet_cap (d := 2) (W := c.W) h.cut
  have rank := origin_rank (F := F) (m := c.m) hD hv
  rw [h.block] at rank
  have lower := source_card_lower (L := c.m*c.A) (W := c.W) (v := c.v) hD
  rw [h.source] at lower
  have threshold : capacityAgreementThreshold g (2^30) c.k = c.A := by
    have he : g*((2^30:ℕ):ℝ) = ((c.A-c.k:ℕ):ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold,he,Nat.ceil_natCast,Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2^30) c.k = 1-(c.A:ℝ)/2^30 := by
    dsimp [capacityRadius,g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad,←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0≤g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨cert⟩ := certificate_of_origin_rank (ℓ := 0) hD
    (show ((c.m*c.A:ℕ):ℝ) ≤ ((c.m*c.A:ℕ):ℝ) from le_rfl)
    (show c.k ≤ c.k-1+1 by omega) dom (fun x => Polynomial.C (f x)) (by intro x; simp)
    hv rank (h.surplus.trans_le lower)
  have ch : ringChar F=0 ∨ max (c.k-1) (max 2 c.v) < ringChar F := by
    apply hchar.imp_right
    intro hp
    have h₁ : c.k-1 < 2^30 := (Nat.sub_lt (by have := h.three; omega) one_pos).trans_le h.kn
    have h₂ : 2 < 2^30 := by norm_num
    exact max_lt (h₁.trans_le hp) (max_lt (h₂.trans_le hp) (h.vn.trans_le hp))
  obtain ⟨stages, terminal, list, hchain, hlist, _, hactual⟩ :=
    exists_closePolynomial_list_of_curve_certificate_actualStages dom f cert h.kA ch
  have hweight := (cert.specialization_sound (RingHom.id F) (0 : F)).2.1
  have hcommon := directJetStageCharge_sum_le_commonOrderSum hchain (2^30) c.A c.k
    (max c.k (2+1)) c.v h.An hweight
  have hK : max c.k (2+1) = c.k := max_eq_left h.three
  have hsame : directJetCommonOrderSum (2^30) c.A c.k (max c.k (2+1)) c.v 2 =
      directJetCommonOrderSum (2^30) c.A c.k c.k c.v 2 := by rw [hK]
  have hq : (list.card : ℚ) ≤ B := hactual.trans (hcommon.trans (hsame.trans_le h.budget))
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over every prime field admitting the sites, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem Sound2.all_width {c : Profile} {B : ℕ} (h : Sound2 c B) {p : ℕ} [Fact p.Prime]
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod p) (RatFunc (ZMod p))
  have hp : 2^30≤p := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod p))=p := ringChar.eq _ p
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hp.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))

/-! ### The budget `2^96`: every prime `p ≥ 2^224` -/

/-- The four order-two profiles, in descending rate order. -/
def profiles : Fin 4 → Profile
  | 0 => ⟨536870912,733064518,300,131,409,132116008,141858483678920305⟩
  | 1 => ⟨268435456,490015177,256,161,467,125467136,134719311710082420⟩
  | 2 => ⟨134217728,328073910,240,183,586,132129644,141873124972511348⟩
  | 3 => ⟨67108864,220959701,220,197,724,121887468,130875672329527950⟩

set_option maxRecDepth 100000 in
private theorem block₀ : fastBlock2 300 131 409 = 132116008 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₁ : fastBlock2 256 161 467 = 125467136 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₂ : fastBlock2 240 183 586 = 132129644 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem block₃ : fastBlock2 220 197 724 = 121887468 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₀ :
    fastSource2 (536870912-1) (300*733064518) 131 409 = 141858483678920305 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₁ :
    fastSource2 (268435456-1) (256*490015177) 161 467 = 134719311710082420 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₂ :
    fastSource2 (134217728-1) (240*328073910) 183 586 = 141873124972511348 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem source₃ :
    fastSource2 (67108864-1) (220*220959701) 197 724 = 130875672329527950 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem stage₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (409+1) =
    8052336406077273524215564165 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem stage₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (467+1) =
    3422353506641890468970998494 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem stage₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (586+1) =
    2121849643350120724263247831 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem stage₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (724+1) =
    1236269411275367585834860850 := by decide +kernel

private theorem budget₀ :
    directJetCommonOrderSum (2^30) 733064518 536870912 536870912 409 2 ≤ ((2^96:ℕ):ℚ) := by
  rw [common2_eq, stage₀]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₁ :
    directJetCommonOrderSum (2^30) 490015177 268435456 268435456 467 2 ≤ ((2^96:ℕ):ℚ) := by
  rw [common2_eq, stage₁]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₂ :
    directJetCommonOrderSum (2^30) 328073910 134217728 134217728 586 2 ≤ ((2^96:ℕ):ℚ) := by
  rw [common2_eq, stage₂]
  norm_num [dimensionSensitiveIncidenceProduct]

private theorem budget₃ :
    directJetCommonOrderSum (2^30) 220959701 67108864 67108864 724 2 ≤ ((2^96:ℕ):ℚ) := by
  rw [common2_eq, stage₃]
  norm_num [dimensionSensitiveIncidenceProduct]

/-- All four order-two profiles certify the budget `2^96`. -/
theorem sound (i : Fin 4) : Sound2 (profiles i) (2^96) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock2_eq _ _ _).symm.trans block₀, (fastSource2_eq _ _ _ _).symm.trans source₀,
      by decide, budget₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock2_eq _ _ _).symm.trans block₁, (fastSource2_eq _ _ _ _).symm.trans source₁,
      by decide, budget₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock2_eq _ _ _).symm.trans block₂, (fastSource2_eq _ _ _ _).symm.trans source₂,
      by decide, budget₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      (fastBlock2_eq _ _ _).symm.trans block₃, (fastSource2_eq _ _ _ _).symm.trans source₃,
      by decide, budget₃⟩

/-- At length `2^30`, every prime `p ≥ 2^224` gives the integer 128-bit list budget
`⌊p/2^128⌋` at the four order-two radii and all widths. -/
theorem production_budget {p : ℕ} [Fact p.Prime] (hp : 2^224 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := profiles i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((sound i).all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^96*2^128 ≤ 2^224).trans hp)

/-- The certified error counts and message dimensions of the four order-two profiles. -/
theorem errors (i : Fin 4) :
    2^30 - (profiles i).A = ![340677306, 583726647, 745667914, 852782123] i ∧
      (profiles i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

/-- The gain over the order-two floors `338952192, 581959680, 743964672, 850657280` of
`SecondOrderAllWidthLists.production_budget`. -/
theorem gain (i : Fin 4) :
    2^30 - (profiles i).A = ![338952192, 581959680, 743964672, 850657280] i +
      ![1725114, 1766967, 1703242, 2124843] i := by
  fin_cases i <;> decide

end ProximityGap.SecondOrderSponsorLists

#print axioms ProximityGap.SecondOrderSponsorLists.Sound2.scalar

#print axioms ProximityGap.SecondOrderSponsorLists.Sound2.all_width

#print axioms ProximityGap.SecondOrderSponsorLists.sound

#print axioms ProximityGap.SecondOrderSponsorLists.production_budget

#print axioms ProximityGap.SecondOrderSponsorLists.errors

#print axioms ProximityGap.SecondOrderSponsorLists.gain
