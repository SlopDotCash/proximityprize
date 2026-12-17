/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank
import ArkLib.Research.ProximityGap.Frontier.PinnedResultantList

/-! # Pinned resultant counts with unrestricted interpolation supports

The source count and local rank are independent of the shorter agreement cuts.
The characteristic guard now covers all three successive resultants. -/
namespace ProximityGap.PinnedCappedLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

open UnrestrictedResultantLists (source source_eq)
noncomputable section

structure OutputSound (p : CapProfile) (B : ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2 ^ 30
  two : 2 ≤ p.k
  cp : 0 < p.c
  vp : 0 < p.v
  block : TriangularThree.fast p.m p.W p.v = p.r
  cols : source (p.k - 1) (p.m * p.A) p.W p.v p.c = p.N
  surplus : 2 ^ 30 * p.r < p.N
  budget : (p.v : ℚ) *
    PinnedResultantLists.price (2 ^ 30) p.A p.k 3 p.c p.v ≤ (B : ℚ)

/-- Over characteristic zero or above the recursive guard, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem OutputSound.scalar {p : CapProfile} {B : ℕ} (h : OutputSound p B) {F : Type} [Field F]
    (ch : ringChar F = 0 ∨
      max (p.k - 1) (RecursiveResultantLists.height 3 p.c p.v) < ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2 ^ 30) → F)) (1 - (p.A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  classical
  let g : ℝ := ((p.A - p.k : ℕ) : ℝ) / 2 ^ 30
  have hD : 0 < p.k - 1 := by have := h.two; omega
  have rank := TriangularThree.origin_rank (F := F) (m := p.m) (W := p.W) (c := p.c) (v := p.v)
    (L := ((p.m * p.A : ℕ) : ℝ)) hD
  rw [h.block] at rank
  have lower := capped_source_card_lower (L := p.m * p.A) (W := p.W) (v := p.v) (c := p.c) hD
  rw [← source_eq, h.cols] at lower
  have threshold : capacityAgreementThreshold g (2 ^ 30) p.k = p.A := by
    have he : g * ((2 ^ 30 : ℕ) : ℝ) = ((p.A - p.k : ℕ) : ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold, he, Nat.ceil_natCast, Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2 ^ 30) p.k = 1 - (p.A : ℝ) / 2 ^ 30 := by
    dsimp [capacityRadius, g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad, ←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0 ≤ g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨H, cert, hsupp⟩ := CappedPartitionSupport.supported_certificate_of_origin_rank
    (ℓ := 0) (k := p.k) (A := p.A) hD
    (show ((p.m * p.A : ℕ) : ℝ) ≤ ((p.m * p.A : ℕ) : ℝ) from le_rfl)
    (show p.k ≤ p.k - 1 + 1 by omega) dom (fun x => Polynomial.C (f x)) (by intro x; simp)
    rank (h.surplus.trans_le lower)
  obtain ⟨list, hlist, hcard⟩ := PinnedResultantLists.close_list_le dom f cert
    (fun u hu => (hsupp u hu).2.1) h.cp (by have := h.two; omega) h.kA h.An h.vp ch
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over prime fields above the guard, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem OutputSound.all_width {p : CapProfile} {B : ℕ} (h : OutputSound p B) {q : ℕ}
    [Fact q.Prime] (hq : RecursiveResultantLists.height 3 p.c p.v < q)
    (dom : Fin (2 ^ 30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2 ^ 30) → ZMod q))) (1 - (p.A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hn : 2 ^ 30 ≤ q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q)) = q := ringChar.eq _ q
  have hk : p.k - 1 < q :=
    (Nat.sub_lt (by have := h.two; omega) one_pos).trans_le ((h.kA.trans h.An).trans hn)
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr ((max_lt hk hq).trans_eq ch.symm)) (dom.trans ⟨φ, φ.injective⟩))


#print axioms OutputSound.all_width

end
end ProximityGap.PinnedCappedLists
