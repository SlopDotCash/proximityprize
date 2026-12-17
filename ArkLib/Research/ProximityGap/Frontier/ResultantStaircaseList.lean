/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseSource
import ArkLib.Research.ProximityGap.Frontier.ResultantListCounting

/-! # Resultant counting for staircase interpolation

The interpolation and scalar-to-interleaved assembly adapt `StaircaseList`.
The new field guard and charge use the lower-order singular resultant. -/
namespace ProximityGap.ResultantStaircaseLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

open StaircaseLists
noncomputable section

structure OutputSound (p : CapProfile) (B : ℕ) (C H : ℕ → ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2 ^ 30
  four : 4 ≤ p.k
  kn : p.k ≤ 2 ^ 30
  cp : 0 < p.c
  rn : 2 * p.c * p.v < 2 ^ 30
  v320 : p.v ≤ 320
  W216 : p.W + 1 < 216
  clip : check C H p.v p.c = true
  block : TriangularThree.fast p.m p.W p.v = p.r
  cols : source (p.k - 1) (p.m * p.A) p.W p.v C = p.N
  surplus : 2 ^ 30 * p.r < p.N
  budget : (p.v : ℚ) * ResultantListCounting.unitCharge (2 ^ 30) p.A p.k p.k p.c p.v ≤ (B:ℚ)

/-- Over characteristic zero or characteristic at least `2^30`, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem OutputSound.scalar {p : CapProfile} {B : ℕ} {C H : ℕ → ℕ}
    (h : OutputSound p B C H) {F : Type} [Field F]
    (hchar : ringChar F = 0 ∨ 2 ^ 30 ≤ ringChar F) (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2 ^ 30) → F)) (1 - (p.A:ℝ) / 2 ^ 30) ≤ (B:ℕ∞) := by
  classical
  let g : ℝ := ((p.A - p.k:ℕ):ℝ) / 2 ^ 30
  have hD : 0 < p.k - 1 := by have := h.four; omega
  have sz : 2 ^ 30 * TriangularThree.fast p.m p.W p.v <
      source (p.k - 1) (p.m * p.A) p.W p.v C := by
    rw [h.block, h.cols]
    exact h.surplus
  have threshold : capacityAgreementThreshold g (2 ^ 30) p.k = p.A := by
    have he : g * ((2 ^ 30:ℕ):ℝ) = ((p.A - p.k:ℕ):ℝ) := by dsimp [g]; ring
    rw [capacityAgreementThreshold,he,Nat.ceil_natCast,Nat.add_sub_of_le h.kA]
  have rad : capacityRadius g (2 ^ 30) p.k = 1 - (p.A:ℝ) / 2 ^ 30 := by
    dsimp [capacityRadius,g]
    rw [Nat.cast_sub h.kA]
    ring
  rw [←rad,←Nat.ceil_natCast (R := ℝ) B]
  apply lambda_le_ceil_of_closePolynomialSet_bound (show 0 ≤ g by dsimp [g]; positivity)
    (by positivity)
  intro f
  rw [threshold]
  obtain ⟨b, cert, htop, hs⟩ := certificate (k:=p.k) (A:=p.A) (m:=p.m) hD
    (show p.k ≤ p.k - 1 + 1 by omega) dom f h.v320 h.W216 h.clip sz
  have ch : ringChar F = 0 ∨ max (p.k - 1) (2 * p.c * p.v) < ringChar F := by
    apply hchar.imp_right
    intro hp
    have h₁ : p.k - 1 < 2 ^ 30 := (Nat.sub_lt (by have := h.four; omega) one_pos).trans_le h.kn
    exact max_lt (h₁.trans_le hp) (h.rn.trans_le hp)
  obtain ⟨list, hlist, hcard⟩ := ResultantListCounting.close_list_le dom f cert
    htop h.cp h.four h.kA h.An ch
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over every prime field admitting the sites, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem OutputSound.all_width {p : CapProfile} {B : ℕ} {C H : ℕ → ℕ}
    (h : OutputSound p B C H) {q : ℕ}
    [Fact q.Prime] (dom : Fin (2 ^ 30) ↪ ZMod q) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2 ^ 30) → ZMod q))) (1 - (p.A:ℝ) / 2 ^ 30) ≤ (B:ℕ∞) := by
  let φ := algebraMap (ZMod q) (RatFunc (ZMod q))
  have hq : 2 ^ 30 ≤ q := by simpa using Fintype.card_le_of_injective dom dom.injective
  have ch : ringChar (RatFunc (ZMod q)) = q := ringChar.eq _ q
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hq.trans_eq ch.symm)) (dom.trans ⟨φ,φ.injective⟩))


#print axioms OutputSound.all_width

end
end ProximityGap.ResultantStaircaseLists
