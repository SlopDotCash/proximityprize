/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayeredStaircaseSource
import ArkLib.Research.ProximityGap.Frontier.PinnedCappedList
import Batteries.Tactic.OpenPrivate

/-! # Pinned list charges on unrestricted layered interpolation supports

The layered rank and column construction are those of `LayeredStaircaseSource`.
The unrestricted exact column count removes its finite lookup guards. Combining
that certificate with the pinned recursive charge permits production profiles
with total degree above 320. No new contact identity is assumed.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedLayeredLists
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists
open StaircaseLists
open private Slots makeColumn makeColumn_injective column_height total_eq deriv_eq
  from ArkLib.Research.ProximityGap.Frontier.LayeredStaircaseSource

/-- Exact source count with arbitrary natural degree and weight ceilings. -/
def source (D L v : ℕ) (W C : ℕ → ℕ) : ℕ :=
  sumTo (fun t => UnrestrictedResultantLists.columns t (W t) (C t) * (L - D * t)) (v + 1)

noncomputable section
open Polynomial

private theorem slots_card (D L v : ℕ) (W : ℕ → ℕ) (C : ℕ → ℕ) :
    Fintype.card (Slots D L v W C) = source D L v W C := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,card_capSlice3,capBelow3_zero,Nat.sub_zero]
  rw [Fin.sum_univ_eq_sum_range (fun t => capBelow3 t (W t + 1) (C t) * (L - D * t)) (v + 1),
    source, sumTo_eq]
  simp only [UnrestrictedResultantLists.columns_eq]

/-- Solve the homogeneous constraints on the clipped, layered support.
Translation and triangular reduction bound each local matrix. -/
theorem layered_certificate {F : Type} [Field F] {D m n A k c v : ℕ} {W : ℕ → ℕ} {C H : ℕ → ℕ}
    (hD : 0 < D) (hkD : k ≤ D + 1) (dom : Fin n ↪ F) (f : Fin n → F)
    (hW : Antitone W) (hs : check C H v c = true)
    (hsize : n * LayeredTriangularThree.fast m W v < source D (m * A) v W C) :
    ∃ b, ∃ cert : SymbolicReceivedCurve.Certificate A k 0 v 3 b dom (fun i => Polynomial.C (f i)),
      (∀ u ∈ cert.Q.support, u (some (Fin.last 3)) ≤ c) ∧ Stays cert.Q H 0 ∧
      ∀ e ∈ cert.Q.support, totalJetDegree e ≤ v ∧
        fullDerivativeJetWeight e ≤ W (totalJetDegree e) := by
  classical
  let S := Slots D (m * A) v W C
  let J := makeColumn (W:=W) (L:=m * A) hs hD hW
  let cols (j : S) := SourceColumn.ofExponent (J j).val
  let φ := algebraMap (Polynomial F) (RatFunc F)
  have hi : Function.Injective cols := by
    intro a b eq
    apply makeColumn_injective (L:=m * A) (W:=W) hs hD hW
    exact Subtype.ext (by simpa [cols,J] using congrArg SourceColumn.exponent eq)
  have hdeg (j : S) : totalJetDegree (cols j).exponent ≤ v := by
    simpa [cols] using (mem_cappedExponents.mp (J j).property).2.2
  have hy (j : S) : (cols j).y₀ ≤ v := (by
    rw [SourceColumn.totalJetDegree_exponent]
    omega : (cols j).y₀ ≤ totalJetDegree (cols j).exponent).trans (hdeg j)
  have hband (j : S) : WeightedSupportEligible D 3 (W 0) ((m * A : ℕ) : ℝ) (cols j).exponent := by
    simpa [cols] using (mem_cappedExponents.mp (J j).property).1.toWeightedSupportEligible
  have hindex (j : S) :
      fullDerivativeJetWeight (cols j).exponent ≤ W (totalJetDegree (cols j).exponent) := by
    simp only [cols, SourceColumn.exponent_ofExponent]
    rw [total_eq,deriv_eq]
    change j.2.1.val.1 + 2 * j.2.1.val.2.1 + 3 * j.2.1.val.2.2 ≤
      W (j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2 +
        j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2)
    have hj := j.2.1.property
    have he : j.1.val - j.2.1.val.1 - j.2.1.val.2.1 - j.2.1.val.2.2 +
        j.2.1.val.1 + j.2.1.val.2.1 + j.2.1.val.2.2 = j.1.val := by omega
    rw [he]
    omega
  have hstack : ((supportedLocalConstraintMatrix m (fun i => Polynomial.C (dom i))
      (fun i => Polynomial.C (f i)) cols).map φ).rank ≤ n * LayeredTriangularThree.fast m W v := by
    rw [rank_map_supportedLocalConstraintMatrix, localConstraintMatrix_map]
    apply (Matrix.rank_prod_rows_le_sum _).trans
    calc
      _ ≤ ∑ _ : Fin n, LayeredTriangularThree.fast m W v := by
        apply sum_le_sum
        intro i _
        apply LayeredTriangularRank.local_rank m v W hW cols
          (φ (Polynomial.C (dom i))) (φ (Polynomial.C (f i))) hdeg
        exact hindex
      _ = _ := by simp
  have hs' : n * LayeredTriangularThree.fast m W v < Fintype.card S := by
    rw [show Fintype.card S = _ from slots_card D (m * A) v W C]
    exact hsize
  obtain ⟨cert, hsupp⟩ := exists_supported_certificate (K := RatFunc F) (A := A) (ℓ := 0) hkD dom
    (fun i => Polynomial.C (f i)) (by intro i; simp) cols hi hy hdeg
    (fun j ↦ weight_differentialWeight_lt_of_weightedSupportEligible
      (show ((m * A : ℕ) : ℝ) ≤ ((m * A : ℕ) : ℝ) from le_rfl) (hband j)) φ
    (RatFunc.algebraMap_injective F) hstack hs'
  refine ⟨_, cert, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, rfl⟩ := hsupp u hu
    simpa [cols] using (mem_cappedExponents.mp (J j).property).2.1
  · intro u hu
    obtain ⟨j, rfl⟩ := hsupp u hu
    simpa [cols,J] using column_height hs hD hW j
  · intro u hu
    obtain ⟨j, rfl⟩ := hsupp u hu
    exact ⟨hdeg j, hindex j⟩

/-- Forget the layer information when using only the pinned list price. -/
theorem certificate {F : Type} [Field F] {D m n A k c v : ℕ} {W : ℕ → ℕ} {C H : ℕ → ℕ}
    (hD : 0 < D) (hkD : k ≤ D + 1) (dom : Fin n ↪ F) (f : Fin n → F)
    (hW : Antitone W) (hs : check C H v c = true)
    (hsize : n * LayeredTriangularThree.fast m W v < source D (m * A) v W C) :
    ∃ b, ∃ cert : SymbolicReceivedCurve.Certificate A k 0 v 3 b dom (fun i => Polynomial.C (f i)),
      (∀ u ∈ cert.Q.support, u (some (Fin.last 3)) ≤ c) ∧ Stays cert.Q H 0 := by
  obtain ⟨b, cert, htop, hstays, _⟩ :=
    layered_certificate (A := A) (m := m) (k := k) hD hkD dom f hW hs hsize
  exact ⟨b, cert, htop, hstays⟩

structure OutputSound (p : CapProfile) (B : ℕ) (W : ℕ → ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2 ^ 30
  two : 2 ≤ p.k
  cp : 0 < p.c
  vp : 0 < p.v
  weight : Antitone W
  clip : StaircaseLists.check (fun _ => p.c) (fun _ => p.v) p.v p.c = true
  block : LayeredTriangularThree.fast p.m W p.v = p.r
  cols : source (p.k - 1) (p.m * p.A) p.v W (fun _ => p.c) = p.N
  surplus : 2 ^ 30 * p.r < p.N
  budget : (p.v : ℚ) *
    PinnedResultantLists.price (2 ^ 30) p.A p.k 3 p.c p.v ≤ (B : ℚ)

/-- Over characteristic zero or above the recursive guard, on every injective domain of
size `2^30`, every Reed–Solomon list at the closed profile radius has at most `B` members. -/
theorem OutputSound.scalar {p : CapProfile} {B : ℕ} {W : ℕ → ℕ} (h : OutputSound p B W)
    {F : Type} [Field F]
    (ch : ringChar F = 0 ∨
      max (p.k - 1) (RecursiveResultantLists.height 3 p.c p.v) < ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) :
    Code.Lambda (code dom p.k : Set (Fin (2 ^ 30) → F)) (1 - (p.A : ℝ) / 2 ^ 30) ≤ (B : ℕ∞) := by
  classical
  let g : ℝ := ((p.A - p.k : ℕ) : ℝ) / 2 ^ 30
  have hD : 0 < p.k - 1 := by have := h.two; omega
  have sz : 2 ^ 30 * LayeredTriangularThree.fast p.m W p.v <
      source (p.k - 1) (p.m * p.A) p.v W (fun _ => p.c) := by
    rw [h.block,h.cols]
    exact h.surplus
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
  obtain ⟨b, cert, htop, _⟩ := certificate (k := p.k) (A := p.A) (m := p.m) hD
    (show p.k ≤ p.k - 1 + 1 by omega) dom f h.weight h.clip sz
  obtain ⟨list, hlist, hcard⟩ := PinnedResultantLists.close_list_le dom f cert
    htop h.cp (by have := h.two; omega) h.kA h.An h.vp ch
  have hq : (list.card : ℚ) ≤ B := hcard.trans h.budget
  have hn : list.card ≤ B := by exact_mod_cast hq
  rw [← hlist]
  refine ⟨list.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact_mod_cast hn

/-- Over prime fields above the guard, the same bound holds simultaneously for every
center and every interleaving width. -/
theorem OutputSound.all_width {p : CapProfile} {B : ℕ} {W : ℕ → ℕ} (h : OutputSound p B W)
    {q : ℕ}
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


#print axioms layered_certificate
#print axioms certificate
#print axioms OutputSound.scalar
#print axioms OutputSound.all_width
end
end ProximityGap.PinnedLayeredLists
