/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentSupport
import ArkLib.Research.ProximityGap.Frontier.TaylorRankAssembly

/-! # Coefficient-sensitive rank bounds for normalized displacement blocks -/
set_option autoImplicit false
namespace ProximityGap.TaylorParentBlocks
open MvPolynomial Finset Module
open QuadraticTaylorParent QuadraticParentFinite TaylorParentSupport SecondOrderBlockCounts
noncomputable section

/-- Normalized block: positive source exponents versus output contact weight. -/
def block {F : Type*} [Field F] (P : Finset (ℕ × ℕ)) (t lo hi outlo outhi : ℕ) :
    Matrix (Slice t outlo outhi) (sources P t lo hi) F :=
  fun q v => (taylor (monomial v.val (1 : F))).coeff
    (exponent (t - q.val.1 - q.val.2) q.val.1 q.val.2)

/-- The normalized monomial form, without coefficient division. -/
theorem monomial_powers {R : Type*} [CommRing R] (v : Exp) :
    monomial v (1 : R) = X 0 ^ v 0 * X 1 ^ v 1 * X 2 ^ v 2 := by
  rw [monomial_eq]
  simp [Finsupp.prod_fintype, Fin.prod_univ_succ]
  ring

/-- Nonzero entries dominate both positive source exponents. -/
theorem positive {F : Type*} [Field F] (v q : Exp)
    (hn : (taylor (monomial v (1 : F))).coeff q ≠ 0) : v 1 ≤ q 0 ∧ v 2 ≤ q 1 := by
  rw [monomial_powers, map_mul, map_mul, map_pow, map_pow, map_pow] at hn
  simp [taylor] at hn
  have hp : ∀ (P : MvPolynomial (Fin 3) F) (k : Fin 3) (b : ℕ),
      (P * X k ^ b).coeff q ≠ 0 → b ≤ q k := by
    intro P k b h
    rw [MvPolynomial.X_pow_eq_monomial, coeff_mul_monomial'] at h
    split_ifs at h with hle
    · exact Finsupp.single_le_iff.mp hle
    · exact False.elim (h rfl)
  refine ⟨?_, hp _ _ _ hn⟩
  apply hp ((X 0 - X 1 + X 2) ^ v 0 * X 1 ^ v 2) 0 (v 1)
  rw [mul_assoc, mul_comm (X 1 ^ v 2), ← mul_assoc]
  exact hn

/-- The coefficient readout cannot exceed the truncated polynomial image. -/
theorem rank_truncation {F : Type*} [Field F]
    (P : Finset (ℕ × ℕ)) (t lo hi outlo outhi : ℕ) :
    (block (F := F) P t lo hi outlo outhi).rank ≤
    finrank F (LinearMap.range (((weightedTruncation outputWeight outhi).comp
      (taylor (K := F)).toLinearMap).domRestrict
        (restrictSupport F (sources P t lo hi : Set Exp)))) := by
  classical
  let S := restrictSupport F (sources P t lo hi : Set Exp)
  let _ : Module.Finite F S := Module.Finite.of_basis (basisRestrictSupport F _)
  let T := ((weightedTruncation outputWeight outhi).comp
    (taylor (K := F)).toLinearMap).domRestrict S
  let row (q : Slice t outlo outhi) := exponent (t - q.val.1 - q.val.2) q.val.1 q.val.2
  apply (TaylorRankAssembly.rank_le_linear_image _
    ((LinearMap.pi fun q => MvPolynomial.lcoeff F (row q)).comp T) ?_).trans
      (TaylorRankAssembly.coeff_image_rank T row)
  intro v
  refine ⟨⟨monomial v.val 1, ?_⟩, ?_⟩
  · intro d hd
    have hh := support_monomial_subset hd
    simp only [mem_singleton] at hh
    exact hh ▸ v.property
  · ext q
    change (weightedTruncation outputWeight outhi (taylor (monomial v.val (1 : F)))).coeff
      (row q) = _
    have hc : (row q).weight outputWeight < outhi := by
      have hq := q.property
      simpa [row, exponent, Finsupp.weight_eq_sum, Fin.sum_univ_succ,
        outputWeight, Nat.mul_comm] using hq.2.2
    rw [coeff_weightedTruncation, ite_eq_left hc]
    rfl

/-- A common quadratic parent bounds the actual normalized block. -/
theorem rank_parent {F : Type*} [Field F] (e : ℕ) (f : ℕ → ℕ)
    (t lo W outlo outhi i j : ℕ) :
    (block (F := F) (PositiveJetSlots.positiveSet e f) t lo (W + 1) outlo outhi).rank ≤
      PositiveJetRank.count (PositiveJetSlots.positiveSet e f) t lo (W + 1) +
        countBelow (t - i - 2 * j) (outhi - (i + 2 * j)) - (residuals e f t lo W i j).card :=
  (rank_truncation _ _ _ _ _ _).trans (rank_bound e f t lo W i j outhi)

/-- The same block admits each rectangular row/column cover. -/
theorem rank_cover {F : Type*} [Field F] (P : Finset (ℕ × ℕ))
    (t lo hi outlo outhi a b : ℕ) :
    (block (F := F) P t lo hi outlo outhi).rank ≤
      PositiveJetCoverRank.highCount t outlo outhi a b +
        PositiveJetRank.count (P.filter fun q => q.1 < a ∨ q.2 < b) t lo hi := by
  classical
  let M := block (F := F) P t lo hi outlo outhi
  let R := univ.filter fun q : Slice t outlo outhi => a ≤ t - q.val.1 - q.val.2 ∧ b ≤ q.val.1
  let C := univ.filter fun v : sources P t lo hi => v.val 1 < a ∨ v.val 2 < b
  have h := HigherJetBigrading.rank_le_vertex_cover M R C ?_
  · apply h.trans (Nat.add_le_add ?_ ?_)
    · have he : R.card = Fintype.card (PositiveJetCoverRank.HighRows t outlo outhi a b) := by
        simp [R, Fintype.card_subtype]
      rw [he, PositiveJetCoverRank.card_high]
    · let E : ↥C ↪ sources (P.filter fun q => q.1 < a ∨ q.2 < b) t lo hi :=
        ⟨fun v => ⟨v.val.val, by
          have hs := mem_sources.mp v.val.property
          have hc := (mem_filter.mp v.property).2
          exact mem_sources.mpr ⟨hs.1,mem_filter.mpr ⟨hs.2.1,hc⟩,hs.2.2⟩⟩,
          by
            intro x y h
            apply Subtype.ext
            apply Subtype.ext
            have hh := congrArg
              (fun x : sources (P.filter fun q => q.1 < a ∨ q.2 < b) t lo hi => x.val) h
            exact hh⟩
      have hh := Fintype.card_le_of_injective _ E.injective
      simpa only [Fintype.card_coe, sources_card] using hh
  · intro q v hq hv
    by_contra hn
    have hp := positive v.val (exponent (t - q.val.1 - q.val.2) q.val.1 q.val.2) hn
    have hc : ¬(v.val 1 < a ∨ v.val 2 < b) := by simpa [C] using hv
    apply hq
    simp only [R, mem_filter, mem_univ, true_and]
    change v.val 1 ≤ t - q.val.1 - q.val.2 ∧ v.val 2 ≤ q.val.1 at hp
    omega

#print axioms positive
#print axioms rank_truncation
#print axioms rank_parent
#print axioms rank_cover
end
end ProximityGap.TaylorParentBlocks
