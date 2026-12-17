/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdGradedCertificate

/-! # Explicit third-order graded source slots

All location powers below the coarse specialization cutoff are retained.
The resulting scalar source count has one factor H+1-t per total jet grade.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdGradedSlots
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ThirdOrderOriginBlocks PartitionOriginCertificate
open private SourceSlots makeColumn makeColumn_injective total_eq makeExponent
  from ArkLib.Research.ProximityGap.Frontier.ThirdOrderOriginBlocks
noncomputable section
/-- Source dimension, including the scalar-height discount. -/
def source (D L W v H : ℕ) : ℕ :=
  ∑ t ∈ range (v + 1), countBelow3 t (W + 1) * (L - D * t) * (H + 1 - t)
private theorem total_column {D L W v : ℕ} (hD : 0 < D) (s : SourceSlots D L W v) :
    totalJetDegree (makeColumn hD s).val = s.1.val := by
  rw [total_eq]
  change s.1.val - s.2.1.val.1 - s.2.1.val.2.1 - s.2.1.val.2.2+
    s.2.1.val.1 + s.2.1.val.2.1 + s.2.1.val.2.2 = s.1.val
  have := s.2.1.property.1
  omega
/-- Exact source scalar-slot count for the concrete selected columns. -/
theorem source_eq (D L W v H : ℕ) (hD : 0 < D) :
    (∑ s : SourceSlots D L W v, (H + 1 - totalJetDegree (makeColumn hD s).val)) =
      source D L W v H := by
  simp only [total_column,Fintype.sum_sigma,Fintype.card_prod,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,card_slice3,countBelow3_zero,Nat.sub_zero]
  simp only [source]
  exact Fin.sum_univ_eq_sum_range
    (fun t => countBelow3 t (W + 1) * (L - D * t) * (H + 1 - t)) (v + 1)
/-- Unconditional existence on any received line when the explicit integer
surplus is positive; no matrix-rank hypothesis remains. -/
theorem certificate {F : Type} [Field F] {D W m n A k v H : ℕ}
    (hD : 0 < D) (hkD : k ≤ D + 1) (dom : Fin n ↪ F) (w : Fin n → F[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) (hbudget : 0 < m * A)
    (hs : n * ThirdGradedCertificate.rowSlots m W v H < source D (m * A) W v H) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 v 3 H dom w,
      (∀ u ∈ cert.Q.support, fullDerivativeJetWeight u ≤ W) ∧
      ∀ u, cert.Q.coeff u ∈ Polynomial.degreeLT F (H + 1 - totalJetDegree u) := by
  classical
  let J : SourceSlots D (m * A) W v ↪
      ↥(partitionSupportExponents D 3 W ((m * A:ℕ):ℝ) hD) :=
    ⟨makeColumn hD, makeColumn_injective hD⟩
  have ht (s : SourceSlots D (m * A) W v) : totalJetDegree (J s).val ≤ v := by
    change totalJetDegree (makeColumn hD s).val ≤ v
    rw [total_column]
    omega
  have hweight (s : SourceSlots D (m * A) W v) :
      Finsupp.weight (differentialWeight D) (J s).val < m * A := by
    have he := (mem_partitionSupportExponents.mp (J s).property).2
    have hcoarse : (J s).val none + D * totalJetDegree (J s).val < m * A := by
      exact_mod_cast he
    exact (weight_le_add_mul_totalJetDegree D _).trans_lt hcoarse
  obtain ⟨cert,hcert⟩ := ThirdGradedCertificate.certificate (H := H) hD hkD dom w hw
    J ht hweight hbudget (by
      change n * ThirdGradedCertificate.rowSlots m W v H <
        ∑ s : SourceSlots D (m * A) W v, (H + 1 - totalJetDegree (makeColumn hD s).val)
      rwa [source_eq])
  refine ⟨cert,?_,hcert.2⟩
  intro u hu
  obtain ⟨s,rfl⟩ := hcert.1 u hu
  exact (mem_partitionSupportExponents.mp (J s).property).1
#print axioms source_eq
#print axioms certificate
end
end ProximityGap.ThirdGradedSlots
