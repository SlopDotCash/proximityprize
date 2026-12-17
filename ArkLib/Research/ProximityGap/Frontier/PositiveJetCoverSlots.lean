/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PositiveJetCoverCertificate
import ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots

/-! # Exact source slots with displacement-dependent row covers
The source columns and separant invariant are those of `PositiveJetSlots`.
Only the rank cost has changed, using `PositiveJetCoverCertificate`.
-/
set_option autoImplicit false
namespace ProximityGap.PositiveJetCoverSlots
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PositiveJetSlots
open private column column_injective total weight exponent from
  ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots
noncomputable section
/-- Closed low-column count for a top-exponent cut, including the empty cut. -/
theorem low_count (e : ℕ) (f : ℕ → ℕ) (t lo hi b : ℕ) :
    PositiveJetRank.count ((positiveSet e f).filter fun q => q.2 < b) t lo hi =
      ∑ j ∈ range (e+1), if j < b then min (width f t j) (hi-2*j)-(lo-2*j) else 0 := by
  classical
  by_cases hb : b = 0
  · simp [hb, PositiveJetRank.count]
  · have he : (positiveSet e f).filter (fun q => q.2 < b) =
        positiveSet (min e (b-1)) f := by
      ext q
      rcases q with ⟨a,j⟩
      simp only [mem_filter, mem_positiveSet, Nat.le_min]
      omega
    rw [he, count_eq]
    have hn : min e (b-1)+1 = min (e+1) b := by omega
    rw [hn, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, Nat.lt_min]

/-- Exact-location interpolation with a separate total-degree cap in each top class. -/
theorem certificate {F : Type} [Field F] {D W e m n A k ν H : ℕ} (f C : ℕ → ℕ) (cut : ℕ → ℕ → ℕ × ℕ)
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * PositiveJetCoverCertificate.rowSlots m W (positiveSet e f) ν H cut <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ ClassCapMixedChain.Stays cert.Q C 0 := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(PositiveJetRank.exponents D W ((m * A + W : ℕ) : ℝ) (positiveSet e f) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup⟩ := PositiveJetCoverCertificate.certificate (H := H)
    (positiveSet e f) cut (by omega) hkD dom w hw
    J ht (fun s => weight hD s) hbudget (by
      change n * PositiveJetCoverCertificate.rowSlots m W (positiveSet e f) ν H cut <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ e
    omega
  · intro u hu i hi
    obtain ⟨s, rfl⟩ := hsup u hu
    change i ≤ s.1.val + 0 at hi
    rw [show totalJetDegree (J s).val = s.2.1.val from total s, Nat.add_zero]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans (hmono (by omega))

#print axioms low_count
#print axioms certificate
end
end ProximityGap.PositiveJetCoverSlots
