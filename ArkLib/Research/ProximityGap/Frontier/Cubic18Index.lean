/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.GradeDependentSlots
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionChain

/-! # Expose the derivative index on a nested-support certificate

Keep the original partition-column witness until both exponents have been bounded.
The interpolation and primitive-content arguments are unchanged.
-/
set_option autoImplicit false
namespace ProximityGap.Cubic18
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open PartitionOriginCertificate SecondOrderBlockCounts GradeDependentSlots
open PositiveJetSlots (positiveSet mem_positiveSet)
open private column column_injective constraints total weight exponent from
  ArkLib.Research.ProximityGap.Frontier.GradeDependentSlots

set_option maxHeartbeats 2000000 in
/-- Nested supports with the two bounds consumed by line_onecubic. -/
theorem certificate_with_index {F : Type} [Field F] {D W e m n A k ν H : ℕ}
    (f : ℕ → ℕ → ℕ) (C : ℕ → ℕ)
    (cut : ℕ → ℕ → ℕ × ℕ) (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ t b, b ≤ e → f t b + 2 * b ≤ W)
    (hnested : ∀ b, Antitone (fun t => f t b)) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → F[X]) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * GradeDependentCertificate.rowSlots m W e f ν H cut parent <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ S16L30Region.IndexStays cert.Q W 0 := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(partitionSupportExponents D 2 W ((m * A + W : ℕ) : ℝ) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup, -⟩ := GradeDependentCertificate.certificate_with_height (H := H)
    e f cut parent (by omega) hkD dom w hw
    J ht (fun s t hts => by
      change (s.2.2.1.val, s.1.val) ∈ positiveSet e (f t)
      apply mem_positiveSet.mpr
      refine ⟨by omega, ?_⟩
      have hc := (constraints s).2.2
      have hh : t ≤ s.2.1.val := by
        change t ≤ totalJetDegree (exponent s) at hts
        rwa [total] at hts
      exact hc.trans (hnested s.1.val hh)) (fun s => weight hD s) hbudget (by
      change n * GradeDependentCertificate.rowSlots m W e f ν H cut parent <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ e
    omega
  · intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    have hmem := (mem_partitionSupportExponents.mp (J s).property).1
    rw [Nat.mul_zero, Nat.add_zero, ← S16L30Region.jetDerivativeWeight_eq]
    exact hmem

end ProximityGap.Cubic18
