/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantListCounting

/-! # A sharp monotone degree envelope for the singular-jet resultant

Retains the highest-degree subtraction from `JetResultantDegree.lower_degree`.
This is a bound on actual singular solution families, not a construction of a
second independent interpolation equation or an operational threshold theorem.
-/
set_option autoImplicit false
namespace ProximityGap.SharpSingularJet
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
noncomputable section

/-- The discriminant degree is monotone up to the allowed highest-jet degree. -/
theorem degree_envelope {b t c v : ℕ} (hb : 0 < b) (hbt : b ≤ t)
    (hbc : b ≤ c) (htv : t ≤ v) (hcv : c ≤ v) :
    (b - 1) * t + b * (t - 1) - b * (b - 1) ≤ (2 * c - 1) * v - c * c := by
  have hb1 : b - 1 + 1 = b := by omega
  have ht1 : t - 1 + 1 = t := by omega
  have hc1 : 2 * c - 1 + 1 = 2 * c := by omega
  have hsub : b * (b - 1) ≤ (b - 1) * t + b * (t - 1) := by
    nlinarith [Nat.mul_le_mul_left (b - 1) hbt]
  have he := Nat.sub_add_cancel hsub
  have hright : c * c ≤ (2 * c - 1) * v := by
    have hc : 1 ≤ c := by omega
    nlinarith [Nat.mul_le_mul_left c hcv]
  have hr := Nat.sub_add_cancel hright
  have hdiff : c - b + b = c := by omega
  have hd : 2 * v - c - b + c + b = 2 * v := by omega
  nlinarith [Nat.zero_le ((c - b) * (2 * v - c - b)),
    Nat.mul_le_mul_left (2 * b - 1) htv]

variable {F : Type*} [Field F] {r : ℕ}

/-- All positive highest-degree equations satisfy the sharper envelope. -/
theorem lower_degree (Q : DifferentialPolynomial F (r + 1)) {c v : ℕ}
    (hb : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (hv : jetTotalDegree Q ≤ v) (hcv : c ≤ v) :
    jetTotalDegree (JetSeparantElimination.lower Q) ≤ (2 * c - 1) * v - c * c :=
  (JetSeparantElimination.lower_degree Q).trans
    (degree_envelope hb (jetDegree_le_total Q _) hc hv hcv)

/-- Count actual singular solutions one derivative order lower, using the
sharp envelope. Irreducibility is explicit and only used for nonvanishing. -/
theorem singular_card {n A c v : ℕ}
    (Q : DifferentialPolynomial F (r + 1)) (hQ : Irreducible Q)
    (hb : 0 < jetDegree Q (Fin.last (r + 1)))
    (hc : jetDegree Q (Fin.last (r + 1)) ≤ c)
    (hv : jetTotalDegree Q ≤ v) (hcv : c ≤ v)
    (K k : ℕ) (hK : r < K) (hkK : k ≤ K)
    (domain : Fin n ↪ F) (received : Fin n → F) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨
      max (K - 1) (max v ((2 * c - 1) * v - c * c)) < ringChar F)
    (S : Finset (Polynomial F))
    (hS : ∀ P ∈ S,
      P ∈ directJetAgreementSolutions Q domain received k A ∧
      differentialSpecialization (separant Q (Fin.last (r + 1))) P = 0) :
    (S.card : ℚ) ≤ (((2 * c - 1) * v - c * c : ℕ) : ℚ) *
      (dimensionSensitiveIncidenceProduct n A k 1 r *
        ((2 * c - 1) * v - c * c : ℕ) *
        (1 + 2 * K * ((2 * c - 1) * v - c * c - 1) : ℕ) ^ r) := by
  have hcQ : ringChar F = 0 ∨ v < ringChar F := hchar.imp_right
    (fun h => (Nat.le_max_left v _).trans_lt ((Nat.le_max_right _ _).trans_lt h))
  have hcast : (jetDegree Q (Fin.last (r + 1)) : F) ≠ 0 :=
    (jetDegreeCastsNeZero_of_jetTotalDegree_charGuard
      hv hcQ) _ _ hb le_rfl
  have hd := lower_degree Q hb hc hv hcv
  have hRchar : ringChar F = 0 ∨ max (K - 1) ((2 * c - 1) * v - c * c) < ringChar F :=
    hchar.imp_right (fun h =>
      (max_le_max_left _ (Nat.le_max_right _ _)).trans_lt h)
  have h := ResultantListCounting.finite_common (JetSeparantElimination.lower Q)
    (JetSeparantElimination.lower_ne_zero_of_degree hQ hcast) K k
    ((2 * c - 1) * v - c * c) hK hkK domain received hkA hAn hd hRchar S (by
      intro P hP
      have hs := hS P hP
      exact ⟨JetSeparantElimination.singular_solution Q hb P hs.1.1 hs.2, hs.1.2⟩)
  apply h.trans
  have hp := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hd

#print axioms degree_envelope
#print axioms lower_degree
#print axioms singular_card
end
end ProximityGap.SharpSingularJet
