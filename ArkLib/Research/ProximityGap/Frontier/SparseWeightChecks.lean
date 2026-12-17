/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SparseStratifiedList
import ArkLib.Research.ProximityGap.Frontier.AffineStratifiedCount

/-! # Non-affine transport and degree-budget boundary clients -/
set_option autoImplicit false
namespace ProximityGap.SparseWeightChecks
open MvPolynomial PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open SparseWeightTaylor

/-- A non-affine admissible family with weights (1,2,2,2). -/
theorem plateau_transport : Transport (plateau 3 1 1) 3 1 :=
  Transport.plateau (by decide) 1 1

/-- The weighted descent can beat ordinary degree descent by an arbitrary gap. -/
theorem lower_caps :
    SparseStratifiedList.tailCap 300 800 1 6 100 = 200 ∧
    SparseStratifiedList.tailCap 300 800 1 6 130 = 20 ∧
    SparseStratifiedList.tailCap 300 800 1 6 133 = 2 ∧
    SparseStratifiedList.tailCap 300 800 1 6 0 = 300 ∧
    SparseStratifiedList.tailCap 600 1200 1 6 200 = 0 := by
  norm_num [SparseStratifiedList.tailCap]

/-- An exact coefficientwise certificate comparing the leading prices on the
support t<=600, positive-slot degree<=200, for EVERY affine slope.
Positive denominators convert this to the ratio stated in the research note. -/
theorem affine_price_obstruction (u b : ℚ) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    (201 / 100 : ℚ) * (1600 * 3193^3 / 216) * u * (u + 2*b) * (u + 3*b) ≤
      600 * (1198*u + 1195*b)^3 := by
  have h1 := pow_nonneg hu 3
  have h2 := pow_nonneg hb 3
  have h3 := mul_nonneg (sq_nonneg u) hb
  have h4 := mul_nonneg hu (sq_nonneg b)
  nlinarith

/-- A full finite-list client with a genuinely non-affine weight sequence.
The top exponent remains actual; zero and maximal-degree tails are allowed. -/
theorem full_client (Q : DifferentialPolynomial ℚ 3) (hQ : Q ≠ 0)
    (hd : jetTotalDegree Q ≤ 3)
    (hJ : Q.weightedTotalDegree (jetWeight (plateau 3 1 1)) ≤ 8)
    (dom : Fin 8 ↪ ℚ) (y : Fin 8 → ℚ) (S : Finset (Polynomial ℚ))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q dom y 4 4) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight (plateau 3 1 1))) : ℚ) *
      StratifiedPolarIncidence.price 104 6 3 / 8 +
      (SparseStratifiedList.tailCap 3 8 1 2 (jetDegree Q (Fin.last 3)) : ℚ) *
      StratifiedListStep.allPrice
        (WeightedPinnedTaylor.rate 8 4 4 (max 1 (2 *
          (max 2 (SparseStratifiedList.tailCap 3 8 1 2 (jetDegree Q (Fin.last 3))) - 1))))
        (max 2 (SparseStratifiedList.tailCap 3 8 1 2 (jetDegree Q (Fin.last 3))) - 1 : ℕ) 2 := by
  have hh := SparseStratifiedList.card_le (u := 1) (b := 1) Q hQ
    (by decide) hd hJ (by decide) (by intro i; unfold plateau; omega)
    plateau_transport (by norm_num [plateau, loss])
    (by intro i; apply Nat.cast_ne_zero.mpr; unfold weight plateau; omega)
    (by norm_num [SparseStratifiedCount.multiplicity, plateau, Fin.prod_univ_succ,
      WeightedPinnedTaylor.rate, cost, loss])
    dom y (by decide) (by decide) (by decide) (Or.inl (by simp)) S hS
  simpa only [Nat.cast_ofNat, show plateau 3 1 1 3 = 2 from rfl,
    show cost 3 1 8 (plateau 3 1 1) = 13 from rfl,
    show loss 3 8 (plateau 3 1 1) = 6 from rfl,
    show SparseStratifiedCount.multiplicity 3 (plateau 3 1 1) = 8 by
      norm_num [SparseStratifiedCount.multiplicity, plateau, Fin.prod_univ_succ],
    show WeightedPinnedTaylor.rate 8 4 4 13 = 104 by norm_num [WeightedPinnedTaylor.rate]] using hh

#print axioms plateau_transport
#print axioms lower_caps
#print axioms affine_price_obstruction
#print axioms full_client
end ProximityGap.SparseWeightChecks
