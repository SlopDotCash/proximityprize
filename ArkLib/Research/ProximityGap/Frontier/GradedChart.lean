/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.GradedPullContact
import ArkLib.Research.ProximityGap.Frontier.TriangularLocalRank

/-! # Forward coordinates for the actual fourth-order contact conditions

Changing the visible jet variables in the normalized substitution to
Zⱼ + T Zⱼ₊₁ cancels each interior term in the backwards Taylor sum.
The error term cancels the final term. This supplies coefficient vanishing
in the forward chart directly from the local constraints.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedChart
open TriangularContact
noncomputable section

variable {K : Type} [Field K]

def changeJets : LocalPolynomial K 4 →ₐ[K] DifferentialPolynomial K 4 :=
  aeval fun
    | none => X none
    | some none => X (some 4)
    | some (some j) => X (some j.castSucc) + X none * X (some j.succ)

def forward (x y : K) : DifferentialPolynomial K 4 →ₐ[K] DifferentialPolynomial K 4 :=
  changeJets.comp (normalizedLocalSubstitution 4 x y)

theorem forward_time (x y : K) :
    forward x y (X none) = C x + X none := by
  simp [forward, changeJets, localT]

theorem forward_jet (x y : K) (j : Fin 4) :
    forward x y (X (some j.succ)) =
      X (some j.castSucc) + X none * X (some j.succ) := by
  simp [forward, changeJets, localY]

theorem forward_value (x y : K) :
    forward x y (X (some 0)) = C y + X none * X (some 0) := by
  simp [forward, changeJets, localCorrection, Fin.sum_univ_four, localT, localY, localE, localAux]
  ring

theorem vanish (x y : K) (Q : DifferentialPolynomial K 4) (g : ℕ)
    (hc : SatisfiesLocalConstraints g x y Q) (e : JetVariable 4 →₀ ℕ) (he : e none < g) :
    (forward x y Q).coeff e = 0 := by
  obtain ⟨P,hP⟩ := (GradedQuotient.contact_iff x y Q g).mp hc
  have ht : changeJets (K := K) (X (localT 4)) = X none := by simp [changeJets,localT]
  rw [forward,AlgHom.comp_apply,hP,map_mul,map_pow,ht,X_pow_eq_monomial,coeff_monomial_mul']
  exact ite_eq_right (by rw [Finsupp.single_le_iff]; exact he.not_ge)

#print axioms forward_time
#print axioms forward_value
#print axioms forward_jet
#print axioms vanish

end
end ProximityGap.GradedChart
