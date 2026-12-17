/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.SeparatedDenominatorTaylor

/-! # The actual separant grade in an affine jet flow

For a differential polynomial of grade J, the cleared vector field has
increment b+delta, delta=J-(u+b*r). The separant is charged separately by s.
Thus the derivative recurrence costs b+delta+s, rather than b+2*delta.
-/
set_option autoImplicit false
namespace ProximityGap.AffineSeparantFlow
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor PolynomialFlow
noncomputable section
variable {F : Type*} [Field F] {r u b J s : ℕ}

/-- Formal differentiation before the next, unknown highest jet is inserted. -/
def baseVelocity (o : JetVariable r) : DifferentialPolynomial F r :=
  match o with
  | none => 1
  | some i => if h : i.val < r then C (i.val+1 : F) * X (some ⟨i.val+1, by omega⟩) else 0

def forcing (Q : DifferentialPolynomial F r) : DifferentialPolynomial F r :=
  flow baseVelocity Q

def velocity (Q : DifferentialPolynomial F r) (o : JetVariable r) : DifferentialPolynomial F r :=
  if o = some (Fin.last r) then -forcing Q else separant Q (Fin.last r) * baseVelocity o

private theorem base_degree (o : JetVariable r) :
    (baseVelocity (F := F) o).weightedTotalDegree (jetWeight u b) ≤ jetWeight u b o + b := by
  classical
  cases o with
  | none =>
    change (1 : DifferentialPolynomial F r).weightedTotalDegree (jetWeight u b) ≤ _
    rw [← C_1, weightedTotalDegree_C]
    exact Nat.zero_le _
  | some i =>
    dsimp only [baseVelocity]
    split_ifs with hi
    · apply (weightedTotalDegree_mul_le _ _ _).trans
      rw [weightedTotalDegree_C, zero_add]
      apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      apply X_mem_restrictWeightedDegree
      simp [jetWeight, jetDegreeWeight, indexWeight, Nat.mul_add, Nat.add_assoc]
    · simp [weightedTotalDegree_zero]

theorem forcing_degree (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J) :
    (forcing Q).weightedTotalDegree (jetWeight u b) ≤ J+b :=
  (flow_degree baseVelocity (jetWeight u b) b base_degree Q).trans (Nat.add_le_add_right hJ b)

/-- The vector-field increment depends on the equation grade, even when the
actual separant has a much smaller grade. -/
theorem velocity_degree (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) (o : JetVariable r) :
    (velocity Q o).weightedTotalDegree (jetWeight u b) ≤
      jetWeight u b o + (b+AffineGradeTaylor.loss r u b J) := by
  classical
  unfold velocity
  split_ifs with ho
  · subst o
    have hn : (-forcing Q).weightedTotalDegree (jetWeight u b) ≤ J+b := by
      apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      apply Submodule.neg_mem
      exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr (forcing_degree Q hJ)
    apply hn.trans
    simp only [jetWeight, jetDegreeWeight, indexWeight, Option.elim_some, mul_one, Fin.val_last]
    unfold AffineGradeTaylor.loss
    omega
  · apply (weightedTotalDegree_mul_le _ _ _).trans
    apply (Nat.add_le_add hS (base_degree o)).trans
    omega

/-- A checked numerator bound with only one full loss and one actual separant grade. -/
theorem numerator_degree (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) (l : ℕ) :
    (SeparatedDenominatorTaylor.numerator (velocity Q) (separant Q (Fin.last r))
      (some 0) l).weightedTotalDegree (jetWeight u b) ≤
      u + l * (b+AffineGradeTaylor.loss r u b J+s) := by
  simpa only [jetWeight, jetDegreeWeight, indexWeight, Option.elim_some, mul_one,
    Fin.val_zero, mul_zero, add_zero] using
    SeparatedDenominatorTaylor.numerator_degree (velocity Q) (separant Q (Fin.last r))
      (jetWeight u b) (b+AffineGradeTaylor.loss r u b J) s
      (velocity_degree Q hJ hS hs) hS (some 0) l

/-- Common coefficients obey the improved unit price; there is no extra
condition u<=b+delta. -/
theorem common_degree (Q : DifferentialPolynomial F r)
    (hJ : Q.weightedTotalDegree (jetWeight u b) ≤ J)
    (hS : (separant Q (Fin.last r)).weightedTotalDegree (jetWeight u b) ≤ s)
    (hs : s ≤ AffineGradeTaylor.loss r u b J) {L j : ℕ} (hj : j < L) :
    (SeparatedDenominatorTaylor.common (velocity Q) (separant Q (Fin.last r))
      (some 0) L j).weightedTotalDegree (jetWeight u b) ≤
      L * max u (b+AffineGradeTaylor.loss r u b J+s) := by
  simpa only [jetWeight, jetDegreeWeight, indexWeight, Option.elim_some, mul_one,
    Fin.val_zero, mul_zero, add_zero] using
    SeparatedDenominatorTaylor.common_degree (velocity Q) (separant Q (Fin.last r))
      (jetWeight u b) (b+AffineGradeTaylor.loss r u b J) s
      (velocity_degree Q hJ hS hs) hS (hs.trans (Nat.le_add_left _ _)) (some 0) hj

private theorem hasse_successor (P : Polynomial F) (j : ℕ) :
    (Polynomial.hasseDeriv j P).derivative =
      Polynomial.C (j+1 : F) * Polynomial.hasseDeriv (j+1) P := by
  have hh := congrArg (fun L : Polynomial F →ₗ[F] Polynomial F => L P)
    (Polynomial.hasseDeriv_comp (R := F) 1 j)
  simpa [Polynomial.hasseDeriv_one, LinearMap.comp_apply, Nat.add_comm,
    Nat.choose_one_right, nsmul_eq_mul, Polynomial.C_eq_natCast, add_mul] using hh

private theorem chain_remainder {τ : Type*} [Fintype τ]
    (V : τ → MvPolynomial τ F) (z : τ → Polynomial F) (j : τ)
    (hz : ∀ i, aeval z (V i) + aeval z (pderiv j (X i : MvPolynomial τ F)) *
      (z j).derivative = (z i).derivative)
    (p : MvPolynomial τ F) :
    aeval z (flow V p) + aeval z (pderiv j p) * (z j).derivative = (aeval z p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, add_mul]
    linear_combination hp + hq
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_mul]
    simp only [map_add, map_mul, aeval_X, flow_X, Polynomial.derivative_mul]
    linear_combination (aeval z p) * hz i + z i * hp

/-- On a solution of Q, the cleared vector field equals the separant times
ordinary differentiation of every Hasse jet. This is a polynomial identity. -/
theorem solution_velocity (Q : DifferentialPolynomial F r) (P : Polynomial F)
    (hQ : differentialSpecialization Q P = 0) (o : JetVariable r) :
    differentialSpecialization (velocity Q o) P =
      differentialSpecialization (separant Q (Fin.last r)) P *
        (differentialSpecialization (X o) P).derivative := by
  classical
  let z : JetVariable r → Polynomial F := fun v => differentialSpecialization (X v) P
  have heval : (aeval z : DifferentialPolynomial F r →ₐ[F] Polynomial F) =
      differentialSpecializationHom P := by
    ext i
    rw [aeval_X]
    rfl
  have hz : ∀ i : JetVariable r, aeval z (baseVelocity (F := F) i) +
      aeval z (pderiv (some (Fin.last r)) (X i : DifferentialPolynomial F r)) *
        (z (some (Fin.last r))).derivative = (z i).derivative := by
    rintro (_ | i)
    · simp [baseVelocity, z]
    · by_cases hi : i.val < r
      · have hne : some i ≠ some (Fin.last r) := by
          intro he
          have := congrArg (fun q : Option (Fin (r+1)) => q.map Fin.val) he
          simp only [Option.map_some, Fin.val_last, Option.some.injEq] at this
          omega
        simp only [baseVelocity, dite_eq_left hi, map_mul, aeval_C, Polynomial.algebraMap_eq,
          aeval_X, pderiv_X_of_ne hne, map_zero, zero_mul, add_zero, z,
          differentialSpecialization_jet]
        exact (hasse_successor P i.val).symm
      · have he : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
        subst i
        simp [baseVelocity, z]
  have hchain := chain_remainder baseVelocity z (some (Fin.last r)) hz Q
  rw [heval] at hchain
  change differentialSpecialization (forcing Q) P +
    differentialSpecialization (separant Q (Fin.last r)) P *
      (differentialSpecialization (X (some (Fin.last r))) P).derivative =
        (differentialSpecialization Q P).derivative at hchain
  rw [hQ, map_zero] at hchain
  unfold velocity
  split_ifs with ho
  · subst o
    change (differentialSpecializationHom P) (-forcing Q) = _
    rw [map_neg]
    change -differentialSpecialization (forcing Q) P = _
    linear_combination -hchain
  · have he := hz o
    rw [pderiv_X_of_ne ho, map_zero, zero_mul, add_zero] at he
    change (differentialSpecializationHom P) (_ * _) = _
    rw [map_mul, ← heval, he, heval]
    rfl

/-- The refined numerator represents actual derivatives of every solution;
its denominator exponent is independent of the degree bookkeeping. -/
theorem solution_numerator (Q : DifferentialPolynomial F r) (P : Polynomial F)
    (hQ : differentialSpecialization Q P = 0) (l : ℕ) :
    differentialSpecialization
      (SeparatedDenominatorTaylor.numerator (velocity Q) (separant Q (Fin.last r)) (some 0) l) P =
      differentialSpecialization (separant Q (Fin.last r)) P ^ (2*l) *
        Polynomial.derivative^[l] P := by
  let z : JetVariable r → Polynomial F := fun v => differentialSpecialization (X v) P
  have heval : (aeval z : DifferentialPolynomial F r →ₐ[F] Polynomial F) =
      differentialSpecializationHom P := by
    ext i
    rw [aeval_X]
    rfl
  have hz : ∀ i, aeval z (velocity Q i) = aeval z (separant Q (Fin.last r)) * (z i).derivative := by
    intro i
    rw [heval]
    exact solution_velocity Q P hQ i
  have hh := SeparatedDenominatorTaylor.specialize_numerator
    (velocity Q) (separant Q (Fin.last r)) z hz (some 0) l
  rw [heval] at hh
  simpa only [differentialSpecializationHom_apply, z, differentialSpecialization_jet,
    Fin.val_zero, Polynomial.hasseDeriv_zero, LinearMap.id_apply] using hh

#print axioms forcing_degree
#print axioms velocity_degree
#print axioms numerator_degree
#print axioms common_degree
#print axioms solution_velocity
#print axioms solution_numerator
end
end ProximityGap.AffineSeparantFlow
