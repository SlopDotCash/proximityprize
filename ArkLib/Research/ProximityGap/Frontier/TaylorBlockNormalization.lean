/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticParentFinite

/-! # Recovering the homogeneous Taylor block by setting the local parameter to one

The complementary grading makes this operation injective on coefficients
of one block, despite its failure to be injective on arbitrary polynomials.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorBlockNormalization
open MvPolynomial ReedSolomon.HiddenDerivative PolynomialDifferential Finset
open QuadraticParentFinite QuadraticTaylorParent
open private image from ArkLib.Research.ProximityGap.Frontier.HigherJetBigrading
noncomputable section
variable {R : Type*} [CommRing R]

/-- Forget only the location exponent in a local monomial. -/
def eraseExponent (e : LocalVariable 2 →₀ ℕ) : Exp :=
  exponent (e (localY 0)) (e (localY 1)) (e (localE 2))

/-- Set `T=1`, retaining `(V,B,E)` in that order. -/
def eraseImage : LocalVariable 2 → MvPolynomial (Fin 3) R
  | none => 1
  | some none => X 2
  | some (some j) => if j = 0 then X 0 else X 1

def erase : LocalPolynomial R 2 →ₐ[R] MvPolynomial (Fin 3) R := bind₁ eraseImage

theorem erase_monomial (e : LocalVariable 2 →₀ ℕ) (r : R) :
    erase (monomial e r) = monomial (eraseExponent e) r := by
  rw [erase, bind₁_monomial, monomial_eq]
  change C r * e.prod (fun i n => eraseImage i ^ n) = _
  rw [Finsupp.prod_fintype _ _ (by intro; simp)]
  simp [eraseImage, eraseExponent, exponent, Finsupp.prod_fintype,
    Fintype.prod_option, Fin.prod_univ_succ, localY, localE, localAux]
  ring

private theorem target_weight (e : LocalVariable 2 →₀ ℕ) :
    e.weight (HigherJetBigrading.targetWeight 2) =
      e (localT 2) + e (localE 2) + e (localY 0) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_two,
    HigherJetBigrading.targetWeight, localT, localE, localAux, localY]
  omega

private theorem exponent_injective_on_weight {a b : LocalVariable 2 →₀ ℕ}
    (h : eraseExponent a = eraseExponent b)
    (hw : a.weight (HigherJetBigrading.targetWeight 2) =
      b.weight (HigherJetBigrading.targetWeight 2)) : a = b := by
  have h0 := congrArg (fun e : Exp => e 0) h
  have h1 := congrArg (fun e : Exp => e 1) h
  have h2 := congrArg (fun e : Exp => e 2) h
  simp [eraseExponent, exponent] at h0 h1 h2
  rw [target_weight, target_weight] at hw
  ext v
  rcases v with _ | (_ | j)
  · change a (localT 2) = b (localT 2)
    omega
  · exact h2
  · fin_cases j <;> assumption

/-- A homogeneous complementary weight prevents coefficient merging. -/
theorem coeff_erase (P : LocalPolynomial R 2) (s : ℕ)
    (hP : P.IsWeightedHomogeneous (HigherJetBigrading.targetWeight 2) s)
    (e : LocalVariable 2 →₀ ℕ) (he : e.weight (HigherJetBigrading.targetWeight 2) = s) :
    (erase P).coeff (eraseExponent e) = P.coeff e := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [erase_monomial, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b hb hbe
    rw [ite_eq_right]
    intro hh
    exact hbe (exponent_injective_on_weight hh (by rw [hP (mem_support_iff.mp hb), he]))
  · intro he'
    simp only [ite_true]
    by_contra hn
    exact he' (mem_support_iff.mpr hn)

/-- The actual source monomial becomes the normalized homogeneous Taylor form. -/
theorem erase_source (x c a b : ℕ) :
    erase (unscaledLocalSubstitution 2 (0 : R) 0 (sourceMonomial x c ![a,b])) =
      taylor (X (0 : Fin 3) ^ c * X 1 ^ a * X 2 ^ b : MvPolynomial (Fin 3) R) := by
  have h1 := unscaledLocalSubstitution_Y_succ (R := R) 2 0 0 (0 : Fin 2)
  have h2 := unscaledLocalSubstitution_Y_succ (R := R) 2 0 0 (1 : Fin 2)
  simp only [show (0 : Fin 2).succ = (1 : Fin 3) from rfl] at h1
  simp only [show (1 : Fin 2).succ = (2 : Fin 3) from rfl] at h2
  simp [sourceMonomial, map_mul, map_pow, Fin.prod_univ_two,
    h1, h2, localCorrection, Fin.sum_univ_two, erase, eraseImage, taylor,
    localT, localE, localAux, localY]
  ring

/-- Equality of an actual local coefficient with its normalized Taylor coefficient. -/
theorem source_coefficient (x c a b : ℕ) (e : LocalVariable 2 →₀ ℕ)
    (he : e.weight (HigherJetBigrading.targetWeight 2) = x + 2 * c + a) :
    (unscaledLocalSubstitution 2 (0 : R) 0 (sourceMonomial x c ![a,b])).coeff e =
      (taylor (X (0 : Fin 3) ^ c * X 1 ^ a * X 2 ^ b : MvPolynomial (Fin 3) R)).coeff
        (eraseExponent e) := by
  have hp := (sourceMonomial_isWeightedHomogeneous (R := R)
    (HigherJetBigrading.sourceWeight 2) x c ![a,b]).bind₁ (image (by decide : 0 < 2))
  change (unscaledLocalSubstitution 2 (0 : R) 0 (sourceMonomial x c ![a,b])).IsWeightedHomogeneous
    (HigherJetBigrading.targetWeight 2) _ at hp
  simp [HigherJetBigrading.sourceWeight, Fin.sum_univ_two, Nat.mul_comm] at hp
  have h := coeff_erase _ _ hp e (by simpa [Nat.mul_comm] using he)
  rw [erase_source] at h
  exact h.symm

#print axioms erase_monomial
#print axioms coeff_erase
#print axioms erase_source
#print axioms source_coefficient
end
end ProximityGap.TaylorBlockNormalization
