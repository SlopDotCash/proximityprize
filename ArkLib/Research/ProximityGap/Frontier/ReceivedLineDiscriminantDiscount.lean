/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineNewtonLoss
import Mathlib.Algebra.Squarefree.Basic

/-! # Removing repeated vertical discriminant degree

A squarefree divisor keeps at most one copy of each vertical root.
The remaining copies forced by received-line order therefore reduce its
degree. This is a degree saving for the actual discriminant, not an
assumed tangent-height inequality.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineDiscriminantDiscount
open Polynomial Finset
open ReceivedLineNewtonLoss PrimeHDQuadraticDiscriminant

section Domain
variable {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι]

/-- Squarefreeness limits each linear-factor multiplicity to one. -/
theorem rootMultiplicity_le_one {Q : A[X]} (hQ : Q ≠ 0) (hsq : Squarefree Q) (x : A) :
    Q.rootMultiplicity x ≤ 1 := by
  by_contra hn
  have hd : (X - C x) ^ 2 ∣ Q := (le_rootMultiplicity_iff hQ).mp (by omega)
  have hu := hsq (X - C x) (by simpa only [pow_two] using hd)
  have hz := natDegree_eq_zero_of_isUnit hu
  simp at hz

/-- For any squarefree divisor of a polynomial, forced root multiplicities
beyond the first are absent from its degree budget. The coefficient ring
may itself be a polynomial ring; only distinct site differences must be units. -/
theorem squarefree_divisor_degree {D Q : A[X]} (hD : D ≠ 0) (hQ : Squarefree Q) (hdiv : Q ∣ D)
    (x : ι → A) (hsep : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (e : ι → ℕ) (he : ∀ i, (X - C (x i)) ^ (e i) ∣ D) :
    Q.natDegree + ∑ i, (e i - 1) ≤ D.natDegree := by
  classical
  obtain ⟨R,rfl⟩ := hdiv
  have hQ0 := left_ne_zero_of_mul hD
  have hR0 := right_ne_zero_of_mul hD
  have hpow : ∀ i, (X - C (x i)) ^ (e i - 1) ∣ R := by
    intro i
    apply (le_rootMultiplicity_iff hR0).mp
    have hm := (le_rootMultiplicity_iff hD).mpr (he i)
    rw [rootMultiplicity_mul hD] at hm
    have hq := rootMultiplicity_le_one hQ0 hQ (x i)
    omega
  have hp : (∏ i, (X - C (x i)) ^ (e i - 1)) ∣ R := by
    apply prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (hsep i j hij)).pow_left.pow_right
    · intro i _; exact hpow i
  have hdeg : (∏ i, (X - C (x i)) ^ (e i - 1)).natDegree = ∑ i, (e i - 1) := by
    rw [natDegree_prod univ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero (x i)))]
    simp [natDegree_pow]
  have hh := natDegree_le_of_dvd hp hR0
  rw [hdeg] at hh
  rw [natDegree_mul hQ0 hR0]
  omega
end Domain

section Field
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Newton orders reduce the degree of every actual squarefree discriminant
divisor. There is no genericity assumption on the received ordinates. -/
theorem discriminant_discount (P : K[X][X]) (hP : P ≠ 0) (hb : 2 ≤ P.natDegree)
    (hD : P.discr ≠ 0) (Q : K[X]) (hQ : Squarefree Q) (hdiv : Q ∣ P.discr)
    (x y : ι → K) (hx : Function.Injective x) :
    Q.natDegree + ∑ i, (discOrdQuad P.natDegree (order P (x i) (y i)) - 1) ≤ P.discr.natDegree := by
  apply squarefree_divisor_degree hD hQ hdiv x
    (fun i j hij => (sub_ne_zero.mpr (fun he => hij (hx he))).isUnit)
  intro i
  exact X_sub_C_pow_dvd_discr_of_biMultGE _ _ P hb _ ((order_ge_iff P hP _ _ _).mp le_rfl)

/-- An exact tangent-line lower bound on quadratic vertical multiplicity.
It is valid at zero order and at order exceeding one as well. -/
theorem quadratic_discount (m a : ℕ) :
    2 * a * m ≤ (m * (m - 1) - 1) + a * (a + 1) + 1 := by
  have h : (2 * a + 1) * m ≤ m ^ 2 + a * (a + 1) := by
    by_cases hm : m ≤ a
    · nlinarith [Nat.zero_le ((a - m) * (a - m + 1))]
    · have : a + 1 ≤ m := by omega
      nlinarith [Nat.zero_le ((m - a) * (m - a - 1))]
  have he : m * (m - 1) + m = m ^ 2 := by
    cases m <;> simp; ring
  have ht : m * (m - 1) ≤ (m * (m - 1) - 1) + 1 := by omega
  nlinarith

/-- First-moment contact data alone gives an explicit degree discount.
The bound `order ≤ value degree` is stated: it must be established from
nonzero coordinate fibers before using this in the surface pipeline. -/
theorem discriminant_discount_of_mass (P : K[X][X]) (hP : P ≠ 0) (hb : 2 ≤ P.natDegree)
    (hD : P.discr ≠ 0) (Q : K[X]) (hQ : Squarefree Q) (hdiv : Q ∣ P.discr)
    (x y : ι → K) (hx : Function.Injective x) (a S : ℕ)
    (horder : ∀ i, order P (x i) (y i) ≤ P.natDegree)
    (hmass : S ≤ ∑ i, order P (x i) (y i)) :
    Q.natDegree + 2 * a * S ≤ P.discr.natDegree + Fintype.card ι * (a * (a + 1) + 1) := by
  have hh := discriminant_discount P hP hb hD Q hQ hdiv x y hx
  simp only [discOrdQuad, horder, ite_true] at hh
  have hs := sum_le_sum (s := univ) (fun i _ => quadratic_discount (order P (x i) (y i)) a)
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
  have hm := Nat.mul_le_mul_left (2 * a) hmass
  nlinarith

#print axioms squarefree_divisor_degree
#print axioms discriminant_discount
#print axioms discriminant_discount_of_mass
end Field
end ArkLib.ProximityGap.Frontier.ReceivedLineDiscriminantDiscount
