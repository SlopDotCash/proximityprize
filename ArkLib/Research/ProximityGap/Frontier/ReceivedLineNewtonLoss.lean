/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrimeHDQuadraticDiscriminant
import ArkLib.Data.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # Multiplicative received-line order and aggregate loss

The lowest homogeneous part is encoded by substituting `Y ↦ X Y` and
then taking the trailing degree in `X`. This proves exact additivity of
local order, including content factors. The scalar variable may live in
the coefficient field, so the same theorem applies to received lines.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineNewtonLoss
open Polynomial Finset
open PrimeHDQuadraticDiscriminant

section Order
variable {A : Type*} [CommRing A]

/-- Encode total order as an ordinary trailing degree; the other variable
keeps the lowest homogeneous coefficients distinct. -/
def diagonal (P : A[X][X]) : A[X][X] :=
  Bivariate.swap (P.comp (C X * X))

lemma coeff_swap (P : A[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' generalizing i j with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Bivariate.swap_C,
      Bivariate.swap_Y, ← C_pow, mul_comm, coeff_C_mul, coeff_map, coeff_C_mul_X_pow]
    by_cases h : j = n
    · subst h; simp [coeff_X_pow]
    · simp [h, coeff_X_pow]

lemma diagonal_coeff (P : A[X][X]) (i j : ℕ) :
    ((diagonal P).coeff (i + j)).coeff j = (P.coeff j).coeff i := by
  rw [diagonal, coeff_swap, comp_C_mul_X_coeff, coeff_mul_X_pow']
  simp

lemma diagonal_mul (P Q : A[X][X]) : diagonal (P * Q) = diagonal P * diagonal Q := by
  simp [diagonal, mul_comp]

lemma diagonal_ne_zero {P : A[X][X]} (hP : P ≠ 0) : diagonal P ≠ 0 := by
  intro h
  apply hP
  ext j i
  have hh := diagonal_coeff P i j
  rw [h, coeff_zero, coeff_zero] at hh
  exact hh.symm

lemma shift_ne_zero (x y : A) {P : A[X][X]} (hP : P ≠ 0) : shiftBi x y P ≠ 0 := by
  intro h
  have hh := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_shiftBi, leadingCoeff_zero] at hh
  have hz : P.leadingCoeff = 0 := by
    have hh' := congrArg (fun f : A[X] => f.comp (X - C x)) hh
    simp only [comp_assoc, add_comp, C_comp, X_comp, zero_comp] at hh'
    rw [show C x + (X - C x : A[X]) = X by ring, comp_X] at hh'
    exact hh'
  exact (leadingCoeff_ne_zero.mpr hP) hz

/-- Exact order in the two local coordinates, for nonzero polynomials. -/
def order (P : A[X][X]) (x y : A) : ℕ := (diagonal (shiftBi x y P)).natTrailingDegree

lemma order_mul [IsDomain A] (P Q : A[X][X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x y : A) :
    order (P * Q) x y = order P x y + order Q x y := by
  have hs : shiftBi x y (P * Q) = shiftBi x y P * shiftBi x y Q := by
    simp [shiftBi, mul_comp]
  rw [order, hs, diagonal_mul, natTrailingDegree_mul
    (diagonal_ne_zero (shift_ne_zero x y hP)) (diagonal_ne_zero (shift_ne_zero x y hQ))]
  rfl

/-- The order is exactly the mixed Hasse vanishing condition. -/
lemma order_ge_iff (P : A[X][X]) (hP : P ≠ 0) (x y : A) (m : ℕ) :
    m ≤ order P x y ↔ biMultGE x y P m := by
  constructor
  · intro hm i j hij
    have hz := coeff_eq_zero_of_lt_natTrailingDegree (p := diagonal (shiftBi x y P))
      (hij.trans_le hm)
    have hh := congrArg (fun f : A[X] => f.coeff j) hz
    simpa only [diagonal_coeff, coeff_zero] using hh
  · intro hm
    by_contra hn
    have hlt : order P x y < m := by omega
    have hz : (diagonal (shiftBi x y P)).coeff (order P x y) = 0 := by
      ext j
      by_cases hj : j ≤ order P x y
      · have hh := diagonal_coeff (shiftBi x y P) (order P x y - j) j
        rw [Nat.sub_add_cancel hj] at hh
        rw [hh]
        exact hm _ _ (by omega)
      · rw [diagonal, coeff_swap, comp_C_mul_X_coeff, coeff_mul_X_pow']
        simp [show ¬ j ≤ order P x y by omega]
    exact ((mt trailingCoeff_eq_zero.mp (diagonal_ne_zero (shift_ne_zero x y hP)))) hz

private lemma shift_fiber (P : A[X][X]) (x y : A) :
    (shiftBi x y P).map (evalRingHom 0) = (P.map (evalRingHom x)).comp (C y + X) := by
  have hφ : (evalRingHom (0 : A)).comp (compRingHom (C x + X)) = evalRingHom x := by
    ext a <;> simp
  rw [shiftBi, map_comp, Polynomial.map_map, hφ]
  congr 1
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
  have hcy : (evalRingHom (0 : A)) (C y) = y := eval_C
  rw [hcy]

private lemma translated_ne_zero (P : A[X]) (hP : P ≠ 0) (y : A) :
    P.comp (C y + X) ≠ 0 := by
  rw [add_comm, ← taylor_apply]
  exact (map_ne_zero_iff (taylorEquiv y) (taylorEquiv y).injective).mpr hP

/-- A nonzero coordinate fiber prevents local order from exceeding the
value degree; this discharges the cap needed by the quadratic discount. -/
theorem order_le_value_degree (P : A[X][X]) (hP : P ≠ 0) (x y : A)
    (hfiber : P.map (evalRingHom x) ≠ 0) : order P x y ≤ P.natDegree := by
  classical
  by_contra hn
  have hm := (order_ge_iff P hP x y (P.natDegree + 1)).mp (by omega)
  have hz : (shiftBi x y P).map (evalRingHom 0) = 0 := by
    ext j
    rw [coeff_map, coeff_zero]
    change ((shiftBi x y P).coeff j).eval 0 = 0
    rw [← coeff_zero_eq_eval_zero]
    by_cases hj : j ≤ P.natDegree
    · exact hm 0 j (by omega)
    · have hj0 : (shiftBi x y P).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_shiftBi]; omega)
      rw [hj0, coeff_zero]
  exact translated_ne_zero _ hfiber y ((shift_fiber P x y).symm.trans hz)

#print axioms order_le_value_degree

end Order

section Aggregate
variable {K ι : Type*} [CommRing K] [IsDomain K] [Fintype ι]

/-- Every local order above the value degree uses the leading coefficient.
This includes scalar-only and coordinate-only factors. -/
theorem sum_order_le (P : K[X][X]) (hP : P ≠ 0)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    (∑ i, order P (x i) (y i)) ≤ Fintype.card ι * P.natDegree + P.leadingCoeff.natDegree := by
  let e := fun i => order P (x i) (y i) - P.natDegree
  have hd : ∀ i, (X - C (x i)) ^ (e i) ∣ P.leadingCoeff := fun i =>
    X_sub_C_pow_dvd_leadingCoeff_of_biMultGE _ _ P _ ((order_ge_iff P hP _ _ _).mp le_rfl)
  have hp : (∏ i, (X - C (x i)) ^ (e i)) ∣ P.leadingCoeff := by
    apply prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (hx i j hij)).pow_left.pow_right
    · intro i _; exact hd i
  have he : (∏ i, (X - C (x i)) ^ (e i)).natDegree = ∑ i, e i := by
    rw [natDegree_prod univ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero (x i)))]
    simp [natDegree_pow]
  have hh := natDegree_le_of_dvd hp (leadingCoeff_ne_zero.mpr hP)
  rw [he] at hh
  dsimp only [e] at hh
  have ht := sum_le_sum (s := univ) (fun i _ =>
    show order P (x i) (y i) ≤ P.natDegree + (order P (x i) (y i) - P.natDegree) by omega)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at ht
  omega

/-- Nonnegative aggregate loss measured against the leading coefficient. -/
def loss (P : K[X][X]) (x y : ι → K) : ℤ :=
  (Fintype.card ι : ℤ) * P.natDegree + P.leadingCoeff.natDegree - ∑ i, (order P (x i) (y i) : ℤ)

theorem loss_nonneg (P : K[X][X]) (hP : P ≠ 0)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) : 0 ≤ loss P x y := by
  have hh := sum_order_le P hP x y hx
  unfold loss
  exact_mod_cast (show 0 ≤ (Fintype.card ι * P.natDegree + P.leadingCoeff.natDegree : ℤ) -
    ∑ i, (order P (x i) (y i) : ℤ) by exact sub_nonneg.mpr (by exact_mod_cast hh))

/-- Exact multiplicativity of aggregate loss. No irreducibility or
primitivity hypothesis is needed, only nonzero factors. -/
theorem loss_mul (P Q : K[X][X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x y : ι → K) :
    loss (P * Q) x y = loss P x y + loss Q x y := by
  simp only [loss, natDegree_mul hP hQ, leadingCoeff_mul,
    natDegree_mul (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ),
    order_mul P Q hP hQ, Nat.cast_add, sum_add_distrib]
  ring

/-- Every factor inherits the aggregate loss budget of the full interpolant. -/
theorem loss_le_of_dvd (P Q : K[X][X]) (hQ : Q ≠ 0) (hd : P ∣ Q)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) : loss P x y ≤ loss Q x y := by
  obtain ⟨R,rfl⟩ := hd
  have hP := left_ne_zero_of_mul hQ
  have hR := right_ne_zero_of_mul hQ
  rw [loss_mul P R hP hR]
  exact le_add_of_nonneg_right (loss_nonneg R hR x y hx)

#print axioms order_mul
#print axioms order_ge_iff
#print axioms sum_order_le
#print axioms loss_mul
#print axioms loss_le_of_dvd
end Aggregate

section Weighted
variable {K ι : Type*} [CommRing K] [IsDomain K] [Fintype ι]

/-- The maximum coordinate exponent plus `d` times the value exponent. -/
def coordinateWeight (d : ℕ) (P : K[X][X]) : ℕ :=
  Bivariate.degreeX (P.comp (C (X ^ d) * X))

omit [IsDomain K] in
private lemma weighted_coeff (d : ℕ) (P : K[X][X]) (j : ℕ) :
    (P.comp (C (X ^ d) * X)).coeff j = P.coeff j * X ^ (d * j) := by
  rw [comp_C_mul_X_coeff, ← pow_mul]

private lemma weighted_ne_zero (d : ℕ) (P : K[X][X]) (hP : P ≠ 0) :
    P.comp (C (X ^ d) * X) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : K[X][X] => f.coeff P.natDegree) h
  rw [weighted_coeff, coeff_zero] at hh
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ X_ne_zero) hh

lemma coordinateWeight_mul (d : ℕ) (P Q : K[X][X]) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    coordinateWeight d (P * Q) = coordinateWeight d P + coordinateWeight d Q := by
  unfold coordinateWeight
  rw [mul_comp, Bivariate.degreeX_mul _ _ (weighted_ne_zero d P hP) (weighted_ne_zero d Q hQ)]

lemma leading_weight_le (d : ℕ) (P : K[X][X]) (hP : P ≠ 0) :
    P.leadingCoeff.natDegree + P.natDegree * d ≤ coordinateWeight d P := by
  have hh := Bivariate.coeff_natDegree_le_degreeX (P.comp (C (X ^ d) * X)) P.natDegree
  rw [weighted_coeff] at hh
  change (P.leadingCoeff * X ^ (d * P.natDegree)).natDegree ≤ _ at hh
  rw [natDegree_mul (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow, Nat.mul_comm d P.natDegree] at hh
  exact hh

/-- The weighted defect used by received-line multiplicity arguments.
Subtraction is in the integers, so no factorwise truncation is hidden. -/
def weightedLoss (d : ℕ) (P : K[X][X]) (x y : ι → K) : ℤ :=
  ((Fintype.card ι : ℤ) - d) * P.natDegree + coordinateWeight d P -
    ∑ i, (order P (x i) (y i) : ℤ)

theorem weightedLoss_nonneg (d : ℕ) (P : K[X][X]) (hP : P ≠ 0)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) : 0 ≤ weightedLoss d P x y := by
  have h1 := loss_nonneg P hP x y hx
  have h2 : (P.leadingCoeff.natDegree : ℤ) + P.natDegree * d ≤ coordinateWeight d P := by
    exact_mod_cast leading_weight_le d P hP
  unfold loss weightedLoss at *
  nlinarith

theorem weightedLoss_mul (d : ℕ) (P Q : K[X][X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (x y : ι → K) :
    weightedLoss d (P * Q) x y = weightedLoss d P x y + weightedLoss d Q x y := by
  simp only [weightedLoss, coordinateWeight_mul d P Q hP hQ, natDegree_mul hP hQ,
    order_mul P Q hP hQ, Nat.cast_add, sum_add_distrib]
  ring

theorem weightedLoss_le_of_dvd (d : ℕ) (P Q : K[X][X]) (hQ : Q ≠ 0) (hd : P ∣ Q)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) : weightedLoss d P x y
        ≤ weightedLoss d Q x y := by
  obtain ⟨R,rfl⟩ := hd
  have hP := left_ne_zero_of_mul hQ
  have hR := right_ne_zero_of_mul hQ
  rw [weightedLoss_mul d P R hP hR]
  exact le_add_of_nonneg_right (weightedLoss_nonneg d R hR x y hx)

/-- An interpolation budget transfers to every nonzero factor, including
repeated factors and factors of value degree zero. -/
theorem factor_order_budget (d v W R : ℕ) (P Q : K[X][X]) (hQ : Q ≠ 0) (hd : P ∣ Q)
    (x y : ι → K) (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) (hdn : d ≤ Fintype.card ι)
    (hv : Q.natDegree ≤ v) (hw : coordinateWeight d Q ≤ W)
    (hr : R ≤ ∑ i, order Q (x i) (y i)) :
    ((Fintype.card ι : ℤ) - d) * P.natDegree + coordinateWeight d P -
      (((Fintype.card ι : ℤ) - d) * v + W - R) ≤ ∑ i, (order P (x i) (y i) : ℤ) := by
  have h := weightedLoss_le_of_dvd d P Q hQ hd x y hx
  have hv' : (Q.natDegree : ℤ) ≤ v := by exact_mod_cast hv
  have hw' : (coordinateWeight d Q : ℤ) ≤ W := by exact_mod_cast hw
  have hr' : (R : ℤ) ≤ ∑ i, (order Q (x i) (y i) : ℤ) := by exact_mod_cast hr
  have hn' : (d : ℤ) ≤ Fintype.card ι := by exact_mod_cast hdn
  unfold weightedLoss at h
  nlinarith

#print axioms weightedLoss_nonneg
#print axioms weightedLoss_mul
#print axioms factor_order_budget
end Weighted

end ArkLib.ProximityGap.Frontier.ReceivedLineNewtonLoss
