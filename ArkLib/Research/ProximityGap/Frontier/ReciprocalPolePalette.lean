/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin

/-!
# Reciprocal values at the pole of a quotient centre

These identities justify serving locator families by a reciprocal-sum label at
an exceptional fibre. The production census is a separate exact computation;
these statements make no assertion about that census or the unrestricted threshold.
-/
namespace ProximityGap.ReciprocalPolePalette

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Differentiating the quotient identity recovers its value at a simple pole.
The equation itself remains valid without a simplicity assumption. -/
theorem quotient_at_pole (R L D Q : F[X]) (a : F)
    (h : R - L = D * Q) (ha : D.eval a = 0) :
    R.derivative.eval a - L.derivative.eval a = D.derivative.eval a * Q.eval a := by
  have hh := congrArg (fun P : F[X] => P.derivative.eval a) h
  simpa only [derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul,
    ha, zero_mul, add_zero] using hh

/-- For the cubic denominator, the pole label is the locator derivative. -/
theorem cubic_pole (R L Q : F[X])
    (h : R - L = (X * (X ^ 3 - 1)) * Q) :
    (3 : F) * Q.eval 1 = R.derivative.eval 1 - L.derivative.eval 1 := by
  have hh := quotient_at_pole R L (X * (X ^ 3 - 1)) Q 1 h (by simp)
  simpa [show (2 : F) + 1 = 3 by norm_num] using hh.symm

/-- One reciprocal is an affine function of the Cayley value. -/
theorem reciprocal_cayley (z : F) (hz : 1 - z ≠ 0) :
    2 / (1 - z) = 1 + (1 + z) / (1 - z) := by
  field_simp
  ring

/-- A paired reciprocal sum is constant. -/
theorem inverse_pair (z : F) (hz : z ≠ 0) (h1 : 1 - z ≠ 0) :
    1 / (1 - z) + 1 / (1 - z⁻¹) = 1 := by
  have hi : 1 - z⁻¹ ≠ 0 := by
    intro he
    have hinv : z⁻¹ = 1 := (sub_eq_zero.mp he).symm
    have hz1 : z = 1 := by simpa using congrArg Inv.inv hinv
    exact h1 (by rw [hz1]; ring)
  have he : 1 / (1 - z⁻¹) = -z / (1 - z) := by
    apply (div_eq_div_iff hi h1).mpr
    field_simp
    ring
  rw [he, ← add_div]
  simpa only [sub_eq_add_neg] using div_self h1

/-- An affine combination of opposite Cayley values uses only the difference
of the two selection indicators. -/
theorem paired_label (a b c : F) :
    a * (1 + c) + b * (1 - c) = (a + b) + (a - b) * c := by ring

/-- The logarithmic derivative formula for a simple locator, evaluated away
from its support. This is a polynomial identity, over any field. -/
theorem locator_derivative (T : Finset F) (a : F) (ha : a ∉ T) :
    (∏ z ∈ T, (X - C z)).derivative.eval a =
      (∏ z ∈ T, (a - z)) * ∑ z ∈ T, 1 / (a - z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have haz : a - z ≠ 0 := sub_ne_zero.mpr (fun h => ha (by simp [h]))
    have hat : a ∉ T := fun h => ha (mem_insert_of_mem h)
    simp only [prod_insert hz, derivative_mul, eval_add, eval_mul,
      derivative_X_sub_C, one_mul, eval_sub, eval_X, eval_C,
      sum_insert hz]
    rw [ih hat]
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    field_simp

/-- The reciprocal palette formula, without division by two. This version
also makes sense in characteristic two. -/
theorem locator_cayley (T : Finset F) (h1 : (1 : F) ∉ T) :
    2 * (∏ z ∈ T, (X - C z)).derivative.eval 1 =
      (∏ z ∈ T, (1 - z)) *
        ((T.card : F) + ∑ z ∈ T, (1 + z) / (1 - z)) := by
  classical
  rw [locator_derivative T 1 h1]
  have hs : 2 * (∑ z ∈ T, 1 / (1 - z)) =
      (T.card : F) + ∑ z ∈ T, (1 + z) / (1 - z) := by
    rw [mul_sum]
    calc
      ∑ z ∈ T, 2 * (1 / (1 - z)) =
          ∑ z ∈ T, (1 + (1 + z) / (1 - z)) := by
        apply sum_congr rfl
        intro z hz
        simpa only [mul_one_div] using reciprocal_cayley z
          (sub_ne_zero.mpr (fun he => h1 (he ▸ hz)))
      _ = _ := by simp [sum_add_distrib]
  calc
    2 * ((∏ z ∈ T, (1 - z)) * ∑ z ∈ T, 1 / (1 - z)) =
        (∏ z ∈ T, (1 - z)) * (2 * ∑ z ∈ T, 1 / (1 - z)) := by ring
    _ = _ := by rw [hs]

/-- Equal derivative labels give equal quotient values at a simple pole.
No distinctness of labels across different classes is necessary. -/
theorem equal_pole_values (R L M D Q P : F[X]) (a : F)
    (hQ : R - L = D * Q) (hP : R - M = D * P)
    (ha : D.eval a = 0) (hd : D.derivative.eval a ≠ 0)
    (hLM : L.derivative.eval a = M.derivative.eval a) :
    Q.eval a = P.eval a := by
  apply mul_left_cancel₀ hd
  rw [← quotient_at_pole R L D Q a hQ ha,
    ← quotient_at_pole R M D P a hP ha, hLM]

/-- Equal values label quotient values at an ordinary reserved fibre. -/
theorem equal_ordinary_values (R L M D Q P : F[X]) (a : F)
    (hQ : R - L = D * Q) (hP : R - M = D * P)
    (ha : D.eval a ≠ 0) (hLM : L.eval a = M.eval a) :
    Q.eval a = P.eval a := by
  apply mul_left_cancel₀ ha
  have hq := congrArg (fun A : F[X] => A.eval a) hQ
  have hp := congrArg (fun A : F[X] => A.eval a) hP
  simp only [eval_sub, eval_mul] at hq hp
  exact hq.symm.trans (hLM ▸ hp)

/-- Distinct locators produce distinct quotient polynomials. -/
theorem quotient_injective (R D : F[X]) {I : Type*} (L Q : I → F[X])
    (h : ∀ i, R - L i = D * Q i) (hinj : Function.Injective L) :
    Function.Injective Q := by
  intro i j he
  apply hinj
  apply sub_right_injective (b := R)
  change R - L i = R - L j
  rw [h i, h j, he]

/-- Two reserved fibres can each serve all their classes with `gain` disjoint
sites. The capacities are measured after the common zeros are removed. -/
theorem two_allocations {A B U V : Type*}
    [Fintype A] [Fintype B] [Fintype U] [Fintype V] (gain : ℕ)
    (ha : Fintype.card A * gain ≤ Fintype.card U)
    (hb : Fintype.card B * gain ≤ Fintype.card V) :
    Nonempty (A × Fin gain ↪ U) ∧ Nonempty (B × Fin gain ↪ V) := by
  constructor <;> apply Function.Embedding.nonempty_of_card_le
  · simpa only [Fintype.card_prod, Fintype.card_fin] using ha
  · simpa only [Fintype.card_prod, Fintype.card_fin] using hb

/-- Integer inversion of the four character sums. No approximate complex
arithmetic or division is needed to recover the phase populations. -/
theorem four_phase_inversion (a b c d : ℤ) :
    let total := a + b + c + d
    let re := a - c
    let im := b - d
    let parity := a - b + c - d
    total + parity + 2 * re = 4 * a ∧
    total - parity + 2 * im = 4 * b ∧
    total + parity - 2 * re = 4 * c ∧
    total - parity - 2 * im = 4 * d := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Convolution with both phase indices negated is conjugate multiplication
of the first character, and multiplication of the parity character. -/
theorem four_phase_conjugate (a b c d e f g h : ℤ) :
    let n0 := a*e + b*h + c*g + d*f
    let n1 := a*h + b*g + c*f + d*e
    let n2 := a*g + b*f + c*e + d*h
    let n3 := a*f + b*e + c*h + d*g
    n0 - n2 = (a-c)*(e-g) - (b-d)*(f-h) ∧
    n1 - n3 = -((a-c)*(f-h) + (b-d)*(e-g)) ∧
    n0 - n1 + n2 - n3 = (a-b+c-d)*(e-f+g-h) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Arithmetic only: the exact census in the companion verifier supplies the
counts. This statement does not assert an RS list or a threshold. -/
theorem first_eighth_arithmetic :
    6273 * 26 = (163098 : ℕ) ∧
    155046 * 26 = (4031196 : ℕ) ∧
    4031196 ≤ (2^22 - 163098 + 1 : ℕ) ∧
    (2^22 - 163098) + (163098 - 1) = (2^22 - 1 : ℕ) ∧
    31 * 2^22 + (2^22 - 1) < (2^27 : ℕ) ∧
    36 * 2^22 + (2^22 - 1) + 26 + 918552551 = (2^30 : ℕ) ∧
    1027213354 + 47592000 = (1074805354 : ℕ) ∧
    1074805354 > (365375409332725729550921208179070755120141565953 / 2^128 : ℕ) := by
  norm_num

#print axioms quotient_at_pole
#print axioms cubic_pole
#print axioms reciprocal_cayley
#print axioms inverse_pair
#print axioms paired_label
#print axioms locator_derivative
#print axioms locator_cayley
#print axioms equal_pole_values
#print axioms equal_ordinary_values
#print axioms quotient_injective
#print axioms two_allocations
#print axioms first_eighth_arithmetic
#print axioms four_phase_inversion
#print axioms four_phase_conjugate

end ProximityGap.ReciprocalPolePalette
