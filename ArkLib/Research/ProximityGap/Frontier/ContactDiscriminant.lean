/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced discriminant charges for contact interpolation

The equations are valid in any commutative ring. The order and degree reductions
below take the local intersection, root-count and resultant bounds as hypotheses.
See `contact-discriminant.md` for their geometric interpretation.
-/

set_option autoImplicit false
namespace ProximityGap.ContactDiscriminant

variable {R : Type*} [CommRing R]

/-- The radial coefficients bound the ordinary order of the discriminant. -/
theorem radial (A B T u S : R) :
    u ^ 2 * (B ^ 2 - 4 * A * T) =
      (u * B + 2 * S * T) ^ 2 - 4 * T * (u ^ 2 * A + u * S * B + S ^ 2 * T) := by
  ring

/-- On a solution the discriminant is a square, even after substitution. -/
theorem square {A B T V : R} (h : A + B * V + T * V ^ 2 = 0) :
    B ^ 2 - 4 * A * T = (B + 2 * T * V) ^ 2 := by
  calc
    _ = (B + 2 * T * V) ^ 2 - 4 * T * (A + B * V + T * V ^ 2) := by ring
    _ = _ := by rw [h, mul_zero, sub_zero]

/-- The square relation on the shared piece comes from cancelling exactly
two copies of the piece from the discriminant. -/
theorem cancelPair [IsDomain R] {P A B₁ T₁ Z : R} (hp : P ≠ 0)
    (h : (P * B₁) ^ 2 - 4 * A * (P ^ 2 * T₁) = P ^ 3 * Z) :
    B₁ ^ 2 = 4 * A * T₁ + P * Z := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  calc
    _ = 4 * A * (P ^ 2 * T₁) + ((P * B₁) ^ 2 - 4 * A * (P ^ 2 * T₁)) := by ring
    _ = _ := by rw [h]; ring

/-- At a smooth transverse branch the restriction of the other piece has
order one. An even radial lower bound improves by one. -/
theorem oddBranch {a b o : ℕ} (h : 2 * b = a + 1)
    (ho : o % 2 = 0) (ha : o ≤ a) : o + 1 ≤ a := by
  omega

variable {ι : Type*} {s : Finset ι} {l o r I : ι → ℕ}

/-- Charge the product of the two ordinary orders to the resultant of the
shared piece with the residual discriminant. Here `k` counts the extra copies
after the first two, and `r` is the residual order. -/
theorem resultant {k budget : ℕ}
    (hord : ∀ i ∈ s, 2 * (o i - 1) ≤ (2 + k) * l i + r i)
    (hloc : ∀ i ∈ s, l i * r i ≤ I i) (hdeg : ∑ i ∈ s, I i ≤ budget) :
    ∑ i ∈ s, l i * (2 * (o i - 1) - (2 + k) * l i) ≤ budget := by
  refine le_trans (Finset.sum_le_sum ?_) hdeg
  intro i hi
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr
    (by rw [Nat.add_comm]; exact hord i hi))) (hloc i hi)

/-- A single section can remove two copies per unit of `j` in the
discriminant. In particular `j = 2` only requires divisibility of the
discriminant by the fourth power, regardless of the order of the linear
coefficient. Here `r` is the order after restriction to the section. -/
theorem sectionCharge {j degree weight : ℕ}
    (hord : ∀ i ∈ s, 2 * (o i - 1) ≤ (2 * j) * l i + r i)
    (hdeg : (∑ i ∈ s, r i) + (2 * j) * weight ≤ 2 * degree) :
    (∑ i ∈ s, (o i - 1 - j * l i)) + j * weight ≤ degree := by
  have h : 2 * (∑ i ∈ s, (o i - 1 - j * l i)) ≤ ∑ i ∈ s, r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hi
    have h₁ := hord i hi
    rw [mul_assoc] at h₁
    omega
  rw [mul_assoc] at hdeg
  omega

/-- Only two radial orders are possible on a saturated point of a split
equation with two simple vertical directions. An order-zero leading coefficient
forces order zero on its equation. -/
theorem saturatedSplit {l₁ l₂ o₁ o₂ : ℕ}
    (hl : l₁ + l₂ = 2) (ho : o₁ + o₂ = 4)
    (h₁ : o₁ ≤ l₁ + 1) (h₂ : o₂ ≤ l₂ + 1)
    (z₁ : l₁ = 0 → o₁ = 0) (z₂ : l₂ = 0 → o₂ = 0) :
    o₁ = 2 ∧ o₂ = 2 := by
  omega

/-- On a marked set, the order on the other component must be two except
where a positive defect is charged. The opposite pullback has bounded degree. -/
theorem oppositeDefect {o₂ defect : ι → ℕ} {degree : ℕ}
    (hsat : ∀ i ∈ s, defect i = 0 → o₂ i = 2)
    (hdeg : ∑ i ∈ s, o₂ i ≤ degree) :
    2 * s.card ≤ degree + 2 * ∑ i ∈ s, defect i := by
  calc
    _ = ∑ _i ∈ s, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ s, (o₂ i + 2 * defect i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hsat i hi
      omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      omega

#print axioms saturatedSplit
#print axioms oppositeDefect
#print axioms radial
#print axioms square
#print axioms cancelPair
#print axioms oddBranch
#print axioms resultant
#print axioms sectionCharge

end ProximityGap.ContactDiscriminant
