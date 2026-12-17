/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ContactCoefficient
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Using a full-degree coefficient in the signed comparison

The exceptional sites are roots of a single nonzero coefficient. Each
can cost no more than the excess allowance. The contact test is local
and the grid need only be injective. The records themselves are checked
separately from the interpolation and rank arguments.
-/
set_option autoImplicit false
namespace ProximityGap.ListTopCoefficient
open Finset Polynomial

/-- No weight-eleven monomial at degree at most 25 realizes grade 96. -/
theorem no_grade96 {t x : ℕ} (td : t ≤ 25) (xw : x ≤ 11) :
    3*t + 2*x ≠ 96 := by omega

/-- At weight twelve the maximizing monomial of grade 95 must have full
degree and positive-slot length 10. -/
theorem grade95 {t x : ℕ} (td : t ≤ 25) (xw : x ≤ 12) (grade : 3*t + 2*x = 95) :
    t = 25 ∧ x = 10 := by omega

theorem grade94 {t x : ℕ} (td : t ≤ 25) (xw : x ≤ 12) (grade : 3*t + 2*x = 94) :
    t = 24 ∧ x = 11 := by omega

/-- With degree at most 22 and weight at most eight, reaching grade
52 requires precisely 14 ordinary and eight first derivative slots.
Here d₁ counts first derivative slots and h counts all higher slots. -/
theorem only_grade52 {t d₁ h : ℕ} (td : t ≤ 22) (w : d₁ + 2*h ≤ 8)
    (grade : 2*t + (d₁+h) = 52) :
    t = 22 ∧ d₁ = 8 ∧ h = 0 := by omega

/-- If the coefficient of the pure eighth power of the first derivative
has thirteen retained simple roots and any omitted degree is at least
two, then no support monomial can attain grade 52. -/
theorem reserved_upper {deg t d₁ h : ℕ} (total : 8 + deg ≤ 22)
    (omitted : deg = 13 ∨ 13 + 2 ≤ deg)
    (td : t ≤ 22) (w : d₁ + 2*h ≤ 8)
    (coeff : d₁ = 8 → h = 0 → t ≤ 8 + deg) :
    2*t + (d₁+h) ≤ 51 := by
  by_contra! bad
  obtain ⟨_, hd, hh⟩ := only_grade52 td w (by omega)
  have := coeff hd hh
  omega

variable {I F : Type*} [Field F]

/-- At a site outside the coefficient zeros the triangular chart
forces the unshifted bound. The hypothesis on the constant term is
a specialization identity in the local polynomial variable. -/
theorem ordinary_contact {r m : ℕ} (a : F) (P L : F[X])
    (f : F[X][X]) (nonzero : P.eval a ≠ 0) (unit : L.eval 0 ≠ 0)
    (constant : (f.eval 0).eval 0 = P.eval a)
    (contact : C ((X : F[X]) ^ m) ∣ (X ^ r * f).comp
      (C ((X : F[X]) ^ 5) * X + C ((X : F[X]) * L))) :
    m ≤ r := by
  have nd (R : F[X]) (h : R.eval 0 ≠ 0) : ¬ X ∣ R := by
    rintro ⟨q, hq⟩
    apply h
    simp [hq]
  have hp : Prime (X : F[X]) := by simpa using prime_X_sub_C (0 : F)
  have hz : ¬ (X : F[X]) ^ (0 + 1) ∣ f.eval 0 := by
    rw [pow_one]
    exact nd _ (constant ▸ nonzero)
  exact ContactCoefficient.contact hp (nd L unit) f 4 0 r m hz contact

/-- A debit can exceed b only at the roots of a single polynomial.
The coefficient excess, not the list size, pays for all these roots. -/
theorem coefficient_debit [Fintype I] (grid : I ↪ F)
    (P : F[X]) (nz : P ≠ 0) {e : ℕ} (height : P.natDegree ≤ e)
    (cost : I → ℤ) {b p s L : ℤ} (pp : 0 ≤ p) (ps : p ≤ s)
    (ordinary : ∀ i, P.eval (grid i) ≠ 0 → cost i ≤ b)
    (any : ∀ i, cost i ≤ b+p)
    (room : Fintype.card I * b < L) :
    ∑ i, cost i < L + s*e := by
  classical
  let Z := univ.filter fun i => P.eval (grid i) = 0
  have count : Z.card ≤ e := by
    rw [← card_map (f := grid)]
    refine le_trans (card_le_degree_of_subset_roots (p := P) ?_) height
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
    exact (mem_roots nz).mpr (mem_filter.mp hi).2
  have localCost (i : I) (_ : i ∈ (univ : Finset I)) :
      cost i ≤ b + if P.eval (grid i) = 0 then p else 0 := by
    split
    · exact any i
    · rw [add_zero]
      exact ordinary i (by assumption)
  have total := sum_le_sum localCost
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_comm _ p] at total
  exact total.trans_lt (add_lt_add_of_lt_of_le room
    (mul_le_mul ps (Nat.cast_le.mpr count) (by exact Nat.cast_nonneg _) (pp.trans ps)))

#print axioms coefficient_debit
#print axioms ordinary_contact
#print axioms reserved_upper
end ProximityGap.ListTopCoefficient
