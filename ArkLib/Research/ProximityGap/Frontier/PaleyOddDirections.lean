/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A gap obstruction for the reversed direction polynomial

If a power agrees with a polynomial of degree at most m through D coefficients,
the logarithmic derivative can force a multiplicity at any specified simple root.
For a half-odd power in prime characteristic the required multiplicity is too large.
-/

namespace ProximityGap.PaleyOddDirections

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem mul_derivative_pow (A : (ZMod p)[X]) (k : ℕ) :
    A * derivative (A ^ k) = C (k : ZMod p) * derivative A * A ^ k := by
  cases k with
  | zero => simp
  | succ n => rw [derivative_pow_succ, Nat.cast_succ, pow_succ]; ring

/-- At a simple root of A, a logarithmic derivative identity determines the
multiplicity of the root of R modulo p. -/
theorem order_residue (A R B : (ZMod p)[X]) (u : ZMod p) (k : ℕ)
    (hA : A = (X - C u) * B) (hB : B.eval u ≠ 0) (hr : R ≠ 0)
    (hid : A * derivative R = C (k : ZMod p) * derivative A * R) :
    (R.rootMultiplicity u : ZMod p) = (k : ZMod p) := by
  obtain ⟨T, hT, hnd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hr u
  have ht : T.eval u ≠ 0 := fun he => hnd (dvd_iff_isRoot.mpr he)
  let n := R.rootMultiplicity u
  change R = (X - C u) ^ n * T at hT
  have hne : (X - C u : (ZMod p)[X]) ^ n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero u)
  have hc :
      C (n : ZMod p) * derivative (X - C u) * B * T + (X - C u) * B * derivative T =
        C (k : ZMod p) * derivative A * T := by
    apply mul_left_cancel₀ hne
    rw [hT, derivative_mul] at hid
    calc
      _ = B * ((X - C u) * derivative ((X - C u) ^ n)) * T +
          (X - C u) * B * (X - C u) ^ n * derivative T := by
            rw [mul_derivative_pow]; ring
      _ = A * (derivative ((X - C u) ^ n) * T + (X - C u) ^ n * derivative T) := by
            rw [hA]; ring
      _ = _ := by rw [hid]; ring
  have he := congrArg (fun f : (ZMod p)[X] => f.eval u) hc
  rw [hA] at he
  simpa [derivative_mul, hB, ht] using he

/-- The differential obstruction after the vanishing coefficients have been
interpolated over the set of good directions. -/
theorem gap (A R B : (ZMod p)[X]) (u : ZMod p) (k D m s : ℕ)
    (hA : A = (X - C u) * B) (hB : B.eval u ≠ 0) (hr : R ≠ 0)
    (ha : A.natDegree < s) (hm : R.natDegree ≤ m) (hs : 2 ≤ s)
    (hjet : X ^ D ∣ R - A ^ k) (hsmall : m < k % p) :
    D < s + m := by
  by_contra! h
  let L := A * derivative R - C (k : ZMod p) * derivative A * R
  have hdiv : X ^ (D - 1) ∣ L := by
    have h₁ := (pow_sub_one_dvd_derivative_of_pow_dvd hjet).mul_left A
    have h₂ := ((pow_dvd_pow X (show D - 1 ≤ D by omega)).trans hjet).mul_left
      (C (k : ZMod p) * derivative A)
    rw [map_sub] at h₁
    convert h₁.sub h₂ using 1
    unfold L
    linear_combination mul_derivative_pow A k
  have hdeg : L.natDegree < D - 1 := by
    unfold L
    apply lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · by_cases hzero : R.natDegree = 0
      · rw [derivative_of_natDegree_zero hzero, mul_zero, natDegree_zero]; omega
      exact lt_of_le_of_lt natDegree_mul_le (by have := natDegree_derivative_le R; omega)
    · have h₁ := natDegree_derivative_le A
      have h₂ := natDegree_C_mul_le (k : ZMod p) (derivative A)
      exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hz : L = 0 := eq_zero_of_dvd_of_natDegree_lt hdiv (by rwa [natDegree_X_pow])
  have he := order_residue A R B u k hA hB hr (sub_eq_zero.mp hz)
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast] at hh
  have hle := natDegree_le_of_dvd (R.pow_rootMultiplicity_dvd u) hr
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
  exact (not_lt_of_ge ((Nat.mod_le _ p).trans (hle.trans hm))) (hh.symm ▸ hsmall)

/-- The odd square-grid specialization. The input exponent is exactly what
raising the reversed direction polynomial to (p+1)/2 gives at slope zero. -/
theorem odd_grid (hp : p ≠ 2) (A R B : (ZMod p)[X]) (u : ZMod p) (m s : ℕ)
    (hA : A = (X - C u) * B) (hB : B.eval u ≠ 0) (hr : R ≠ 0)
    (ha : A.natDegree < s) (hm : R.natDegree ≤ m) (hs : 2 ≤ s)
    (hs' : s < p) (ho : Odd s) (hsize : s ^ 2 = p + 2 * m)
    (hjet : X ^ (p / 2) ∣ R - A ^ (s * (p / 2 + 1))) :
    2 * p + 2 ≤ (s + 1) ^ 2 := by
  obtain ⟨j, hj⟩ := ho
  obtain ⟨i, hi⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  by_contra! hn
  have hh : s ^ 2 + 2 * s + 1 = (s + 1) ^ 2 := by ring
  have hmod : (s * (p / 2 + 1)) % p = j + (p / 2 + 1) := by
    have he : s * (p / 2 + 1) = j + (p / 2 + 1) + j * p := by
      rw [hj, show p / 2 = i by omega, hi]
      ring
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have ht := gap A R B u (s * (p / 2 + 1)) (p / 2) m s hA hB hr ha hm hs hjet (by omega)
  omega

/-- Interpolate the missing coefficients of the reversed product. The family G
lists coefficient polynomials in the slope. The pointwise quotients Q can
depend arbitrarily on the slope. -/
theorem interpolate (T : Finset (ZMod p)) (G : ℕ → (ZMod p)[X])
    (F : (ZMod p)[X]) (m : ℕ) (hF : F.coeff 0 = 1)
    (hdeg : ∀ i < T.card, (G i).natDegree ≤ i)
    (haxis : ∀ i < T.card, (G i).eval 0 = F.coeff i)
    (hproj : ∀ t ∈ T, ∃ Q : (ZMod p)[X], Q.natDegree ≤ m ∧
      ∀ i < T.card, (G i).eval t = Q.coeff i) :
    ∃ R : (ZMod p)[X], R ≠ 0 ∧ R.natDegree ≤ m ∧ X ^ T.card ∣ R - F := by
  classical
  let R : (ZMod p)[X] := ∑ i ∈ Finset.range (m + 1), monomial i (F.coeff i)
  have hc (i : ℕ) : R.coeff i = if i < m + 1 then F.coeff i else 0 := by
    simp [R, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨R, ?_, natDegree_le_iff_coeff_eq_zero.mpr ?_, X_pow_dvd_iff.mpr ?_⟩
  · intro hz
    have hu := hc 0
    simp [hz, hF] at hu
  · intro i hi
    rw [hc, ite_eq_right (by omega)]
  · intro i hi
    rw [coeff_sub, hc]
    split_ifs with h
    · exact sub_self _
    have hz : G i = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T _ ((hdeg i hi).trans_lt hi)
      intro t ht
      obtain ⟨Q, hQ, he⟩ := hproj t ht
      rw [he i hi, coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← haxis i hi, hz, eval_zero, sub_zero]

/-- An odd grid with the indicated coefficient family meets the binary bound.
The input now concerns the separate slopes, with no gap assumption at zero. -/
theorem grid_of_projections (hp : p ≠ 2) (A B : (ZMod p)[X]) (u : ZMod p) (m s : ℕ)
    (hA : A = (X - C u) * B) (hB : B.eval u ≠ 0) (hunit : A.coeff 0 = 1)
    (ha : A.natDegree < s) (hs : 2 ≤ s) (hs' : s < p)
    (ho : Odd s) (hsize : s ^ 2 = p + 2 * m)
    (T : Finset (ZMod p)) (hT : T.card = p / 2) (G : ℕ → (ZMod p)[X])
    (hdeg : ∀ i < T.card, (G i).natDegree ≤ i)
    (haxis : ∀ i < T.card, (G i).eval 0 = (A ^ (s * (p / 2 + 1))).coeff i)
    (hproj : ∀ t ∈ T, ∃ Q : (ZMod p)[X], Q.natDegree ≤ m ∧
      ∀ i < T.card, (G i).eval t = Q.coeff i) :
    2 * p + 2 ≤ (s + 1) ^ 2 := by
  have hF : (A ^ (s * (p / 2 + 1))).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hunit, one_pow]
  obtain ⟨R, hr, hm, hjet⟩ := interpolate T G _ m hF hdeg haxis hproj
  rw [hT] at hjet
  exact odd_grid hp A R B u m s hA hB hr ha hm hs hs' ho hsize hjet

#print axioms interpolate
#print axioms grid_of_projections
#print axioms order_residue
#print axioms gap
#print axioms odd_grid

end ProximityGap.PaleyOddDirections
