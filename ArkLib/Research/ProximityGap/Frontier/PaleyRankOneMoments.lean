/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Rank-one moment equations with one residual degree

The two orientations use c = 1 + 1/r = -mn - 1 in the prime field.
These identities clear the denominators in the third-order equation.
The moment determinant argument allows arbitrary finite index sets.
-/

namespace ProximityGap.PaleyRankOneMoments

open Matrix

variable {F : Type*} [CommRing F]

/-- Quadratic size factor. -/
abbrev L (m : F) := m * (m + 1)

/-- First numerator parameter in the rising factorial. -/
abbrev c (m n : F) := -m * n - 1

/-- Cleared coefficient of the mixed derivative. -/
abbrev B (m n : F) :=
  12 * L m * (c m n + 1) - 6 * (m - 1) * c m n * (m + 2)

/-- At a target the two Taylor equations imply the third-order equation.
Here y,w are P'/P, P''/P, and f,g are Q''/Q', Q'''/Q'. -/
theorem target (m n y w f g : F)
    (first : L m*f + 2*c m n*y = 0)
    (second : 4*L m*(m+2)*g + 3*L m*(m-1)*(m+2)*f^2 -
      24*c m n*(c m n+1)*y^2 + 12*c m n*(c m n+1)*w = 0) :
    4*L m*(m+2)*g + B m n*y*f + 12*c m n*(c m n+1)*w = 0 := by
  calc
    _ = 4*L m*(m+2)*g + 3*L m*(m-1)*(m+2)*f^2 -
          24*c m n*(c m n+1)*y^2 + 12*c m n*(c m n+1)*w +
          (-3*(m-1)*(m+2)*f + 12*(c m n+1)*y)*(L m*f + 2*c m n*y) := by
            unfold B
            ring
    _ = 0 := by rw [first, second, mul_zero, add_zero]

/-- At a source root the reversed comparison includes a linear residual.
Here t is the reciprocal label and the differentiated equation is also used. -/
theorem source (m n q s f g t : F)
    (first : L n*f + 2*c m n*q + 2*(n+1)*t = 0)
    (second : 4*L n*(n+2)*g + 3*L n*(n-1)*(n+2)*f^2 + 12*L n*(n+2)*t*f -
      24*c m n*(c m n+1)*q^2 + 12*c m n*(c m n+1)*s = 0)
    (diff : (L m+2*c m n)*s + (L n+2*c m n)*f*q + L n*g +
      2*(n+1)*t*(f+q) - 2*(n+1)*t^2 = 0) :
    B m n*s + 12*c m n*(c m n+1)*f*q - 2*L n*(3*m*n+2*n+1)*g -
      12*(m+1)*L n*(t*f-t^2) = 0 := by
  calc
    _ = 3*(f*n^2 + f*n - 2*f + 4*m*n*q + 2*n*t + 2*t)*
          (L n*f + 2*c m n*q + 2*(n+1)*t) -
        (4*L n*(n+2)*g + 3*L n*(n-1)*(n+2)*f^2 + 12*L n*(n+2)*t*f -
          24*c m n*(c m n+1)*q^2 + 12*c m n*(c m n+1)*s) -
        6*(m*n-1)*((L m+2*c m n)*s + (L n+2*c m n)*f*q + L n*g +
          2*(n+1)*t*(f+q) - 2*(n+1)*t^2) := by
            unfold B L c
            ring
    _ = 0 := by rw [first, second, diff, mul_zero, mul_zero, sub_zero, sub_zero]

/-- Sum the local homogeneous equations, allowing some coordinates to
have prescribed sums. A coordinate normalized to one forces singularity. -/
theorem moment_det {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) (S : Finset κ) (v : κ → ι → F) (w : ι → F)
    (i : ι) (hone : w i + ∑ a ∈ S, v a i = 1)
    (h : ∀ j, (A *ᵥ w) j + ∑ a ∈ S, (A *ᵥ v a) j = 0) : A.det = 0 := by
  classical
  have hz : A *ᵥ (w + ∑ a ∈ S, v a) = 0 := by
    rw [mulVec_add, mulVec_sum]
    ext j
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] using h j
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i := i)
  simp only [Pi.add_apply, Finset.sum_apply, hone, one_mem]

/-- Every eligible prime for a higher character order lies above 41. -/
theorem prime_floor (p r m n : ℕ) (hp : p.Prime) (hr : 3 ≤ r)
    (hm : 3 ≤ m) (hmn : m ≤ n) (he : p = r * (m*n+2) + 1) : 41 < p := by
  by_contra h
  have hq := Nat.mul_le_mul_right (m*n+2) hr
  have hn := Nat.mul_le_mul_right n hm
  have hn3 : n = 3 := by omega
  have hm3 : m = 3 := by omega
  rw [hn3, hm3] at he
  have hp34 : p = 34 := by omega
  rw [hp34] at hp
  exact (by decide : ¬Nat.Prime 34) hp

/-- Arithmetic end of the resultant test. The two candidate integers are
computed independently in the accompanying exact polynomial probe. -/
theorem eliminate (p r m n : ℕ) (hp : p.Prime) (hr : 3 ≤ r)
    (hm : 3 ≤ m) (hmn : m ≤ n) (he : p = r * (m*n+2) + 1)
    (hg : p ∣ 2^1293*3^209*5^34*7^4*11^3*13^4*19^7*31^2*41 ∨
      p ∣ 2^164*3^40*5*13^2*19*23*29*37*41) : False := by
  have h := prime_floor p r m n hp hr hm hmn he
  have small : ∀ a : ℕ, 0 < a → a ≤ 41 → ¬ p ∣ a := by
    intro a ha ha' hd
    exact (not_le_of_gt h) ((Nat.le_of_dvd ha hd).trans ha')
  have power : ∀ a k : ℕ, 0 < a → a ≤ 41 → ¬ p ∣ a^k := by
    intro a k ha ha' hd
    exact small a ha ha' (hp.dvd_of_dvd_pow hd)
  simp only [hp.dvd_mul] at hg
  rcases hg with hg | hg <;>
    rcases hg with ((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) <;>
    first
    | exact power _ _ (by decide) (by decide) h1
    | exact small _ (by decide) (by decide) h1

#print axioms prime_floor
#print axioms eliminate
#print axioms target
#print axioms source
#print axioms moment_det

end ProximityGap.PaleyRankOneMoments
