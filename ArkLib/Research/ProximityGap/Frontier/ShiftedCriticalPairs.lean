/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Eight moving critical pairs are impossible

Use weights three and four for the coordinates T and Z. Given a weighted
quartic P with top terms cZ³ + dT⁴, the three equations in the application are
P_Z = 0, P = 0 and θ₀P + ZP_T = 0. The last equation comes from differentiating
P(T, Z) = 0 with θT = Z at a critical pair. This file proves their algebraic
incompatibility on eight distinct first coordinates, allowing arbitrary lower
terms in each equation. The geometric construction of the equations is in
`docs/research/proximity-gap/shifted-marked-list.md`, section 5.
-/

namespace ProximityGap.ShiftedCriticalPairs

variable {K : Type*} [Field K]

private theorem mul_span {n : ℕ} {s : Fin n → Fin 8 → K} (x : Fin 8 → K)
    (M : Submodule K (Fin 8 → K)) (h : ∀ i, x * s i ∈ M) {y : Fin 8 → K}
    (hy : y ∈ Submodule.span K (Set.range s)) : x * y ∈ M := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | zero => rw [mul_zero]; exact M.zero_mem
  | add _ _ _ _ hp hq => rw [mul_add]; exact M.add_mem hp hq
  | smul a _ _ hp => rw [mul_smul_comm]; exact M.smul_mem a hp

/-- The monomials of weight below eight, evaluated simultaneously on the eight pairs. -/
def belowEight (t z : Fin 8 → K) : Submodule K (Fin 8 → K) :=
  Submodule.span K (Set.range ![1, t, t^2, z, t*z])

/-- The monomials of weight below twelve. -/
def belowTwelve (t z : Fin 8 → K) : Submodule K (Fin 8 → K) :=
  Submodule.span K (Set.range ![1, t, t^2, t^3, z, t*z, t^2*z, z^2, t*z^2])

/-- The monomials of weight below thirteen. -/
def belowThirteen (t z : Fin 8 → K) : Submodule K (Fin 8 → K) :=
  Submodule.span K (Set.range ![1, t, t^2, t^3, z, t*z, t^2*z, z^2, t*z^2, t^4, z^3])

/-- Even independent choices of the lower coefficients in the derivative, curve
and differentiated curve equations cannot produce eight distinct critical pairs. -/
theorem no_eight (t z : Fin 8 → K) (ht : Function.Injective t)
    (c d : K) (hc : 3 * c ≠ 0) (hd : 4 * d ≠ 0)
    (hZ : (3*c) • z^2 ∈ belowEight t z)
    (hP : c • z^3 + d • t^4 ∈ belowTwelve t z)
    (hθ : (4*d) • (t^3*z) ∈ belowThirteen t z) : False := by
  let s : Fin 7 → Fin 8 → K := ![1, t, t^2, t^3, z, t*z, t^2*z]
  let M := Submodule.span K (Set.range s)
  have mem (i : Fin 7) : s i ∈ M := Submodule.subset_span (Set.mem_range_self i)
  have m0 : 1 ∈ M := mem 0
  have m1 : t ∈ M := mem 1
  have m2 : t^2 ∈ M := mem 2
  have m3 : t^3 ∈ M := mem 3
  have m4 : z ∈ M := mem 4
  have m5 : t*z ∈ M := mem 5
  have m6 : t^2*z ∈ M := mem 6
  have hz := ((belowEight t z).smul_mem_iff hc).mp hZ
  have mz2 : z^2 ∈ M := by
    have h : belowEight t z ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact m0
      · exact m1
      · exact m2
      · exact m4
      · exact m5
    exact h hz
  have mtz2 : t*z^2 ∈ M := by
    refine mul_span t M ?_ hz
    intro i
    fin_cases i
    · exact (mul_one t).symm ▸ m1
    · exact (pow_two t) ▸ m2
    · exact (pow_succ' t 2) ▸ m3
    · exact m5
    · exact mul_assoc t t z ▸ (show t*t*z ∈ M by rw [← pow_two]; exact m6)
  have mz3 : z^3 ∈ M := by
    rw [pow_succ']
    refine mul_span z M ?_ hz
    intro i
    fin_cases i
    · exact (mul_one z).symm ▸ m4
    · exact mul_comm t z ▸ m5
    · exact mul_comm (t^2) z ▸ m6
    · exact pow_two z ▸ mz2
    · exact mul_left_comm t z z ▸ (show t*(z*z) ∈ M by rw [← pow_two]; exact mtz2)
  have m12 : belowTwelve t z ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact mz2
    · exact mtz2
  have mt4 : t^4 ∈ M := by
    apply (M.smul_mem_iff (right_ne_zero_of_mul hd)).mp
    simpa using M.sub_mem (m12 hP) (M.smul_mem c mz3)
  have m13 : belowThirteen t z ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact mz2
    · exact mtz2
    · exact mt4
    · exact mz3
  have mt3z := (M.smul_mem_iff hd).mp (m13 hθ)
  have stable (x) (hx : x ∈ M) : t*x ∈ M := by
    refine mul_span t M ?_ hx
    intro i
    fin_cases i
    · exact (mul_one t).symm ▸ m1
    · exact (pow_two t) ▸ m2
    · exact (pow_succ' t 2) ▸ m3
    · exact (pow_succ' t 3) ▸ mt4
    · exact m5
    · exact mul_assoc t t z ▸ (show t*t*z ∈ M by rw [← pow_two]; exact m6)
    · exact mul_assoc t (t^2) z ▸ (show t*t^2*z ∈ M by rw [← pow_succ']; exact mt3z)
  have hp (n : ℕ) : t^n ∈ M := by
    induction n with
    | zero => rw [pow_zero]; exact m0
    | succ n ih => rw [pow_succ']; exact stable _ ih
  have hv := Matrix.linearIndependent_cols_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  have htop : M = ⊤ := by
    apply top_unique
    rw [← hv.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_pi])]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hp i.val
  have hdim := finrank_le_of_span_eq_top (v := s) htop
  simp [Module.finrank_pi] at hdim

#print axioms no_eight

end ProximityGap.ShiftedCriticalPairs
