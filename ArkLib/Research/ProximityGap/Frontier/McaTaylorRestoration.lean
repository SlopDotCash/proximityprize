/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! # Restoring Taylor order after division by a common factor

Along a line with independent direction variables, replacing a factor by
any one of its partial derivatives loses at most one unit of order. This
works at a singular point and for a product of intersecting factors. -/

set_option autoImplicit false

namespace ProximityGap.McaTaylorRestoration
open Polynomial
open MvPolynomial (pderiv)

variable {K σ : Type*} [CommRing K]

/-- Taylor expansion at a with an independent direction for every coordinate. -/
noncomputable def expand (a : σ → K) :
    MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.C (a i)) + X * C (MvPolynomial.X i))

@[simp] theorem expand_C (a : σ → K) (c : K) :
    expand a (MvPolynomial.C c) = C (MvPolynomial.C c) := by
  simp [expand]

@[simp] theorem expand_X (a : σ → K) (i : σ) :
    expand a (MvPolynomial.X i) =
      C (MvPolynomial.C (a i)) + X * C (MvPolynomial.X i) := by
  simp [expand]

theorem recover (a : σ → K) (f : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (a i))
      ((expand a f).eval 1) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem expand_ne_zero (a : σ → K) {f : MvPolynomial σ K} (h : f ≠ 0) :
    expand a f ≠ 0 := by
  intro e
  have t := recover a f
  rw [e, eval_zero, map_zero] at t
  exact h t.symm

/-- Directional differentiation of the coefficient at any order is
the corresponding coefficient of the shifted partial times X. -/
theorem coefficient_partial (a : σ → K) (i : σ) (f : MvPolynomial σ K) (n : ℕ) :
    pderiv i ((expand a f).coeff n) = (X * expand a (pderiv i f)).coeff n := by
  classical
  induction f using MvPolynomial.induction_on generalizing n with
  | C c =>
    cases n <;> simp [coeff_C]
  | add p q hp hq =>
    simp [mul_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, expand_X, MvPolynomial.pderiv_X, Pi.single_apply]
    cases n <;> split_ifs <;>
      simp [mul_add, add_mul, coeff_mul_C, ← mul_assoc, mul_right_comm _ X,
        coeff_mul_X, coeff_X_mul, Derivation.leibniz,
        MvPolynomial.pderiv_X, *] <;>
      ring_nf
    all_goals
      rw [coeff_mul_C]
      ring

/-- If all terms below order n vanish, the partial loses at most one. -/
theorem one_partial (a : σ → K) (i : σ) {f : MvPolynomial σ K} {n : ℕ}
    (h : X ^ n ∣ expand a f) :
    X ^ (n-1) ∣ expand a (pderiv i f) := by
  refine X_pow_dvd_iff.mpr fun m hm => ?_
  have hz := coefficient_partial a i f (m+1)
  rw [X_pow_dvd_iff.mp h (m+1) (by omega), map_zero, coeff_X_mul] at hz
  exact hz.symm

/-- Replacing a single factor costs at most one order on the whole
product. No regularity is required of the factor at the point. -/
theorem replace_one [IsDomain K] (a : σ → K) (j : σ) {f g : MvPolynomial σ K} {n : ℕ}
    (hf : f ≠ 0) (h : X ^ (n + 1) ∣ expand a (f * g)) :
    X ^ n ∣ expand a (pderiv j f * g) := by
  by_cases hg : g = 0
  · simp [hg]
  rw [map_mul] at h ⊢
  have hfg := mul_ne_zero (expand_ne_zero a hf) (expand_ne_zero a hg)
  have hr : n+1 ≤ (expand a f).rootMultiplicity 0 + (expand a g).rootMultiplicity 0 := by
    rw [← rootMultiplicity_mul hfg, le_rootMultiplicity_iff hfg, map_zero, sub_zero]
    exact h
  have hf' := pow_rootMultiplicity_dvd (expand a f) 0
  have hg' := pow_rootMultiplicity_dvd (expand a g) 0
  rw [map_zero, sub_zero] at hf' hg'
  refine dvd_trans ?_ (mul_dvd_mul (one_partial a j hf') hg')
  rw [← pow_add]
  exact pow_dvd_pow X (by omega)

/-- Starting with a common power f^i, remove it and restore the support
by multiplying the quotient by the same power of a partial of f. -/
theorem restore [IsDomain K] (a : σ → K) (j : σ) {f g : MvPolynomial σ K} (hf : f ≠ 0)
    (i μ : ℕ) (h : X ^ (μ + i) ∣ expand a (f ^ i * g)) :
    X ^ μ ∣ expand a ((pderiv j f)^i*g) := by
  induction i generalizing g with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc] at h
    have hh := replace_one a j hf h
    rw [mul_left_comm] at hh
    rw [pow_succ, mul_assoc]
    exact ih hh

/-- In a Taylor layer of total order r, a term with j jet letters
loses only j powers at a site, even if it also contains scalar letters. -/
theorem contact_zero {F : Type*} [Field F] (sites : Finset F) {b : F[X]}
    {j r μ D m : ℕ} (hj : j ≤ r) (hr : r < μ) (hD : D ≤ sites.card)
    (hit : ∀ x ∈ sites, (X - C x) ^ m ∣ b * (X - C x) ^ j)
    (bound : b.natDegree + j * D + (μ - 1) * (sites.card - D) < m * sites.card) :
    b = 0 := by
  by_contra hb
  have hsum : ∑ _x ∈ sites, m ≤ ∑ x ∈ sites, (b.rootMultiplicity x + j) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h := (le_rootMultiplicity_iff
      (mul_ne_zero hb (pow_ne_zero j (X_sub_C_ne_zero x)))).mpr (hit x hx)
    rwa [rootMultiplicity_mul_X_sub_C_pow hb] at h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, mul_comm sites.card m, mul_comm sites.card j] at hsum
  have hex := Nat.mul_le_mul_right (sites.card - D) (show j ≤ μ-1 by omega)
  have heq : j * sites.card = j*D + j*(sites.card-D) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hD]
  have htot : ∑ x ∈ sites, b.rootMultiplicity x ≤ b.natDegree :=
    sum_rootMultiplicity_le_natDegree _
  omega

/-- Given the leading coefficient supplied by the triangular chart
in each possible first nonzero layer, the restored section has full
Taylor order μ. The coefficient domain K may contain the site variable. -/
theorem restore_from_contact [IsDomain K] {F : Type*} [Field F] (sites : Finset F)
    (a : σ → K) (j : σ) {f g : MvPolynomial σ K} (hf : f ≠ 0)
    (i μ D m : ℕ) (hD : D ≤ sites.card)
    (chart : ∀ r < μ + i, (∀ t < r, (expand a (f ^ i * g)).coeff t = 0) →
      (expand a (f ^ i * g)).coeff r ≠ 0 →
      ∃ (b : F[X]) (l : ℕ), b ≠ 0 ∧ l ≤ r ∧
        b.natDegree + l * D + (μ + i - 1) * (sites.card - D) < m * sites.card ∧
        ∀ x ∈ sites, (X - C x) ^ m ∣ b * (X - C x) ^ l) :
    X ^ μ ∣ expand a ((pderiv j f)^i*g) := by
  apply restore a j hf i μ
  apply X_pow_dvd_iff.mpr
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    by_contra hn
    obtain ⟨b,l,hb,hl,hw,hh⟩ :=
      chart r hr (fun t ht => ih t ht (ht.trans hr)) hn
    exact hb (contact_zero sites hl hr hD hh hw)

end ProximityGap.McaTaylorRestoration
