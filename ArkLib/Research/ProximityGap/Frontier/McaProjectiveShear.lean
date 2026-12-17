/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Content

/-! # A projective shear fixing the centered ordinate

After translating to a chosen center, replace U by U/(1 + βU) and
clear the denominator to the original degree. This preserves coefficient
divisibilities with any decreasing sequence of required site orders.
Primitivity supplies a shear whose top coefficient is nonzero at the site.
-/

set_option autoImplicit false
namespace ProximityGap.McaProjectiveShear

open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

/-- Binary shear in degree d, defined without division in the coefficient ring. -/
def shear (d : ℕ) (β : R) (p : R[X]) : R[X] :=
  reflect d (taylor β (reflect d p))

theorem shear_inverse (d : ℕ) (β : R) (p : R[X]) :
    shear d (-β) (shear d β p) = p := by
  simp [shear, taylor_taylor]

theorem shear_top (d : ℕ) (β : R) (p : R[X]) :
    (shear d β p).coeff d = (reflect d p).eval β := by
  simp [shear, taylor_coeff_zero]

theorem shear_degree_le (d : ℕ) (β : R) {p : R[X]} (hp : p.natDegree ≤ d) :
    (shear d β p).natDegree ≤ d := by
  apply natDegree_reflect_le.trans
  rw [natDegree_taylor]
  exact max_le le_rfl (natDegree_reflect_le.trans (max_le le_rfl hp))

theorem shear_map {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ) (β : R) (p : R[X]) :
    (shear d β p).map φ = shear d (φ β) (p.map φ) := by
  simp only [shear, ← reflect_map, map_taylor]

/-- Product compatibility uses the sum of the two original degree bounds. -/
theorem shear_mul {p q : R[X]} {d e : ℕ} (β : R) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ e) :
    shear (d+e) β (p*q) = shear d β p * shear e β q := by
  have hd : (taylor β (reflect d p)).natDegree ≤ d :=
    (natDegree_taylor _ _).le.trans (natDegree_reflect_le.trans (max_le le_rfl hp))
  have he : (taylor β (reflect e q)).natDegree ≤ e :=
    (natDegree_taylor _ _).le.trans (natDegree_reflect_le.trans (max_le le_rfl hq))
  unfold shear
  rw [reflect_mul _ _ hp hq, taylor_mul, reflect_mul _ _ hd he]

private theorem reflect_power [Nontrivial R] (β : R) (n : ℕ) :
    reflect n ((X + C β) ^ n) = (1 + C β * X) ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, reflect_mul _ _ (natDegree_pow_X_add_C n β).le
      (natDegree_X_add_C β).le, ih, reflect_add, reflect_one_X, reflect_C, pow_one]

theorem shear_term [Nontrivial R] (d : ℕ) (β c : R) {i : ℕ} (hi : i ≤ d) :
    shear d β (C c * X ^ i) = C c * (X ^ i * (1 + C β * X) ^ (d - i)) := by
  rw [shear, reflect_C_mul_X_pow, revAt_le hi, taylor_mul, taylor_C, taylor_X_pow,
    reflect_C_mul]
  have h := reflect_mul (1 : R[X]) ((X + C β) ^ (d-i))
    (show natDegree (1 : R[X]) ≤ i by simp) (natDegree_pow_X_add_C (d-i) β).le
  rw [Nat.add_sub_of_le hi, one_mul, reflect_one, reflect_power] at h
  rw [h]

/-- On the affine chart the reflected polynomial is precisely the cleared
rational substitution. -/
theorem eval_shear {K : Type*} [Field K] (d : ℕ) (β x : K) {p : K[X]}
    (hp : p.natDegree ≤ d) (hx : 1 + β * x ≠ 0) :
    (shear d β p).eval x = p.eval (x / (1 + β * x)) * (1 + β * x) ^ d := by
  refine induction_with_natDegree_le (fun q : K[X] =>
    (shear d β q).eval x = q.eval (x / (1 + β * x)) * (1 + β * x) ^ d) d ?_ ?_ ?_ p hp
  · simp [shear]
  · intro i c _ hi
    rw [shear_term d β c hi]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one, div_pow, mul_assoc]
    conv_rhs => arg 2; arg 2; rw [← Nat.add_sub_of_le hi, pow_add]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  · intro p q _ _ ihp ihq
    rw [show shear d β (p + q) = shear d β p + shear d β q by
      simp only [shear, reflect_add, map_add], eval_add, ihp, ihq, eval_add, add_mul]

/-- An arbitrary antitone profile of coefficient valuations is preserved. -/
theorem shear_dvd (d : ℕ) (β T : R) {p : R[X]} (hp : p.natDegree ≤ d)
    (f : ℕ → ℕ) (hf : Antitone f) (h : ∀ i, T ^ f i ∣ p.coeff i) :
    ∀ i, T ^ f i ∣ (shear d β p).coeff i := by
  intro i
  by_cases hi : i ≤ d
  · rw [shear, coeff_reflect, revAt_le hi, taylor_coeff, eval_eq_sum, sum_def]
    apply Finset.dvd_sum
    intro j _
    rw [hasseDeriv_coeff]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    by_cases hj : j + (d - i) ≤ d
    · rw [coeff_reflect, revAt_le hj]
      exact (pow_dvd_pow T (hf (show d - (j + (d - i)) ≤ i by omega))).trans (h _)
    · have hd : (reflect d p).natDegree ≤ d :=
        natDegree_reflect_le.trans (max_le le_rfl hp)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (lt_of_not_ge hj))]
      exact dvd_zero _
  · rw [coeff_eq_zero_of_natDegree_lt ((shear_degree_le d β hp).trans_lt (lt_of_not_ge hi))]
    exact dvd_zero _

theorem shear_dvd_iff (d : ℕ) (β T : R) {p : R[X]} (hp : p.natDegree ≤ d)
    (f : ℕ → ℕ) (hf : Antitone f) :
    (∀ i, T ^ f i ∣ (shear d β p).coeff i) ↔ ∀ i, T ^ f i ∣ p.coeff i := by
  refine ⟨fun h => ?_, shear_dvd d β T hp f hf⟩
  simpa only [shear_inverse] using shear_dvd d (-β) T (shear_degree_le d β hp) f hf h

/-- Ordinary order at the origin of the ordinate and the divisor T in the base. -/
def orderAtLeast (T : R) (n : ℕ) (p : R[X]) : Prop :=
  ∀ i, T ^ (n - i) ∣ p.coeff i

theorem shear_order (d : ℕ) (β T : R) {p : R[X]} (hp : p.natDegree ≤ d) (n : ℕ) :
    orderAtLeast T n (shear d β p) ↔ orderAtLeast T n p :=
  shear_dvd_iff d β T hp (fun i => n - i) (by intro i j hij; dsimp; omega)

variable {F : Type*} [Field F]

/-- Translate the ordinate by a and shear in the new coordinate. -/
def chart (P : F[X][X]) (a β : F) :=
  shear P.natDegree (C β) (taylor (C a) P)

theorem chart_mul {P Q : F[X][X]} (hp : P ≠ 0) (hq : Q ≠ 0) (a β : F) :
    chart (P*Q) a β = chart P a β * chart Q a β := by
  unfold chart
  rw [natDegree_mul hp hq, taylor_mul]
  exact shear_mul _ (natDegree_taylor _ _).le (natDegree_taylor _ _).le

/-- Root transport after an arbitrary specialization of the coefficient ring
to a field, away from the pole of the substitution. -/
theorem chart_root {K : Type*} [Field K] (φ : F[X] →+* K) (P : F[X][X])
    (a β : F) (x : K) (hx : 1 + φ (C β) * x ≠ 0) :
    ((chart P a β).map φ).IsRoot x ↔
      (P.map φ).IsRoot (x / (1 + φ (C β) * x) + φ (C a)) := by
  have hd : (taylor (φ (C a)) (P.map φ)).natDegree ≤ P.natDegree :=
    (natDegree_taylor _ _).le.trans natDegree_map_le
  rw [IsRoot.def, IsRoot.def, chart, shear_map, map_taylor, eval_shear _ _ _ hd hx,
    taylor_eval, mul_eq_zero, or_iff_left (pow_ne_zero _ hx)]

private theorem specialize_ne_zero (P : F[X][X]) (hp : P.IsPrimitive) (y : F) :
    P.map (evalRingHom y) ≠ 0 := by
  intro h
  apply not_isUnit_X_sub_C y
  apply hp
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot, IsRoot.def]
  have hz := congrArg (fun p : F[X] => p.coeff i) h
  simpa [coeff_map] using hz

private def test (P : F[X][X]) (y a : F) :=
  (reflect P.natDegree (taylor (C a) P)).map (evalRingHom y)

private theorem good_chart (P : F[X][X]) (y a β : F)
    (hβ : (test P y a).eval β ≠ 0) :
    (chart P a β).natDegree = P.natDegree ∧
      (chart P a β).leadingCoeff.eval y ≠ 0 ∧
      ∀ n, orderAtLeast (X - C y) n (chart P a β) ↔
        orderAtLeast (X - C y) n (taylor (C a) P) := by
  have ht : ((chart P a β).coeff P.natDegree).eval y ≠ 0 := by
    rw [chart, shear_top]
    have hh := eval_map_apply (p := reflect P.natDegree (taylor (C a) P)) (evalRingHom y) (C β)
    simp only [coe_evalRingHom, eval_C] at hh
    rw [← hh]
    exact hβ
  have hd : (taylor (C a) P).natDegree ≤ P.natDegree := (natDegree_taylor _ _).le
  have he := natDegree_eq_of_le_of_coeff_ne_zero (shear_degree_le _ (C β) hd)
    (show (chart P a β).coeff P.natDegree ≠ 0 from fun h => ht (by simp [h]))
  refine ⟨he, ?_, fun n => shear_order _ _ _ hd n⟩
  change ((chart P a β).coeff (chart P a β).natDegree).eval y ≠ 0
  change (chart P a β).natDegree = P.natDegree at he
  rwa [he]

/-- One parameter works simultaneously for any finite list of primitive
polynomials, sites and centers, including the groups of a nested product. -/
theorem exists_charts [Infinite F] {ι : Type*} (s : Finset ι)
    (P : ι → F[X][X]) (hp : ∀ i ∈ s, (P i).IsPrimitive) (y a : ι → F) :
    ∃ β : F, ∀ i ∈ s,
      (chart (P i) (a i) β).natDegree = (P i).natDegree ∧
      (chart (P i) (a i) β).leadingCoeff.eval (y i) ≠ 0 ∧
      ∀ n, orderAtLeast (X - C (y i)) n (chart (P i) (a i) β) ↔
        orderAtLeast (X - C (y i)) n (taylor (C (a i)) (P i)) := by
  let Q := fun i => test (P i) (y i) (a i)
  have hQ : ∏ i ∈ s, Q i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simpa [Q, test, ← reflect_map] using specialize_ne_zero (P i) (hp i hi) (y i)
  obtain ⟨β, hβ⟩ : ∃ β, (∏ i ∈ s, Q i).eval β ≠ 0 := by
    by_contra! h
    exact hQ (Polynomial.funext fun x => by rw [h x, eval_zero])
  rw [eval_prod] at hβ
  exact ⟨β, fun i hi => good_chart _ _ _ _ (Finset.prod_ne_zero_iff.mp hβ i hi)⟩

/-- The shear preserves all ordinary order thresholds at once and
the original ordinate degree. -/
theorem exists_chart [Infinite F] (P : F[X][X]) (hp : P.IsPrimitive) (y a : F) :
    ∃ β : F, (chart P a β).natDegree = P.natDegree ∧
      (chart P a β).leadingCoeff.eval y ≠ 0 ∧
      ∀ n, orderAtLeast (X - C y) n (chart P a β) ↔
        orderAtLeast (X - C y) n (taylor (C a) P) := by
  obtain ⟨β, hβ⟩ := exists_charts (Finset.univ : Finset Unit) (fun _ => P)
    (fun _ _ => hp) (fun _ => y) (fun _ => a)
  exact ⟨β, hβ () (Finset.mem_univ _)⟩

#print axioms chart_mul
#print axioms chart_root
#print axioms exists_charts
#print axioms eval_shear
#print axioms shear_dvd_iff
#print axioms exists_chart

end
end ProximityGap.McaProjectiveShear
