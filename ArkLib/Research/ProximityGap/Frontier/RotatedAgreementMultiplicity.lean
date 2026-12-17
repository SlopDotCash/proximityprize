/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Multiple agreements and rotation determinants

Almost-full agreement on more than the message degree forces every affine
relation to be trivial. A common factor in two columns of a three-row
rotation determinant contributes its square, including the triple not
containing the base message. The full Casoratian degree argument and the
production support construction are written in `rotated-agreement-multiplicity.md`.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ProximityGap.RotatedAgreementMultiplicity
variable {F : Type*} [Field F]

/-- With at most one exceptional value, an affine relation forces every
value with nonzero coefficient to equal the common value. -/
theorem one_exception {ι : Type*} [Fintype ι] (c v : ι → F) (y : F) (e : ι)
    (hc : ∑ i, c i = 0) (hv : ∑ i, c i * v i = 0)
    (he : ∀ i, i ≠ e → v i = y) (i : ι) (hi : c i ≠ 0) : v i = y := by
  classical
  have hs : ∑ j, c j * (v j - y) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc, hv, zero_mul, sub_zero]
  have hsingle : (∑ j, c j * (v j - y)) = c e * (v e - y) := by
    apply sum_eq_single e
    · intro j _ hje
      rw [he j hje, sub_self, mul_zero]
    · simp
  by_cases hie : i = e
  · subst i
    rw [hsingle] at hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hi)
  · exact he i hie

/-- Every pair of nonzero coefficients in a relation identifies the two
polynomials if more than `D` sites have at most one missed message. -/
theorem relation_identifies {ι : Type*} [Fintype ι]
    (f : ι → F[X]) (c : ι → F) (D : ℕ) (s : Finset F)
    (hdeg : ∀ i, (f i).natDegree ≤ D)
    (hc : ∑ i, c i = 0) (hf : ∑ i, C (c i) * f i = 0)
    (hits : ∀ x ∈ s, ∃ y : F, ∃ e : ι, ∀ i, i ≠ e → (f i).eval x = y)
    (hsize : D < s.card) (i j : ι) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    f i = f j := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f i - f j) s
  · intro x hx
    obtain ⟨y, e, he⟩ := hits x hx
    have hv : ∑ a, c a * (f a).eval x = 0 := by
      have h := congrArg (evalRingHom x) hf
      simp only [map_sum, map_mul, map_zero] at h
      change (∑ a, (C (c a)).eval x * (f a).eval x) = 0 at h
      simpa only [eval_C] using h
    rw [eval_sub, one_exception c (fun a => (f a).eval x) y e hc hv he i hi,
      one_exception c (fun a => (f a).eval x) y e hc hv he j hj, sub_self]
  · exact (natDegree_sub_le _ _).trans_lt ((max_le (hdeg i) (hdeg j)).trans_lt hsize)

/-- For distinct messages the same hypothesis rules out every nonzero
affine relation, with no assumption about the receiver outside `s`. -/
theorem no_affine_relation {ι : Type*} [Fintype ι]
    (f : ι → F[X]) (hinj : Function.Injective f) (c : ι → F)
    (D : ℕ) (s : Finset F) (hdeg : ∀ i, (f i).natDegree ≤ D)
    (hc : ∑ i, c i = 0) (hf : ∑ i, C (c i) * f i = 0)
    (hits : ∀ x ∈ s, ∃ y : F, ∃ e : ι, ∀ i, i ≠ e → (f i).eval x = y)
    (hsize : D < s.card) : ∀ i, c i = 0 := by
  classical
  intro i
  by_contra hi
  have others : ∀ j, j ≠ i → c j = 0 := by
    intro j hji
    by_contra hj
    exact hji (hinj (relation_identifies f c D s hdeg hc hf hits hsize j i hj hi))
  have hs : (∑ j, c j) = c i := by
    apply sum_eq_single i
    · intro j _ hji
      exact others j hji
    · simp
  exact hi (hs.symm.trans hc)

/-- Scalar rotation of the variable. -/
def rot (z : F) (P : F[X]) : F[X] := P.comp (C z * X)

/-- Three-column determinant with rows at `X,zX,z²X`. -/
def cas3 (z : F) (P Q R : F[X]) : F[X] :=
    P * rot z Q * rot (z^2) R + Q * rot z R * rot (z^2) P +
    R * rot z P * rot (z^2) Q - R * rot z Q * rot (z^2) P -
    Q * rot z P * rot (z^2) R - P * rot z R * rot (z^2) Q

/-- Column subtraction includes the triple that omits the base message. -/
theorem subtract_columns (z : F) (P Q R : F[X]) :
    cas3 z P Q R = cas3 z P (Q-P) (R-P) := by
  simp only [cas3, rot, sub_comp]
  ring

/-- If all three rotations of each of two columns are divisible by `A`,
then the determinant has the square factor `A²`. -/
theorem square_factor (z : F) (P Q R A : F[X])
    (hP : A ∣ P) (hP1 : A ∣ rot z P) (hP2 : A ∣ rot (z^2) P)
    (hQ : A ∣ Q) (hQ1 : A ∣ rot z Q) (hQ2 : A ∣ rot (z^2) Q) :
    A^2 ∣ cas3 z P Q R := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨p1, hp1⟩ := hP1
  obtain ⟨p2, hp2⟩ := hP2
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨q1, hq1⟩ := hQ1
  obtain ⟨q2, hq2⟩ := hQ2
  refine ⟨p*q1*rot (z^2) R + q*rot z R*p2 + R*p1*q2 -
    R*q1*p2 - q*p1*rot (z^2) R - p*rot z R*q2, ?_⟩
  unfold cas3
  rw [hp1, hp2, hq1, hq2, hp, hq]
  ring

/-- The base-free triple is charged twice too; taking only zero columns
would miss this case. -/
theorem square_factor_without_base (z : F) (P Q R A : F[X])
    (hQ : A ∣ Q-P) (hQ1 : A ∣ rot z (Q-P)) (hQ2 : A ∣ rot (z^2) (Q-P))
    (hR : A ∣ R-P) (hR1 : A ∣ rot z (R-P)) (hR2 : A ∣ rot (z^2) (R-P)) :
    A^2 ∣ cas3 z P Q R := by
  have hcyc : cas3 z P (Q-P) (R-P) = cas3 z (Q-P) (R-P) P := by
    unfold cas3
    ring
  rw [subtract_columns, hcyc]
  exact square_factor z (Q-P) (R-P) P A hQ hQ1 hQ2 hR hR1 hR2


private theorem product3_coeff (P Q R : F[X]) (a b c : ℕ)
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) (hR : R.natDegree ≤ c) :
    (P*Q*R).coeff (a+b+c) = P.coeff a * Q.coeff b * R.coeff c := by
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le_of_le hP hQ) hR,
    coeff_mul_add_eq_of_natDegree_le hP hQ]

private theorem rot_degree_le (z : F) (P : F[X]) :
    (rot z P).natDegree ≤ P.natDegree := by
  exact natDegree_comp_le.trans (by
    have h : (C z * X : F[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    simpa using Nat.mul_le_mul_left P.natDegree h)

/-- An explicit column-degree bound, before choosing an echelon basis. -/
theorem cas3_degree (z : F) (P Q R : F[X]) (a b c : ℕ)
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) (hR : R.natDegree ≤ c) :
    (cas3 z P Q R).natDegree ≤ a+b+c := by
  have productBound (U V W : F[X]) (i j k : ℕ)
      (hu : U.natDegree ≤ i) (hv : V.natDegree ≤ j) (hw : W.natDegree ≤ k) :
      (U * rot z V * rot (z^2) W).natDegree ≤ i+j+k :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le hu ((rot_degree_le z V).trans hv))
      ((rot_degree_le (z^2) W).trans hw)
  have h1 := productBound P Q R a b c hP hQ hR
  have h2 := productBound Q R P b c a hQ hR hP
  have h3 := productBound R P Q c a b hR hP hQ
  have h4 := productBound R Q P c b a hR hQ hP
  have h5 := productBound Q P R b a c hQ hP hR
  have h6 := productBound P R Q a c b hP hR hQ
  have h2' : (Q * rot z R * rot (z^2) P).natDegree ≤ a+b+c := by omega
  have h3' : (R * rot z P * rot (z^2) Q).natDegree ≤ a+b+c := by omega
  have h4' : (R * rot z Q * rot (z^2) P).natDegree ≤ a+b+c := by omega
  have h5' : (Q * rot z P * rot (z^2) R).natDegree ≤ a+b+c := by omega
  have h6' : (P * rot z R * rot (z^2) Q).natDegree ≤ a+b+c := by omega
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le
      ((natDegree_sub_le ..).trans (max_le
        ((natDegree_add_le ..).trans (max_le
          ((natDegree_add_le ..).trans (max_le h1 h2')) h3')) h4')) h5')) h6')

/-- Three increasing column degrees save three at infinity. -/
theorem ordered_degree_cap (z : F) (P Q R : F[X]) (D : ℕ)
    (hPQ : P.natDegree < Q.natDegree) (hQR : Q.natDegree < R.natDegree)
    (hR : R.natDegree ≤ D) : (cas3 z P Q R).natDegree ≤ 3*D-3 := by
  have h := cas3_degree z P Q R P.natDegree Q.natDegree R.natDegree le_rfl le_rfl le_rfl
  omega

#print axioms cas3_degree
#print axioms ordered_degree_cap

/-- The coefficient certificate for the leading Vandermonde. -/
theorem cas3_top (z : F) (P Q R : F[X]) (a b c : ℕ)
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ b) (hR : R.natDegree ≤ c) :
    (cas3 z P Q R).coeff (a+b+c) =
      P.coeff a * Q.coeff b * R.coeff c *
        (z^b-z^a)*(z^c-z^a)*(z^c-z^b) := by
  have hp1 := (rot_degree_le z P).trans hP
  have hq1 := (rot_degree_le z Q).trans hQ
  have hr1 := (rot_degree_le z R).trans hR
  have hp2 := (rot_degree_le (z^2) P).trans hP
  have hq2 := (rot_degree_le (z^2) Q).trans hQ
  have hr2 := (rot_degree_le (z^2) R).trans hR
  have swap1 : a+b+c=b+c+a := by omega
  have swap2 : a+b+c=c+a+b := by omega
  have swap3 : a+b+c=c+b+a := by omega
  have swap4 : a+b+c=b+a+c := by omega
  have swap5 : a+b+c=a+c+b := by omega
  have h1 := product3_coeff P (rot z Q) (rot (z^2) R) a b c hP hq1 hr2
  have h2 := product3_coeff Q (rot z R) (rot (z^2) P) b c a hQ hr1 hp2
  have h3 := product3_coeff R (rot z P) (rot (z^2) Q) c a b hR hp1 hq2
  have h4 := product3_coeff R (rot z Q) (rot (z^2) P) c b a hR hq1 hp2
  have h5 := product3_coeff Q (rot z P) (rot (z^2) R) b a c hQ hp1 hr2
  have h6 := product3_coeff P (rot z R) (rot (z^2) Q) a c b hP hr1 hq2
  rw [← swap1] at h2
  rw [← swap2] at h3
  rw [← swap3] at h4
  rw [← swap4] at h5
  rw [← swap5] at h6
  simp only [cas3, coeff_sub, coeff_add]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [rot, comp_C_mul_X_coeff]
  have pows (j : ℕ) : (z^2)^j = (z^j)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [pows a, pows b, pows c]
  ring

/-- Distinct leading degrees below the rotation order make the determinant
nonzero. Row echelon reduction supplies this basis for independent columns. -/
theorem cas3_ne_zero (z : F) (P Q R : F[X])
    (hp : P ≠ 0) (hq : Q ≠ 0) (hr : R ≠ 0)
    (hab : z^Q.natDegree ≠ z^P.natDegree)
    (hac : z^R.natDegree ≠ z^P.natDegree)
    (hbc : z^R.natDegree ≠ z^Q.natDegree) : cas3 z P Q R ≠ 0 := by
  intro h
  have ht := cas3_top z P Q R P.natDegree Q.natDegree R.natDegree le_rfl le_rfl le_rfl
  rw [h, coeff_zero] at ht
  have hp' : P.coeff P.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hp
  have hq' : Q.coeff Q.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hq
  have hr' : R.coeff R.natDegree ≠ 0 := by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hr
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hp' hq') hr')
    (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc)
  exact hn ht.symm

/-- The automatic order-three root at the origin must be removed before
charging nonzero evaluation sites. -/
theorem origin_cube (z : F) (P Q R : F[X]) : X^3 ∣ cas3 z P Q R := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d <;>
    simp only [cas3, rot, coeff_add, coeff_sub, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
      comp_C_mul_X_coeff, pow_zero, pow_one, mul_one, add_zero] <;> ring

#print axioms cas3_top
#print axioms cas3_ne_zero
#print axioms origin_cube

/-- A multiset of certified root orders is bounded by polynomial degree. -/
theorem weighted_roots [DecidableEq F] (W : F[X])
    (s : Multiset F) (hs : ∀ x, s.count x ≤ W.rootMultiplicity x) :
    s.card ≤ W.natDegree := by
  apply (Multiset.card_le_card ?_).trans W.card_roots'
  apply Multiset.le_iff_count.mpr
  intro x
  simpa only [count_roots] using hs x

/-- A length-uniform arithmetic family: every even length at least 308
has this form, and every dyadic length at least 512 is included. -/
theorem uniform_parameters (b h : ℕ) (hb : 18 ≤ b) (hh : h ≤ 8) :
    let a := 3*b-4
    let n := 18*b-16+2*h
    let D := 9*b-9+h
    6*b+4*a ≤ n ∧ D < 3*(a+b) ∧ D < 4*a ∧ D < 2*b+3*a ∧
    3*b+5*a ≤ 2*D-2 ∧ 3*D-6 < 6*(b-2)+8*(a-2) ∧
    3*b+5*a+(4+2*h) = 2*(D+1) := by
  dsimp
  omega

#print axioms uniform_parameters

/-- Production ten-block certificate, with eight unused sites. The triple
bounds use the cardinality of the whole pair-only locus, so hold for every
rotation, not just the displayed ordering. -/
theorem production_counts :
    6*59652324 + 4*178956968 + 8 = 1073741824 ∧
    3*(59652324+178956968) = 715827876 ∧
    1073741824-715827876 = 357913948 ∧
    59652324+2*178956968 ≤ 536870911 ∧
    3*(59652324+178956968) ≤ 2*(536870911-178956968)-2 ∧
    536870911 < 4*178956968 ∧
    536870911 < 2*59652324+3*178956968 ∧
    3*59652324+5*178956968+12 = 2*(536870911+1) ∧
    6*(59652324-2)+8*(178956968-2) = 1789569660 ∧
    3*536870911-6 = 1610612727 ∧
    1610612727+178956933 = 1789569660 := by norm_num

#print axioms one_exception
#print axioms relation_identifies
#print axioms no_affine_relation
#print axioms subtract_columns
#print axioms square_factor
#print axioms square_factor_without_base
#print axioms weighted_roots
#print axioms production_counts
end ProximityGap.RotatedAgreementMultiplicity
