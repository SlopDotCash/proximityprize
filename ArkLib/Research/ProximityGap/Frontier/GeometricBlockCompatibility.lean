/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Three-block polynomial compatibility

A rotation Casoratian has zero constant and top coefficients. Three summands
with disjoint consecutive root blocks supply more roots than its degree.
This proves a full column rank certificate for low-degree block multiples.
The elementary rotation-rigidity proof is reproduced from the frozen
TwistedNormFibreDescent module, with attribution, to avoid a new dependency
on an unbuilt handoff. No global list-size bound is asserted.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ProximityGap.GeometricBlockCompatibility
variable {F : Type*} [Field F]

/-- Rotation of a polynomial by a scalar. -/
def rot (z : F) (P : F[X]) : F[X] := P.comp (C z * X)

@[simp] theorem rot_eval (z x : F) (P : F[X]) :
    (rot z P).eval x = P.eval (z*x) := by simp [rot]

theorem rot_degree (z : F) (P : F[X]) : (rot z P).natDegree ≤ P.natDegree := by
  exact natDegree_comp_le.trans (by
    have h : (C z * X : F[X]).natDegree ≤ 1 :=
      (natDegree_mul_le).trans (by simp)
    simpa using Nat.mul_le_mul_left P.natDegree h)

theorem rot_ne_zero {z : F} (hz : z ≠ 0) {P : F[X]} (hp : P ≠ 0) : rot z P ≠ 0 := by
  intro h
  have hc := congrArg (fun Q : F[X] => Q.coeff P.natDegree) h
  simp only [rot, comp_C_mul_X_coeff, coeff_zero, coeff_natDegree] at hc
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hz) hc

private theorem degree_eq_of_cross {b : F} (hb : b ≠ 0) {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) {D : ℕ} (hdp : P.natDegree ≤ D)
    (hdq : Q.natDegree ≤ D)
    (hinj : Set.InjOn (fun j : ℕ => b^j) (Set.Iic D))
    (heq : rot b P * Q = rot b Q * P) : P.natDegree = Q.natDegree := by
  have hd : (C b * X : F[X]).natDegree ≠ 0 := by simp [hb]
  have hl := congrArg Polynomial.leadingCoeff heq
  simp only [rot, leadingCoeff_mul, leadingCoeff_comp hd, leadingCoeff_X,
    leadingCoeff_C, mul_one] at hl
  have hpq : P.leadingCoeff * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have powers : b^P.natDegree = b^Q.natDegree := by
    apply mul_left_cancel₀ hpq
    linear_combination hl
  exact hinj hdp hdq powers

/-- A low-degree rational function invariant under a rotation of sufficiently
large order is constant. This is proved with leading coefficients, without
an extension field or a rational-function assumption. -/
theorem proportional_of_cross {b : F} (hb : b ≠ 0) {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) {D : ℕ} (hdp : P.natDegree ≤ D)
    (hdq : Q.natDegree ≤ D)
    (hinj : Set.InjOn (fun j : ℕ => b^j) (Set.Iic D))
    (heq : rot b P * Q = rot b Q * P) : ∃ c : F, P = C c * Q := by
  have hd := degree_eq_of_cross hb hp hq hdp hdq hinj heq
  let c := P.leadingCoeff / Q.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (leadingCoeff_ne_zero.mpr hq)
  have hdeg : P.degree = (C c * Q).degree := by
    rw [degree_C_mul hc]
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq, hd]
  have hlc : P.leadingCoeff = (C c * Q).leadingCoeff := by
    simp [c, leadingCoeff_mul, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq)]
  have hless : (P-C c*Q).degree < Q.degree := by
    simpa [degree_C_mul hc] using degree_sub_lt_right hdeg (mul_ne_zero
      (C_ne_zero.mpr hc) hq) hlc
  have zero : P-C c*Q = 0 := by
    by_contra hn
    have hnat : (P-C c*Q).natDegree < Q.natDegree :=
      natDegree_lt_natDegree hn hless
    have cross : rot b (P-C c*Q)*Q = rot b Q*(P-C c*Q) := by
      simp only [rot, sub_comp, mul_comp, C_comp]
      change (P.comp (C b*X)-C c*Q.comp (C b*X))*Q = _
      dsimp [rot] at heq
      linear_combination heq
    have same := degree_eq_of_cross hb hn hq (hnat.le.trans hdq) hdq hinj cross
    omega
  exact ⟨c, sub_eq_zero.mp zero⟩

/-- The two-by-two rotation determinant. -/
def cas (z : F) (P Q : F[X]) : F[X] := P*rot z Q-Q*rot z P

/-- Both the constant and the maximal possible coefficient cancel. -/
theorem cas_top (z : F) (P Q : F[X]) (M : ℕ)
    (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ M) :
    (cas z P Q).natDegree ≤ 2*M ∧ (cas z P Q).coeff (2*M)=0 ∧
    (cas z P Q).eval 0=0 := by
  have hp := (rot_degree z P).trans hP
  have hq := (rot_degree z Q).trans hQ
  refine ⟨?_, ?_, ?_⟩
  · exact (natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  · change (P*rot z Q).coeff (2*M)-(Q*rot z P).coeff (2*M)=0
    rw [show 2*M=M+M by omega, coeff_mul_add_eq_of_natDegree_le hP hq,
      coeff_mul_add_eq_of_natDegree_le hQ hp]
    simp only [rot, comp_C_mul_X_coeff]
    ring
  · simp [cas, rot]; ring

/-- With enough paired roots, three summands have zero rotation determinant.
The root set may include zero, which is always a determinant root. -/
theorem cas_zero_of_three_roots [DecidableEq F] (z : F) (P Q R : F[X])
    (M : ℕ) (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ M)
    (hsum : P + Q+R=0) (S : Finset F) (hsize : 2 * M ≤ S.card)
    (hroots : ∀ x ∈ S, x = 0 ∨
      (P.eval x = 0 ∧ P.eval (z * x) = 0) ∨
      (Q.eval x = 0 ∧ Q.eval (z * x) = 0) ∨
      (R.eval x = 0 ∧ R.eval (z * x) = 0)) : cas z P Q=0 := by
  by_contra hn
  obtain ⟨hd, hc, hz⟩ := cas_top z P Q M hP hQ
  have hlt : (cas z P Q).natDegree < 2*M := by
    have hne : (cas z P Q).natDegree ≠ 2*M := by
      intro he
      have : (cas z P Q).coeff (cas z P Q).natDegree = (cas z P Q).leadingCoeff :=
        coeff_natDegree
      rw [he, hc] at this
      exact (leadingCoeff_ne_zero.mpr hn) this.symm
    omega
  apply hn
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    (degree_le_natDegree.trans_lt (by exact_mod_cast hlt.trans_le hsize))
  intro x hx
  rcases hroots x hx with h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · simpa [h] using hz
  · simp [cas, rot_eval, h, h']
  · simp [cas, rot_eval, h, h']
  · have he := congrArg (fun A : F[X] => A.eval x) hsum
    have he' := congrArg (fun A : F[X] => A.eval (z*x)) hsum
    simp only [eval_add, eval_zero, h, h', add_zero] at he he'
    simp only [cas, eval_sub, eval_mul, rot_eval]
    linear_combination Q.eval (z*x)*he-Q.eval x*he'

/-- A universal paired-root budget for a genuinely two-dimensional triple.
No block shape or coprimality is assumed. Applied after removing common hits,
this bounds internal rotation edges in the three pair-only agreement sets. -/
theorem three_root_budget [DecidableEq F] (z : F) (hz : z ≠ 0)
    (P Q R : F[X]) (M : ℕ) (hP : P.natDegree ≤ M) (hQ : Q.natDegree ≤ M)
    (hp : P ≠ 0) (hq : Q ≠ 0)
    (hind : ¬ ∃ c : F, P=C c*Q)
    (hinj : Set.InjOn (fun j : ℕ => z^j) (Set.Iic M))
    (hsum : P+Q+R=0) (S : Finset F)
    (hroots : ∀ x ∈ S, x=0 ∨
      (P.eval x=0 ∧ P.eval (z*x)=0) ∨
      (Q.eval x=0 ∧ Q.eval (z*x)=0) ∨
      (R.eval x=0 ∧ R.eval (z*x)=0)) : S.card < 2*M := by
  by_contra! hlarge
  have hc := cas_zero_of_three_roots z P Q R M hP hQ hsum S hlarge hroots
  have he : rot z P*Q=rot z Q*P := by
    dsimp [cas] at hc
    linear_combination -hc
  exact hind (proportional_of_cross hz hp hq hP hQ hinj he)

/-- Coprime blocks prevent any nonzero proportional low-cofactor multiples. -/
theorem nonzero_cas_of_coprime (z : F) (hz : z ≠ 0)
    (P Q A B : F[X]) (M : ℕ) (hcop : IsCoprime P Q)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : A.natDegree < Q.natDegree)
    (hb : B.natDegree < P.natDegree)
    (hAP : (A * P).natDegree ≤ M) (hBQ : (B * Q).natDegree ≤ M)
    (hinj : Set.InjOn (fun j : ℕ => z^j) (Set.Iic M))
    : cas z (A*P) (B*Q) ≠ 0 := by
  intro hc
  have hap := mul_ne_zero hA hP
  have hbq := mul_ne_zero hB hQ
  have he : rot z (A*P)*(B*Q)=rot z (B*Q)*(A*P) := by
    dsimp [cas] at hc
    linear_combination -hc
  obtain ⟨c, heq⟩ := proportional_of_cross hz hap hbq hAP hBQ hinj he
  have hd : P ∣ C c*B*Q := by
    rw [mul_assoc]
    rw [← heq]
    exact dvd_mul_left _ _
  have hpdiv : P ∣ C c*B := hcop.dvd_of_dvd_mul_right hd
  have hc0 : c ≠ 0 := by intro h; simp only [h, C_0, zero_mul] at heq; exact hap heq
  have hdB : (C c*B).natDegree < P.natDegree := by simpa [natDegree_C_mul hc0] using hb
  exact False.elim ((mul_ne_zero (C_ne_zero.mpr hc0) hB)
    (eq_zero_of_dvd_of_natDegree_lt hpdiv hdB))

/-- Two coprime blocks admit no relation with smaller-degree coefficients. -/
theorem pair_no_relation (P Q A B : F[X]) (hcop : IsCoprime P Q)
    (hP : P ≠ 0) (hb : B.natDegree < P.natDegree)
    (he : A * P+B*Q=0) : A=0 ∧ B=0 := by
  have hd : P ∣ B*Q := by
    have hh : B*Q= -(A*P) := by linear_combination he
    rw [hh]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hB : B=0 := eq_zero_of_dvd_of_natDegree_lt
    (hcop.dvd_of_dvd_mul_right hd) hb
  rw [hB, zero_mul, add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_right hP, hB⟩

/-- A full column-rank certificate for three blocks with many internal
rotation edges. Concrete disjoint geometric intervals supply the root set. -/
theorem three_block_rank [DecidableEq F] (z : F) (hz : z ≠ 0)
    (P Q R A B Cc : F[X]) (b e : ℕ)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (_hR : R ≠ 0)
    (dP : P.natDegree = b) (dQ : Q.natDegree = b) (dR : R.natDegree = b)
    (hPQ : IsCoprime P Q) (hPR : IsCoprime P R) (hQR : IsCoprime Q R)
    (dA : A.natDegree ≤ e) (dB : B.natDegree ≤ e) (dC : Cc.natDegree ≤ e)
    (he : 2 * e+1 < b)
    (hinj : Set.InjOn (fun j : ℕ => z^j) (Set.Iic (b+e)))
    (S : Finset F) (hsize : 3*(b-1)+1 ≤ S.card)
    (hroots : ∀ x ∈ S, x=0 ∨
      (P.eval x=0 ∧ P.eval (z*x)=0) ∨
      (Q.eval x=0 ∧ Q.eval (z*x)=0) ∨
      (R.eval x=0 ∧ R.eval (z*x)=0))
    (hsum : A*P+B*Q+Cc*R=0) : A=0 ∧ B=0 ∧ Cc=0 := by
  have eb : e < b := by omega
  by_cases hA : A=0
  · rw [hA, zero_mul, zero_add] at hsum
    obtain ⟨hB,hC⟩ := pair_no_relation Q R B Cc hQR hQ (dQ ▸ dC.trans_lt eb) hsum
    exact ⟨hA,hB,hC⟩
  by_cases hB : B=0
  · rw [hB, zero_mul, add_zero] at hsum
    obtain ⟨hA',hC⟩ := pair_no_relation P R A Cc hPR hP (dP ▸ dC.trans_lt eb) hsum
    exact ⟨hA',hB,hC⟩
  have hAP : (A*P).natDegree ≤ b+e := natDegree_mul_le.trans (by omega)
  have hBQ : (B*Q).natDegree ≤ b+e := natDegree_mul_le.trans (by omega)
  have hn := nonzero_cas_of_coprime z hz P Q A B (b+e) hPQ hP hQ hA hB
    (dQ ▸ dA.trans_lt eb) (dP ▸ dB.trans_lt eb) hAP hBQ hinj
  apply False.elim
  apply hn
  apply cas_zero_of_three_roots z (A*P) (B*Q) (Cc*R) (b+e) hAP hBQ hsum S
    (by omega)
  intro x hx
  rcases hroots x hx with h | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (by simp [h,h']))
  · exact Or.inr (Or.inr (Or.inl (by simp [h,h'])))
  · exact Or.inr (Or.inr (Or.inr (by simp [h,h'])))

/-- Production end points for the exact three-block compatibility transition.
At e=g-2 the rank certificate applies; at e=g-1 dimensions force a relation. -/
theorem production_parameters :
    (578816246-536870911 : ℕ)=41945335 ∧
    (578814772-536870911 : ℕ)=41943861 ∧
    (549453955-536870911 : ℕ)=12583044 ∧
    3*41945335 ≤ (536870911 : ℕ) ∧
    3*41943861 ≤ (536870911 : ℕ) ∧
    3*12583044 ≤ (536870911 : ℕ) ∧
    536870911+3*41945335 < (2^30 : ℕ) ∧
    536870911+3*41943861 < (2^30 : ℕ) ∧
    536870911+3*12583044 < (2^30 : ℕ) := by norm_num

/-- Three pairwise-separated binary graphs have a large noncommon part. -/
theorem binary_three_support (a d w₁ w₂ w₃ : ℕ)
    (h : 2 * a=w₁ + w₂ + w₃) (h₁ : d ≤ w₁) (h₂ : d ≤ w₂) (h₃ : d ≤ w₃) :
    3*d ≤ 2*a := by omega

/-- The new determinant budget is automatic on the prior quadratic support
family, regardless of the placement of its sites or the chosen rotation. -/
theorem quadratic_family_survives (a g : ℕ)
    (ha : 100663296 ≤ a) (hg : g ≤ 41945335) : a ≤ 2*(a-g)-2 := by omega

/-- The binary distance and all three actual predecessor gaps fit that barrier. -/
theorem quadratic_barrier_parameters :
    3*(2^26 : ℕ)=2*100663296 ∧
    12583044 ≤ (41945335 : ℕ) ∧ 41943861 ≤ (41945335 : ℕ) := by norm_num

#print axioms binary_three_support
#print axioms quadratic_family_survives
#print axioms quadratic_barrier_parameters
#print axioms three_root_budget
#print axioms cas_top
#print axioms cas_zero_of_three_roots
#print axioms nonzero_cas_of_coprime
#print axioms pair_no_relation
#print axioms three_block_rank
#print axioms proportional_of_cross
#print axioms production_parameters
end ProximityGap.GeometricBlockCompatibility
