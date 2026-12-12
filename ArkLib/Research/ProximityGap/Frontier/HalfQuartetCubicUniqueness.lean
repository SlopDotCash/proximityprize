/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! # A private class determines the normalized cubic solution

The reconstruction in `half-quartet-exceptional-ratios.md` uses a common denominator
for the first and second elementary symmetric functions of the two rational targets.
Cancel the common locator before evaluating, so no derivative operation is needed.
-/
set_option autoImplicit false
namespace ProximityGap.HalfQuartetCubicUniqueness
open Polynomial Finset
variable {F : Type} [Field F]

/-- Cubing is injective if `2q-1` is a multiple of three. -/
theorem cube_injective [Fintype F] {d : ℕ} (hd : 3 * d = 2 * Fintype.card F - 1) :
    Function.Injective (fun x : F => x^3) := by
  have inv (x : F) : (x^3)^d = x := by
    rw [← pow_mul,hd]
    have hq := Fintype.card_pos (α := F)
    rw [show 2 * Fintype.card F - 1 = Fintype.card F + (Fintype.card F-1) by omega, pow_add,
      FiniteField.pow_card]
    by_cases hx : x = 0
    · simp [hx]
    rw [FiniteField.pow_card_sub_one_eq_one x hx, mul_one]
  exact Function.LeftInverse.injective (g := fun x : F => x^d) inv

/-- Specialize the reversible cube map to the order of the first challenge field. -/
theorem first_prime_cube [Fintype F]
    (hq : Fintype.card F = 365375409332725729550921208179070755120141565953) :
    Function.Injective (fun x : F => x^3) := by
  apply cube_injective (d := (2 * Fintype.card F - 1) / 3)
  rw [hq]

/-- The denominator-cleared cubic in the unknown polynomial and scalar. -/
noncomputable def cubic (P U V W Q : F[X]) (a : F) : F[X] :=
  U * Q^3 - V * C a * P * Q^2 + W * C a^2 * P^2 * Q

private theorem one_sample {P U V W Q : F[X]} {a b l x : F}
    (hn : P ≠ 0) (hx : P.eval x = 0) (hq : Q.eval x ≠ 0)
    (he : cubic P U V W (Q + P * C l) b = cubic P U V W Q a) :
    U.eval x * (3*l) = V.eval x * (b-a) := by
  let R := U * (3*C l*Q^2 + 3*P*(C l)^2*Q + P^2*(C l)^3) -
    V * (C b * (Q + P*C l)^2 - C a * Q^2) +
    W * P * ((C b)^2 * (Q + P*C l) - (C a)^2 * Q)
  have hz : P * R = 0 := by
    rw [← sub_eq_zero] at he
    unfold R
    unfold cubic at he
    linear_combination he
  have heval := congrArg (eval x) ((mul_eq_zero.mp hz).resolve_left hn)
  simp only [R,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_zero,eval_ofNat,hx,
    zero_mul,add_zero] at heval
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  linear_combination heval

/-- For fixed marks and private set, the normalized cubic has at most one solution.
Two samples with different target sums certify the final two-by-two determinant. -/
theorem unique (S : Finset F) (U V W Q R : F[X]) (a b : F)
    (hcube : Function.Injective (fun x : F => x^3)) (hthree : (3 : F) ≠ 0)
    (hdQ : Q.natDegree ≤ S.card) (hdR : R.natDegree ≤ S.card)
    (hu : ∀ x ∈ S, U.eval x ≠ 0) (hq : ∀ x ∈ S, Q.eval x ≠ 0)
    {x y : F} (hx : x ∈ S) (hy : y ∈ S)
    (hdet : U.eval x * V.eval y - U.eval y * V.eval x ≠ 0)
    (he : cubic (Lagrange.nodal S id) U V W R b = cubic (Lagrange.nodal S id) U V W Q a) :
    R = Q ∧ b = a := by
  classical
  let P : F[X] := Lagrange.nodal S id
  have hp : P ≠ 0 := Lagrange.nodal_ne_zero
  have hz (z : F) (h : z ∈ S) : P.eval z = 0 := Lagrange.eval_nodal_at_node (v := id) h
  have hag (z : F) (h : z ∈ S) : R.eval z = Q.eval z := by
    have e := congrArg (eval z) he
    change (cubic P U V W R b).eval z = (cubic P U V W Q a).eval z at e
    apply hcube
    simpa [cubic, hz z h, hu z h] using e
  have hdvd : P ∣ R-Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit
    · intro i hi
      exact dvd_iff_isRoot.mpr (by simpa [IsRoot,eval_sub] using sub_eq_zero.mpr (hag i hi))
  obtain ⟨L,hL⟩ := hdvd
  have hdeg : L.natDegree = 0 := by
    by_cases h : L = 0
    · simp [h]
    have bound := (natDegree_sub_le R Q).trans (max_le hdR hdQ)
    rw [hL, natDegree_mul hp h, show P.natDegree = S.card from Lagrange.natDegree_nodal] at bound
    omega
  let l := L.coeff 0
  have hR : R = Q + P*C l := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact hL.trans (congrArg (P * ·) (eq_C_of_natDegree_eq_zero hdeg))
  rw [hR] at he
  have ex := one_sample hp (hz x hx) (hq x hx) he
  have ey := one_sample hp (hz y hy) (hq y hy) he
  have hb : b = a := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hdet
    rw [mul_zero]
    linear_combination U.eval y * ex - U.eval x * ey
  subst b
  have hl : l = 0 := by
    rw [sub_self,mul_zero] at ex
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left (hu x hx))).resolve_left hthree
  exact ⟨by simpa [hl] using hR, rfl⟩

/-- A genuine pole prevents the sampled target sum from being constant. -/
theorem separating_samples (S : Finset F) (U V : F[X])
    (du : U.natDegree < S.card) (dv : V.natDegree < S.card)
    (hu : ∀ x ∈ S, U.eval x ≠ 0)
    {d : F} (hd : U.eval d = 0) (hv : V.eval d ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ S, U.eval x * V.eval y - U.eval y * V.eval x ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt du)
  refine ⟨x,hx,?_⟩
  by_contra! h
  have eq : C (U.eval x) * V = U * C (V.eval x) := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S Function.injective_id.injOn
    · apply degree_le_natDegree.trans_lt
      exact_mod_cast (show (C (U.eval x) * V).natDegree < S.card from
        (natDegree_C_mul_le ..).trans_lt dv)
    · apply degree_le_natDegree.trans_lt
      rw [mul_comm]
      exact_mod_cast (show (C (V.eval x) * U).natDegree < S.card from
        (natDegree_C_mul_le ..).trans_lt du)
    · intro y hy
      rw [eval_mul, eval_mul, eval_C, eval_C]
      exact sub_eq_zero.mp (h y hy)
  have hh := congrArg (eval d) eq
  rw [eval_mul, eval_mul, eval_C, eval_C, hd, zero_mul] at hh
  exact mul_ne_zero (hu x hx) hv hh

/-- At the first field size a single pole and degree bounds suffice for reconstruction.
The two distinct sampled target values need no separate certificate. -/
theorem first_prime_unique [Fintype F]
    (hc : Fintype.card F = 365375409332725729550921208179070755120141565953)
    (S : Finset F) (U V W Q R : F[X]) (a b : F)
    (hthree : (3 : F) ≠ 0) (hs : 2 < S.card)
    (du : U.natDegree ≤ 2) (dv : V.natDegree ≤ 2)
    (hdQ : Q.natDegree ≤ S.card) (hdR : R.natDegree ≤ S.card)
    (hu : ∀ x ∈ S, U.eval x ≠ 0) (hq : ∀ x ∈ S, Q.eval x ≠ 0)
    {d : F} (hd : U.eval d = 0) (hv : V.eval d ≠ 0)
    (he : cubic (Lagrange.nodal S id) U V W R b = cubic (Lagrange.nodal S id) U V W Q a) :
    R = Q ∧ b = a := by
  obtain ⟨_,hx,_,hy,hdet⟩ :=
    separating_samples S U V (du.trans_lt hs) (dv.trans_lt hs) hu hd hv
  exact unique S U V W Q R a b (first_prime_cube hc) hthree hdQ hdR hu hq hx hy hdet he

#print axioms first_prime_unique
#print axioms cube_injective
#print axioms first_prime_cube
#print axioms unique
end ProximityGap.HalfQuartetCubicUniqueness
