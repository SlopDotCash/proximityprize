/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
# Many polynomial trajectories from subsets of poles

For a fixed grid A take P to be the product of its linear factors. A subset
T gives B, the corresponding subproduct, and a polynomial f with B f = P B'.
The recursion below clears the logarithmic derivative without dividing by
integers. At stage n it represents P^n B^(n) / B. Thus stage s+1 vanishes
for every s-subset, with the same differential equation for all subsets.
-/

noncomputable section
namespace ProximityGap.ManyTrajectories

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Monic polynomial with the specified simple zeros. -/
def poles (A : Finset F) : F[X] := ∏ a ∈ A, (X - C a)

/-- Sum of the simple partial fractions indexed by T after clearing P. -/
def word [DecidableEq F] (A T : Finset F) : F[X] := ∑ a ∈ T, poles (A.erase a)

theorem poles_degree (A : Finset F) : (poles A).natDegree = A.card :=
  natDegree_finsetProd_X_sub_C_eq_card A id

theorem poles_ne_zero (A : Finset F) : poles A ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a

theorem poles_eval (A : Finset F) (x : F) : (poles A).eval x = 0 ↔ x ∈ A := by
  simp [poles, eval_prod, prod_eq_zero_iff, sub_eq_zero]

theorem word_degree [DecidableEq F] {A T : Finset F} (hT : T ⊆ A) :
    (word A T).natDegree ≤ A.card - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro a ha
  rw [poles_degree, card_erase_of_mem (hT ha)]

theorem word_eval [DecidableEq F] {A T : Finset F} {x : F} (hx : x ∈ A) :
    (word A T).eval x ≠ 0 ↔ x ∈ T := by
  rw [word, eval_finsetSum]
  have h (a : F) (ha : a ≠ x) : (poles (A.erase a)).eval x = 0 :=
    (poles_eval _ _).mpr (mem_erase.mpr ⟨Ne.symm ha, hx⟩)
  by_cases ht : x ∈ T
  · rw [sum_eq_single_of_mem x ht (fun a _ ha => h a ha), ne_eq, poles_eval]
    simp [ht]
  · rw [sum_eq_zero (fun a ha => h a (fun he => ht (he ▸ ha)))]
    simp [ht]

theorem count [DecidableEq F] (A : Finset F) (s : ℕ) :
    ((powersetCard s A).image (word A)).card = A.card.choose s := by
  rw [card_image_of_injOn, card_powersetCard]
  intro T hT U hU he
  have ht := (mem_powersetCard.mp hT).1
  have hu := (mem_powersetCard.mp hU).1
  ext a
  by_cases ha : a ∈ A
  · rw [← word_eval (T := T) ha, ← word_eval (T := U) ha, he]
  · exact iff_of_false (fun h => ha (ht h)) (fun h => ha (hu h))

theorem log_derivative [DecidableEq F] {A T : Finset F} (hT : T ⊆ A) :
    word A T * poles T = poles A * derivative (poles T) := by
  have he (U : Finset F) (a : F) (ha : a ∈ U) :
      poles (U.erase a) * (X - C a) = poles U :=
    prod_erase_mul U (fun b => X - C b) ha
  have hd : derivative (poles T) = ∑ a ∈ T, poles (T.erase a) := by
    simp [poles, derivative_prod_finset]
  rw [hd, word, sum_mul, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← he T a ha, ← he A a (hT ha)]
  ring

/-- Successively clear the derivatives of B using B f = P B'. -/
def flow (P f : F[X]) : ℕ → F[X]
  | 0 => 1
  | n + 1 => P * derivative (flow P f n) + (f - (n : F[X]) * derivative P) * flow P f n

theorem flow_mul {P f B : F[X]} (h : f * B = P * derivative B) (n : ℕ) :
    flow P f n * B = P ^ n * derivative^[n] B := by
  induction n with
  | zero => simp [flow]
  | succ n ih =>
    have hd := congrArg derivative ih
    rw [derivative_mul, derivative_mul, derivative_pow, C_eq_natCast] at hd
    have hpow : P * ((n : F[X]) * P ^ (n - 1)) = (n : F[X]) * P ^ n := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [flow, Function.iterate_succ_apply']
    calc
      _ = P * (derivative (flow P f n) * B + flow P f n * derivative B) -
          (n : F[X]) * derivative P * (flow P f n * B) := by
        rw [add_mul, show (f - (n : F[X]) * derivative P) * flow P f n * B =
          flow P f n * (f * B) - (n : F[X]) * derivative P * (flow P f n * B) by ring, h]
        ring
      _ = _ := by
        rw [hd, ih, mul_add, ← mul_assoc, ← mul_assoc, hpow, pow_succ]
        ring

theorem solves [DecidableEq F] {A T : Finset F} (hT : T ⊆ A) :
    flow (poles A) (word A T) (T.card + 1) = 0 := by
  have h := flow_mul (log_derivative hT) (T.card + 1)
  rw [iterate_derivative_eq_zero (by rw [poles_degree]; exact Nat.lt_succ_self _), mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (poles_ne_zero T)

/-- Ordinary-jet form of the m-th derivative of stage n+1. The recursion
expands the product rule with all derivatives of P regarded as coefficients. -/
def form {R : Type*} [CommRing R] (p y : ℕ → R) : ℕ → ℕ → R
  | 0, m => y m
  | n + 1, m => ∑ i ∈ range (m + 1), (m.choose i : R) *
      (p (m - i) * form p y n (i + 1) +
        (y (m - i) - (↑(n + 1 : ℕ) : R) * p (m - i + 1)) * form p y n i)

/-- Evaluate the ordinary-jet form on actual polynomials. -/
theorem form_flow (P f : F[X]) (n m : ℕ) :
    form (fun a => derivative^[a] P) (fun a => derivative^[a] f) n m =
      derivative^[m] (flow P f (n + 1)) := by
  induction n generalizing m with
  | zero => simp [form, flow]
  | succ n ih =>
    rw [form, flow, iterate_map_add, iterate_derivative_mul, iterate_derivative_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [ih, iterate_derivative_sub, iterate_derivative_natCast_mul, mul_add,
      Function.iterate_succ_apply, nsmul_eq_mul]

/-- For fixed lower jets the equation is affine in the last variable,
with nonzero slope P^n for P nonzero. It ignores all still higher jets. -/
theorem form_last {R : Type*} [CommRing R] (p y z : ℕ → R) (n m : ℕ)
    (h : ∀ i < n + m, y i = z i) :
    form p y n m - form p z n m = p 0 ^ n * (y (n + m) - z (n + m)) := by
  induction n generalizing m with
  | zero => simp [form]
  | succ n ih =>
    have same (i : ℕ) (hi : n + i < n + 1 + m) : form p y n i = form p z n i := by
      apply sub_eq_zero.mp
      rw [ih i (fun k hk => h k (hk.trans hi)), h _ hi, sub_self, mul_zero]
    rw [form, form, ← sum_sub_distrib, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
    · rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
        same m (by omega), h 0 (by omega), add_sub_add_right_eq_sub, ← mul_sub,
        ih (m + 1) (fun k hk => h k (by omega)), pow_succ', mul_assoc,
        show n + (m + 1) = n + 1 + m by omega]
    · intro i hi hne
      have hi' := mem_range.mp hi
      rw [same i (by omega), same (i + 1) (by omega), h (m - i) (by omega), sub_self]

/-- One differential equation in formal jet coordinates, with coefficients
in the polynomial ring. The second index is only used during recursion. -/
def equation (P : F[X]) (s m : ℕ) : MvPolynomial ℕ (F[X]) :=
  form (fun i => MvPolynomial.C (derivative^[i] P)) MvPolynomial.X s m

theorem equation_eval (P : F[X]) (y : ℕ → F[X]) (s m : ℕ) :
    MvPolynomial.eval y (equation P s m) = form (fun i => derivative^[i] P) y s m := by
  unfold equation
  induction s generalizing m with
  | zero => simp [form]
  | succ s ih =>
    rw [form, form, map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul, map_add, map_sub, map_natCast, MvPolynomial.eval_X,
      MvPolynomial.eval_C, ih]

/-- The jet degree is bounded independently of the number of available poles. -/
theorem equation_degree (P : F[X]) (s m : ℕ) :
    (equation P s m).totalDegree ≤ s + 1 := by
  have hcast (k : ℕ) : (k : MvPolynomial ℕ (F[X])).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C : F[X] →+* MvPolynomial ℕ (F[X])),
      MvPolynomial.totalDegree_C]
  unfold equation
  induction s generalizing m with
  | zero => simp [form]
  | succ s ih =>
    rw [form]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [hcast, Nat.zero_add]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, Nat.zero_add]
      exact (ih _).trans (Nat.le_succ _)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [Nat.add_comm (s + 1) 1]
      apply Nat.add_le_add _ (ih _)
      apply (MvPolynomial.totalDegree_sub _ _).trans
      refine max_le (MvPolynomial.totalDegree_X _).le ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      rw [hcast, MvPolynomial.totalDegree_C]
      decide

/-- Every word in the binomial-size family solves the same regular equation. -/
theorem family (A : Finset F) (s : ℕ) :
    ∃ W : Finset F[X], W.card = A.card.choose s ∧
      ∀ f ∈ W, f.natDegree ≤ A.card - 1 ∧
        MvPolynomial.eval (fun i => derivative^[i] f) (equation (poles A) s 0) = 0 := by
  classical
  refine ⟨_, count A s, ?_⟩
  intro f hf
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hf
  obtain ⟨hsub, he⟩ := mem_powersetCard.mp hT
  refine ⟨word_degree hsub, ?_⟩
  rw [equation_eval, form_flow, ← he, solves hsub]
  rfl

/-- The difference at fixed lower jets is the last increment multiplied
by the nonzero polynomial P^s. -/
theorem regular (A : Finset F) (s : ℕ) (y z : ℕ → F[X]) (h : ∀ i < s, y i = z i) :
    poles A ^ s ≠ 0 ∧
    MvPolynomial.eval y (equation (poles A) s 0) -
      MvPolynomial.eval z (equation (poles A) s 0) = poles A ^ s * (y s - z s) := by
  refine ⟨pow_ne_zero _ (poles_ne_zero _), ?_⟩
  rw [equation_eval, equation_eval]
  exact form_last _ y z s 0 h

/-- Linearization of the flow recursion. Differentiate only f in the
direction v, leaving P fixed. -/
def tangent (P f v : F[X]) : ℕ → F[X]
  | 0 => 0
  | n + 1 => P * derivative (tangent P f v n) +
      (f - (n : F[X]) * derivative P) * tangent P f v n + v * flow P f n

/-- At a zero of P the recurrence becomes a product of linear factors. -/
theorem flow_eval {P : F[X]} {a : F} (ha : P.eval a = 0) (f : F[X]) (n : ℕ) :
    (flow P f n).eval a = ∏ i ∈ range n, (f.eval a - (i : F) * P.derivative.eval a) := by
  induction n with
  | zero => simp [flow]
  | succ n ih => simp [flow, ha, ih, prod_range_succ, mul_comm]

private theorem simple {P f v : F[X]} {a : F} (ha : P.eval a = 0)
    (hd : P.derivative.eval a ≠ 0) {p : ℕ} [CharP F p] (n : ℕ) (hn : n ≤ p)
    (hf : (flow P f n).eval a = 0) (hv : (tangent P f v n).eval a = 0) :
    v.eval a = 0 := by
  induction n with
  | zero => simp [flow] at hf
  | succ n ih =>
    simp only [flow, eval_add, eval_mul, eval_sub, eval_natCast, ha, zero_mul, zero_add] at hf
    simp only [tangent, eval_add, eval_mul, eval_sub, eval_natCast, ha, zero_mul, zero_add] at hv
    by_cases he : f.eval a - (n : F) * P.derivative.eval a = 0
    · rw [he, zero_mul, zero_add] at hv
      apply (mul_eq_zero.mp hv).resolve_right
      rw [flow_eval ha, prod_eq_zero_iff]
      rintro ⟨i, hi, he'⟩
      have hi' := mem_range.mp hi
      have hc := mul_right_cancel₀ hd ((sub_eq_zero.mp he').symm.trans (sub_eq_zero.mp he))
      apply hi'.ne
      apply CharP.natCast_injOn_Iio F p _ _ hc
      · exact hi'.trans_le ((Nat.le_succ n).trans hn)
      · exact hn
    · have hprev := (mul_eq_zero.mp hf).resolve_left he
      rw [hprev, mul_zero, add_zero] at hv
      exact ih ((Nat.le_succ n).trans hn) hprev ((mul_eq_zero.mp hv).resolve_left he)

/-- The linearized recurrence at any solution has no nonzero polynomial
direction of degree below the grid size when the factors are distinct. -/
theorem isolated (A : Finset F) {p s : ℕ} [CharP F p] (hs : s < p)
    (f v : F[X]) (hdeg : v.natDegree < A.card)
    (hf : flow (poles A) f (s + 1) = 0) (hv : tangent (poles A) f v (s + 1) = 0) :
    v = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' v A ?_ hdeg
  intro a ha
  have hd : derivative (poles A) = word A A := by
    simp [poles, word, derivative_prod_finset]
  refine simple (p := p) (f := f) (v := v) ((poles_eval A a).mpr ha) ?_ (s + 1) hs ?_ ?_
  · rw [hd]
    exact (word_eval ha).mpr ha
  · rw [hf, eval_zero]
  · rw [hv, eval_zero]

#print axioms isolated
#print axioms family
#print axioms regular
#print axioms equation_degree
#print axioms form_last
#print axioms form_flow
#print axioms count
#print axioms solves
end ProximityGap.ManyTrajectories
