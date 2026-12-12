/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceForward
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Contact charges on actual messages

For each hit, global forward contact forces a minimum order in the
evaluation of the shortest top coefficient at that message. This uses
the entire length table, including losses at positive parameter orders.
All messages violating the resulting degree test are among the ordinate
roots of a single bivariate polynomial. No factorization is necessary.
-/

set_option autoImplicit false

open Finset Polynomial

namespace ProximityGap.TraceBands.Forward

/-- Minimum of u+j consistent with the length inequality. After u = 8
the loss is zero, so no larger u can decrease this minimum. -/
def charge (r g : ℕ) : ℕ :=
  (range 9).inf' ⟨0, by decide⟩ fun u => max u (g + loss r u - r)

theorem charge_le {g r u j : ℕ} (h : g + loss r u ≤ j + r + u) :
    charge r g ≤ u + j := by
  unfold charge
  by_cases hu : u < 9
  · apply Finset.inf'_le_of_le _ (mem_range.mpr hu)
    exact max_le (by omega) (by omega)
  · have hz : loss r 8 = 0 := by
      unfold loss losses
      split <;> decide
    apply Finset.inf'_le_of_le _ (show 8 ∈ range 9 by decide)
    exact max_le (by omega) (by omega)

/-- Exact small-contact values for a length-six coefficient. In particular
a site of contact six costs two even though the coarse bound g-r is zero. -/
theorem charge_six : (List.range 13).map (charge 6) =
    [0,1,1,1,1,2,2,3,3,4,5,6,6] := by decide +kernel

variable {K : Type*} [Field K]

/-- Along any hit curve, a mixed-order threshold gives ordinary
parameter divisibility, including when evaluation is identically zero. -/
theorem hit_dvd {P : K[X][X]} {a y : K} {f : K[X]} {m : ℕ}
    (hf : f.eval a = y)
    (h : ∀ u j : ℕ, (taylor a ((taylor (C y) P).coeff j)).coeff u ≠ 0 → m ≤ u + j) :
    X ^ m ∣ taylor a (P.eval f) := by
  have hd : (X : K[X]) ∣ taylor a (f - C y) := by
    rw [X_dvd_iff, taylor_coeff_zero, eval_sub, eval_C, hf, sub_self]
  rw [← taylor_eval_sub (C y) P f, (taylor (C y) P).as_sum_range_C_mul_X_pow,
    eval_finsetSum, map_sum]
  apply Finset.dvd_sum
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, taylor_mul, taylor_pow]
  have hleft : X ^ (m - j) ∣ taylor a ((taylor (C y) P).coeff j) := by
    apply X_pow_dvd_iff.mpr
    intro u hu
    by_contra hn
    have := h u j hn
    omega
  apply dvd_trans (pow_dvd_pow X (show m ≤ (m - j) + j by omega))
  rw [pow_add]
  exact mul_dvd_mul hleft (pow_dvd_pow_of_dvd hd j)

theorem charge_le_order {B : Key → K[X][X]} {a y : K} {g : ℕ} {e : Key} {f : K[X]}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1)
    (hmin : ∀ b ∈ support, wt b = 8 → len b < len e → B b = 0)
    (hc : Contact B a y g) (hf : f.eval a = y) (hne : (B e).eval f ≠ 0) :
    charge (len e) g ≤ ((B e).eval f).rootMultiplicity a := by
  have hd : X ^ charge (len e) g ∣ taylor a ((B e).eval f) := by
    apply hit_dvd hf
    intro u j h
    exact charge_le (length_of_contact (u := u) (j := j) hchar hw hr hmin hc h)
  have hz := TraceCentre.content_term (a := a) hne (q := 1) (by simp)
  rw [mul_one] at hz
  by_contra! hlt
  exact hz (X_pow_dvd_iff.mp hd _ hlt)

/-- Evaluate at an actual message of bounded degree. -/
theorem eval_degree {P : K[X][X]} {f : K[X]} {D E : ℕ}
    (hf : f.natDegree ≤ D)
    (hp : ∀ j ≤ P.natDegree, (P.coeff j).natDegree + j * D ≤ E) :
    (P.eval f).natDegree ≤ E := by
  rw [P.as_sum_range_C_mul_X_pow, eval_finsetSum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [eval_mul, eval_C, eval_pow, eval_X]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left j hf) _).trans
    (hp j (Nat.le_of_lt_succ (mem_range.mp hj)))

/-- Each message can choose its own hit set. Every message exceeding the
charge budget is an ordinate root of the same coefficient polynomial. -/
theorem card_of_excess {B : Key → K[X][X]} {e : Key} {y : K → K}
    {g : K → ℕ} {L : Finset K[X]} {D E : ℕ}
    (hchar : (637560 : K) ≠ 0) (hw : wt e = 8) (hr : e.r ≤ 1)
    (hmin : ∀ b ∈ support, wt b = 8 → len b < len e → B b = 0)
    (hb : B e ≠ 0)
    (hp : ∀ j ≤ (B e).natDegree, ((B e).coeff j).natDegree + j * D ≤ E)
    (h : ∀ f ∈ L, f.natDegree ≤ D ∧ ∃ I : Finset K,
      (∀ a ∈ I, Contact B a (y a) (g a) ∧ f.eval a = y a) ∧
      E < ∑ a ∈ I, charge (len e) (g a)) :
    L.card ≤ (B e).natDegree := by
  by_contra! hlt
  apply hb
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ L _ hlt
  intro f hf
  obtain ⟨hd,I,hc,he⟩ := h f hf
  by_contra hne
  apply Nat.not_le.mpr he
  calc
    _ ≤ ∑ a ∈ I, ((B e).eval f).rootMultiplicity a := by
      apply sum_le_sum
      intro a ha
      exact charge_le_order hchar hw hr hmin (hc a ha).1 (hc a ha).2 hne
    _ ≤ _ := (TraceCentre.content_charge I _).trans (eval_degree hd hp)

#print axioms charge_six
#print axioms hit_dvd
#print axioms card_of_excess

end ProximityGap.TraceBands.Forward
