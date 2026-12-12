/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticMarks
import ArkLib.Research.ProximityGap.Frontier.TraceMessageCharge

/-! # Lower mark bound on a tight word

A nonroot message pays at most the weighted degree of the linear
factor product. Combining the resulting bound with tight contact
gives the exact lower estimate for the signed half-rate comparison.
-/

set_option autoImplicit false
open Finset Polynomial
namespace ProximityGap.NewtonSylvester
open TraceBands.Forward

variable {K : Type*} [Field K]

theorem TwoOrders.hit {L : K[X][X]} {a z : K} {b y : ℕ}
    (h : TwoOrders L a z b y) {f : K[X]} (hf : f.eval a = z) (hne : L.eval f ≠ 0) :
    b ≤ (L.eval f).rootMultiplicity a := by
  have hd : X ^ b ∣ taylor a (L.eval f) := by
    apply hit_dvd hf
    exact fun u j h' => (h.le (u := u) (j := j) h').1
  have hz := TraceCentre.content_term (a := a) hne (q := 1) (by simp)
  rw [mul_one] at hz
  by_contra! hlt
  exact hz (X_pow_dvd_iff.mp hd _ hlt)

theorem tight_marks (I J : Finset K) (z : K → K) (g l : K → ℕ)
    {L : K[X][X]} {P f : K[X]} {T U H E : ℕ}
    (hn : J.card = 723145000)
    (hl : ∀ a ∈ J, TwoOrders L a (z a) (l a) 0)
    (hdeg : ∀ j ≤ L.natDegree, (L.coeff j).natDegree + j*536870911 ≤ H)
    (hf : f.natDegree ≤ 536870911) (hne : L.eval f ≠ 0)
    (hhit : ∀ a ∈ J, f.eval a = z a)
    (htight : 1260015907 + 536870911*U + H + P.natDegree + E ≤
      (∑ a ∈ J, g a) + T) :
    8*(175298407 + 265691536*U + E + (∑ a ∈ I, P.rootMultiplicity a)) ≤
      (∑ a ∈ J, charge8 (g a) (l a) U) + 8*T := by
  have hsum : ∑ a ∈ J, l a ≤ H := by
    apply (sum_le_sum (s := J) fun a ha => (hl a ha).hit (hhit a ha) hne).trans
    exact (TraceCentre.content_charge J (L.eval f)).trans (eval_degree hf hdeg)
  have hw := sum_le_sum (s := J) fun a _ => show
      8*g a ≤ charge8 (g a) (l a) U + (8*l a+12+3*U) by unfold charge8; omega
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,hn] at hw
  have hv := TraceCentre.content_charge I P
  omega

#print axioms tight_marks
end ProximityGap.NewtonSylvester
