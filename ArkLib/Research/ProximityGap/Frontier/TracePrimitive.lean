/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceMultiplicity
import Mathlib.Algebra.Polynomial.Taylor

/-! # Contact of the primitive coefficient in the trace test

Recover a translated term of the actual coefficient polynomial at the
order of its content. The term detects the ordinate multiplicities of
the two groups of primitive factors. This gives the contact input of the
trace argument from the local length bound on translated terms.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceCentre

variable {K : Type*} [Field K]

/-- Multiplication by a factor nonzero at the point preserves the first
nonvanishing Taylor coefficient up to a nonzero scalar. -/
theorem content_term {c q : K[X]} {a : K} (hc : c ≠ 0) (hq : q.eval a ≠ 0) :
    (taylor a (c * q)).coeff (c.rootMultiplicity a) ≠ 0 := by
  obtain ⟨r, heq, hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd c hc a
  have hr' : r.eval a ≠ 0 := fun h => hr (dvd_iff_isRoot.mpr h)
  have ht : taylor a (X - C a) = X := by
    rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  have hx : c * q = (X - C a) ^ c.rootMultiplicity a * (r * q) := by
    rw [← mul_assoc, ← heq]
  rw [hx, taylor_mul, taylor_pow, ht]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero, eval_mul]
  exact mul_ne_zero hr' hq

/-- The mixed coefficient of parameter order given by the content and
ordinate order given by the specialized primitive part is nonzero. -/
theorem mixed_term {c : K[X]} {P R : K[X][X]} {a y : K}
    (hc : c ≠ 0) (hP : P.map (evalRingHom a) ≠ 0)
    (hR : R.map (evalRingHom a) ≠ 0) :
    (taylor a ((taylor (C y) (C c * (P * R))).coeff
      ((P.map (evalRingHom a)).rootMultiplicity y +
       (R.map (evalRingHom a)).rootMultiplicity y))).coeff (c.rootMultiplicity a) ≠ 0 := by
  rw [taylor_mul, taylor_C, coeff_C_mul]
  apply content_term hc
  have hPR : (P * R).map (evalRingHom a) ≠ 0 := by
    rw [Polynomial.map_mul]
    exact mul_ne_zero hP hR
  have hm := content_term (a := y) hPR (q := 1) (by simp)
  rw [mul_one] at hm
  rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero hP hR)] at hm
  have he (j : ℕ) : ((taylor (C y) (P * R)).coeff j).eval a =
      (taylor y (P.map (evalRingHom a) * R.map (evalRingHom a))).coeff j := by
    have heq := congrArg (fun f : K[X] => f.coeff j)
      (map_taylor (P * R) (C y) (evalRingHom a))
    simpa only [coeff_map, coe_evalRingHom, eval_C, Polynomial.map_mul] using heq
  rw [he]
  exact hm

/-- The third local length estimate after deducting the removed
primitive factors. No bound on the degree of either group is needed. -/
theorem primitive_contact {c : K[X]} {P R : K[X][X]} {a y : K} {g : ℕ}
    (hc : c ≠ 0) (hP : P.map (evalRingHom a) ≠ 0)
    (hR : R.map (evalRingHom a) ≠ 0)
    (hband : ∀ u j : ℕ,
      (taylor a ((taylor (C y) (C c * (P * R))).coeff j)).coeff u ≠ 0 →
      g + 9 ≤ ceiling u + j) :
    (g - (R.map (evalRingHom a)).rootMultiplicity y) + 9 ≤
      ceiling (c.rootMultiplicity a) + (P.map (evalRingHom a)).rootMultiplicity y := by
  have hb := hband _ _ (mixed_term (y := y) hc hP hR)
  have hl : 9 ≤ ceiling (c.rootMultiplicity a) := by
    unfold ceiling
    split <;> omega
  omega

/-- The content charge over the marked grid never exceeds the scalar degree. -/
theorem content_charge (S : Finset K) (c : K[X]) :
    ∑ a ∈ S, c.rootMultiplicity a ≤ c.natDegree := by
  classical
  have h : ∀ a ∈ c.roots, a ∈ S ∪ c.roots.toFinset :=
    fun a ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha)
  calc
    _ = ∑ a ∈ S, c.roots.count a := by simp only [count_roots]
    _ ≤ ∑ a ∈ S ∪ c.roots.toFinset, c.roots.count a :=
      sum_le_sum_of_subset_of_nonneg (subset_union_left) (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card c.roots := Multiset.sum_count_eq_card h
    _ ≤ c.natDegree := card_roots' c

/-- Apply the trace test to the actual coefficient polynomial. The final input
is the tight contact sum after the weighted costs of the removed factors.
The proof obtains the missing sites, local trace penalty and content charge
from the polynomial data. -/
theorem second_moment_of_coefficient {S I : Finset K}
    {P R : K[X][X]} {c f : K[X]} {y : K → K}
    {p : K → ℝ} {g : K → ℕ} {F : ℕ} {E U : ℝ}
    (hn : S.card = 1073741824)
    (hsched : (I.card = 723236450 ∧ U = 4200000) ∨
      (I.card = 723235525 ∧ U = 5000000))
    (hI : I ⊆ S) (hf : f.natDegree ≤ 536870911)
    (h9 : (P.coeff 9).natDegree ≤ F) (h8 : (P.coeff 8).natDegree ≤ 536870911 + F)
    (hne : discrepancy P f ≠ 0) (hhit : ∀ a ∈ I, f.eval a = y a)
    (hP : P.natDegree ≤ 9) (hc : c ≠ 0)
    (hprim : ∀ a ∈ S, P.map (evalRingHom a) ≠ 0)
    (hrem : ∀ a ∈ S, R.map (evalRingHom a) ≠ 0)
    (hp : ∀ a ∈ S, 0 ≤ p a ∧ p a ≤ 1)
    (hband : ∀ a ∈ S, ∀ u j : ℕ,
      (taylor a ((taylor (C (y a)) (C c * (P * R))).coeff j)).coeff u ≠ 0 →
      g a + 9 ≤ ceiling u + j)
    (hm : ∑ a ∈ S, p a = (I.card : ℝ))
    (hheight : (c.natDegree : ℝ) + F ≤ E) (hE : E ≤ 536870911 + 536000000)
    (htight : 14 * 536870911 + (I.card : ℝ) - 4 - U + E ≤
      ∑ a ∈ S, p a * (g a - (R.map (evalRingHom a)).rootMultiplicity (y a) : ℕ)) :
    453960 / 1000000 * (S.card : ℝ) < ∑ a ∈ S, (p a)^2 := by
  refine second_moment_of_multiplicity
    (g := fun a => g a - (R.map (evalRingHom a)).rootMultiplicity (y a))
    (h := fun a => c.rootMultiplicity a)
    hn hsched hI hf h9 h8 hne hhit hP hprim hp ?_ hm ?_ hE htight
  · exact fun a ha => primitive_contact hc (hprim a ha) (hrem a ha) (hband a ha)
  · have hu : (∑ a ∈ S, (c.rootMultiplicity a : ℝ)) ≤ c.natDegree := by
      exact_mod_cast content_charge S c
    linarith only [hu, hheight]

#print axioms second_moment_of_coefficient
#print axioms content_term
#print axioms mixed_term
#print axioms primitive_contact
#print axioms content_charge

end ProximityGap.TraceCentre
