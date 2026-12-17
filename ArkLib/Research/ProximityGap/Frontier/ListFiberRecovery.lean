/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Recovering a common quotient from nearly full agreement fibres

Clear the missed sites inside a union of selected fibres by an error locator
E. If ER is divisible by the full locator L, then ER/L differs from EH by a
polynomial of degree below deg E, where H is the common high part. The low
part fixes this discrepancy as a rational function for a whole list.
-/

set_option autoImplicit false
namespace ProximityGap.ListFiberRecovery
open Polynomial
variable {K : Type*} [Field K]

/-- The top block of the residual determines the polynomial part. -/
theorem high_part (E R L Q H : K[X]) (hl : L ≠ 0)
    (div : E * R = L * Q)
    (high : R - L * H = 0 ∨ (R - L * H).natDegree < L.natDegree) :
    Q - E * H = 0 ∨ (Q - E * H).natDegree < E.natDegree := by
  have e : L * (Q - E * H) = E * (R - L * H) := by
    rw [mul_sub, ← div]
    ring
  by_cases hz : Q - E * H = 0
  · exact Or.inl hz
  right
  rcases high with h | h
  · rw [h, mul_zero] at e
    exact (hz ((mul_eq_zero.mp e).resolve_left hl)).elim
  have b := natDegree_mul_le (p := E) (q := R - L * H)
  rw [← e, natDegree_mul hl hz] at b
  omega

/-- The common low block and constant coefficient give a congruence
for Q without dividing polynomials modulo the block. -/
theorem low_part (M E R L Q G : K[X]) (c : K)
    (div : E * R = L * Q)
    (low : M ∣ R - G) (constant : M ∣ L - C c) :
    M ∣ C c * Q - E * G := by
  have a := dvd_mul_of_dvd_right low E
  have b := dvd_mul_of_dvd_left constant Q
  convert dvd_sub a b using 1
  rw [mul_sub, div]
  ring

/-- Padé uniqueness across two supports. The two missed-site counts
may differ. Their sum need only fit within the common low block. -/
theorem unique_ratio (M H G E F Q S : K[X]) (c : K) (hc : c ≠ 0)
    (qhi : Q - E * H = 0 ∨ (Q - E * H).natDegree < E.natDegree)
    (shi : S - F * H = 0 ∨ (S - F * H).natDegree < F.natDegree)
    (qlo : M ∣ C c * Q - E * G)
    (slo : M ∣ C c * S - F * G)
    (size : E.natDegree + F.natDegree ≤ M.natDegree)
    (pos : 0 < M.natDegree) :
    F*Q = E*S := by
  have eq : C c * (F*Q - E*S) =
      F * (C c * Q - E*G) - E * (C c * S - F*G) := by ring
  have hdiv : M ∣ C c * (F*Q - E*S) :=
    eq.symm ▸ dvd_sub (dvd_mul_of_dvd_right qlo F) (dvd_mul_of_dvd_right slo E)
  have lo (A B : K[X]) (hs : B = 0 ∨ B.natDegree < (M.natDegree - A.natDegree)) :
      (A * B).natDegree < M.natDegree := by
    rcases hs with e | h
    · simpa [e] using pos
    have := natDegree_mul_le (p := A) (q := B)
    omega
  have hq : (F*(Q-E*H)).natDegree < M.natDegree :=
    lo _ _ (qhi.imp_right fun _ => by omega)
  have hr : (E*(S-F*H)).natDegree < M.natDegree :=
    lo _ _ (shi.imp_right fun _ => by omega)
  have hlt : (F*Q - E*S).natDegree < M.natDegree := by
    rw [show F*Q - E*S = F*(Q-E*H) - E*(S-F*H) by ring]
    exact (natDegree_sub_le ..).trans_lt (max_lt hq hr)
  by_contra bad
  have nz := mul_ne_zero (C_ne_zero.mpr hc) (sub_ne_zero.mpr bad)
  have ub := natDegree_le_of_dvd hdiv nz
  have bd := natDegree_mul_le (p := C c) (q := F*Q - E*S)
  rw [natDegree_C, zero_add] at bd
  exact (not_lt.mpr (ub.trans bd)) hlt

#print axioms high_part
#print axioms low_part
#print axioms unique_ratio
end ProximityGap.ListFiberRecovery
