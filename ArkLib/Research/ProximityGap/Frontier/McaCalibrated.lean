/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Constraints on calibrated pole witnesses

The degree bound forces the locator quotient on any further complete
patch. A separate counting lemma accounts for the sites giving a
label-independent hit. The calibration and the estimates for each
derivative value must be established before applying these results.
-/

set_option autoImplicit false

namespace ProximityGap.McaCalibrated
open Polynomial

variable {F : Type*} [Field F]

/-- A polynomial of degree below that of the divisor is zero if it
is a multiple of that divisor. Apply this to the top coefficient block. -/
theorem forced_quotient {H R L D U T : F[X]}
    (small : H.natDegree + (R - L).natDegree < L.natDegree)
    (low : D.natDegree + U.natDegree < L.natDegree)
    (fold : H * R - D * U = L * T) :
    T = H ∧ D * U = H * (R - L) := by
  have eq : L * (T - H) = H * (R - L) - D * U := by
    rw [mul_sub, ← fold]
    ring
  have lt : (L * (T - H)).natDegree < L.natDegree := by
    rw [eq]
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (natDegree_mul_le.trans_lt small) (natDegree_mul_le.trans_lt low))
  have nz : L ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at low
    omega
  have h : T = H := by
    by_contra ne
    rw [natDegree_mul nz (sub_ne_zero.mpr ne)] at lt
    omega
  rw [h, sub_self, mul_zero] at eq
  exact ⟨h, (sub_eq_zero.mp eq.symm).symm⟩

/-- In the 131-fibre geometry the degree comparison yields divisibility
by the denominator, hence equality at its three anchors. Here H already
includes the scalar factor of the nonexceptional label. -/
theorem complete_patch {H R L D U : F[X]} {m : ℕ}
    (degL : L.natDegree = 131*m) (degH : H.natDegree < m)
    (cancel : (R - L).natDegree ≤ 130*m)
    (degD : D.natDegree ≤ 3*m) (degU : U.natDegree < 128*m)
    (coprime : IsCoprime D H) (support : L ∣ H * R - D * U) :
    D * U = H * (R - L) ∧ D ∣ R - L := by
  obtain ⟨T, hT⟩ := support
  have eq := (forced_quotient (by omega) (by omega) hT).2
  exact ⟨eq, coprime.dvd_of_dvd_mul_left ⟨U, eq.symm⟩⟩

/-- A site with exceptional incidence cannot improve the total once
the two palettes are comparable and the budget rules out tiny palettes. -/
theorem incidence {M g B x y t c r s : ℕ}
    (gain : 0 < g) (comparable : 1 ≤ c) (big : (c+1)*M*t ≤ B)
    (xy : x ≤ c*y) (yx : y ≤ c*x) (rm : r ≤ M) (sm : s ≤ M)
    (hits : g*(B+1) ≤ (M-r)*x + r*t + ((M-s)*y + s*t)) :
    g*(B+1) ≤ M*(x+y) := by
  have cost {u w : ℕ} (h : u ≤ M) :
      (M-u)*w + u*t ≤ M * max w t := by
    have e := Nat.sub_add_cancel h
    calc
      _ ≤ (M-u)*max w t + u*max w t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
          (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = _ := by rw [← add_mul, e]
  have bound := hits.trans (Nat.add_le_add (cost rm) (cost sm))
  rw [← mul_add] at bound
  have pos : B < g*(B+1) := by
    have h := Nat.mul_le_mul_right (B+1) gain
    omega
  have lt : (c+1)*t < max x t + max y t := by
    by_contra! h
    have bad := Nat.mul_le_mul_left M h
    rw [← mul_assoc, mul_comm M (c+1)] at bad
    omega
  have ct : t ≤ c*t := by simpa using Nat.mul_le_mul_right t comparable
  have l : t < x := by
    by_contra! h
    have := yx.trans (Nat.mul_le_mul_left c h)
    rw [max_eq_right h, add_mul, one_mul] at lt
    omega
  have r' : t < y := by
    by_contra! h
    have := xy.trans (Nat.mul_le_mul_left c h)
    rw [max_eq_right h, add_mul, one_mul] at lt
    omega
  rwa [max_eq_left l.le, max_eq_left r'.le] at bound

/-- At gain 21 even the parallel sites must respect the unadjusted
combined palette bound. The constant is the larger of the parity bounds. -/
theorem gain21 {B x y r s : ℕ}
    (budget : 2^126 ≤ B)
    (xy : x ≤ 500*y) (yx : y ≤ 500*x) (rm : r ≤ 2^22) (sm : s ≤ 2^22)
    (hits : 21*(B+1) ≤ (2^22-r)*x + r*(1+2^22*(517872369698230728791+1)) +
      ((2^22-s)*y + s*(1+2^22*(517872369698230728791+1)))) :
    21*(B+1) ≤ 2^22*(x+y) :=
  incidence (by decide) (by decide) (le_trans (by decide) budget) xy yx rm sm hits

#print axioms complete_patch
#print axioms gain21
end ProximityGap.McaCalibrated
