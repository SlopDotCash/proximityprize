/- Copyright (c) 2026 Proximity Prize Contributors.
SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Algebraic coefficient sections: cleared derivatives and the Taylor gap

Kernel-checked ingredients of algebraic-section-descent.md. The curve
normalization, height of the coefficient linear system, implicit substitution,
and the full MCA application remain written. No threshold theorem is asserted.
-/
set_option autoImplicit false
namespace ProximityGap.AlgebraicSectionDescent

variable {R : Type*} [CommRing R]

/-- Cancellation in the cleared derivative recurrence. No inverse of S occurs. -/
theorem cleared_step (d : Derivation ℤ R R) (S v : R) (t : ℕ) :
    S^2 * d (S^(2*t+1)*v) - ((2*t+1 : ℕ) : R)*S*d S*(S^(2*t+1)*v)
      = S^(2*t+3)*d v := by
  rw [d.leibniz, d.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one]
  ring

/-- Numerators evaluated along an actual trajectory. -/
noncomputable def cleared (d : Derivation ℤ R R) (S y : R) : ℕ → R
  | 0 => S*d y
  | t+1 => S^2*d (cleared d S y t) - ((2*t+1 : ℕ) : R)*S*d S*cleared d S y t

theorem cleared_eq (d : Derivation ℤ R R) (S y : R) (t : ℕ) :
    cleared d S y t = S^(2*t+1)*d^[t+1] y := by
  induction t with
  | zero => simp [cleared]
  | succ t ih =>
    rw [cleared, ih, cleared_step]
    rw [show 2*(t+1)+1 = 2*t+3 by omega]
    congr 1
    exact (Function.iterate_succ_apply' (f := (d : R → R)) (n := t+1) (x := y)).symm

/-- The implicit recurrence specializes to the cleared trajectory recurrence,
including at S=0; it uses only the first chain-rule equation. -/
theorem implicit_step (S fx nx ny sx sy v N r : R) (h : fx+S*v=0) :
    S^2*nx-S*fx*ny-r*N*(S*sx-fx*sy)
      = S^2*(nx+ny*v)-r*S*(sx+sy*v)*N := by
  linear_combination (r*N*sy-S*ny)*h

/-- Singular specializations are included: the conclusion does not assume S ≠ 0. -/
theorem cleared_vanishes (d : Derivation ℤ R R) (S y : R) (t : ℕ)
    (h : d^[t+1] y = 0) : cleared d S y t = 0 := by
  rw [cleared_eq, h, mul_zero]

variable {K : Type*} [Field K]

/-- The exact Taylor coefficient gap, with the characteristic guard made explicit. -/
theorem taylor_gap (f : PowerSeries K) {p k j : ℕ} [CharP K p]
    (hkj : k ≤ j) (hjp : j < p)
    (hz : (PowerSeries.derivative (R := K))^[k] f = 0) :
    PowerSeries.coeff j f = 0 := by
  have hn : (((j-k+1).ascFactorial k : ℕ) : K) ≠ 0 := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi he
    have hd := (CharP.cast_eq_zero_iff K p (j-k+1+i)).mp he
    have hi' : i < k := Finset.mem_range.mp hi
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (show j-k+1+i < p by omega)) hd
  have hh := PowerSeries.coeff_iterate_derivative f k (j-k)
  rw [hz] at hh
  simp only [map_zero, Nat.sub_add_cancel hkj] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hn

/-- Truncation gives the same coefficients through degree p-1. -/
theorem taylor_truncation (f : PowerSeries K) {p k : ℕ} [CharP K p]
    (hz : (PowerSeries.derivative (R := K))^[k] f = 0) :
    ∀ j < p, (PowerSeries.trunc k f).coeff j = PowerSeries.coeff j f := by
  intro j hj
  rw [PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · exact (taylor_gap f (Nat.le_of_not_gt h) hj hz).symm

/-- A residual of degree below the characteristic cannot vanish to that order. -/
theorem small_residual_zero (q : Polynomial K) (p : ℕ)
    (hdegree : q.natDegree < p) (horder : Polynomial.X^p ∣ q) : q = 0 := by
  apply Polynomial.eq_zero_of_dvd_of_natDegree_lt horder
  simpa using hdegree

/-- Exact growth of the Y degree of the implicit numerator. -/
theorem numerator_degree_step (j b : ℤ) :
    ((2*j-1)*(b-1)+1) + 2*(b-1) = (2*(j+1)-1)*(b-1)+1 := by ring

/-- Keep the triangular (Z,Y) cap in the Sylvester determinant. -/
theorem resultant_stair (j b h : ℤ) :
    b*((2*j-1)*h-2*j+2) + ((2*j-1)*(b-1)+1)*h
      - b*((2*j-1)*(b-1)+1)
    = h*((4*j-2)*b-2*j+2) - (2*j-1)*b^2 := by ring

/-- A nonzero scalar polynomial pays for all its labeled roots. -/
theorem scalar_root_budget (q : Polynomial K) (s : Finset K)
    (hq : q ≠ 0) (hz : ∀ z ∈ s, q.eval z = 0) : s.card ≤ q.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz'
  exact (Polynomial.mem_roots hq).mpr (hz z hz')

/-- Nonjointness supplies the last rank: a direction polynomial fitting
u1 on the full support would complete a joint explanation. -/
theorem direction_kernel_trivial (s : Finset K) (u1 : K → K) (D : ℕ)
    (hsize : D < s.card)
    (hnofit : ∀ q : Polynomial K, q.natDegree ≤ D → ¬ ∀ x ∈ s, q.eval x = u1 x)
    (v : Polynomial K) (t : K) (hv : v.natDegree ≤ D)
    (heq : ∀ x ∈ s, v.eval x = t*u1 x) : v = 0 ∧ t = 0 := by
  by_cases ht : t = 0
  · refine ⟨?_, ht⟩
    by_contra hv0
    have hh := scalar_root_budget v s hv0 (by simpa [ht] using heq)
    omega
  · have hb := hnofit (Polynomial.C t⁻¹*v)
      ((Polynomial.natDegree_C_mul_le _ _).trans hv)
    exfalso
    apply hb
    intro x hx
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [heq x hx]
    field_simp

/-- Earlier rank losses are paid by a nonzero polynomial in the prefix kernel. -/
theorem prefix_supply [DecidableEq K] (s : Finset K) (v : Polynomial K) (D : ℕ)
    (hv : v ≠ 0) (hd : v.natDegree ≤ D) :
    s.card ≤ (s.filter (fun x => v.eval x ≠ 0)).card+D := by
  have hroots := scalar_root_budget v (s.filter (fun x => v.eval x = 0)) hv
    (by intro x hx; exact (Finset.mem_filter.mp hx).2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (p := fun x => v.eval x = 0)
  simp only [ne_eq] at ⊢
  omega

/-- The common core and noncore incidence inequality for a generic polynomial family. -/
theorem generic_population {M A D c h n : ℚ}
    (hM : 0 ≤ M) (hcore : c ≤ D)
    (hinc : M*(A-c) ≤ h*n) : M*(A-D) ≤ h*n := by
  have := mul_nonneg hM (sub_nonneg.mpr hcore)
  nlinarith

/-- Exact dimension of the value-linear source, with separate scalar caps. -/
theorem off_core_source (H t D : ℚ) :
    (H+1)*t + H*(t-D) = (2*H+1)*t-H*D := by ring

/-- When the residual hit count is below D, the new lower bound is automatic. -/
theorem off_core_trivial {H t D m : ℚ} (hH : 0 ≤ H)
    (ht : t ≤ D) (hm : t ≤ m) :
    (H+1)*t+H*(t-D) ≤ (H+1)*m := by
  have ha := mul_nonpos_of_nonneg_of_nonpos hH (sub_nonpos.mpr ht)
  have hb := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ H+1)
  linarith

/-- The complementary-grid dimension inequality pays a stronger first moment.
It is stated after multiplying by H+1, so there is no hidden division guard. -/
theorem off_core_moment {n c A D u H : ℚ} (hu : 0 ≤ u)
    (hsource : (H+1)*(A-D-u)+H*(A-2*D-u) ≤ (H+1)*(n-c)) :
    (H+1)*c ≤ (H+1)*(n-2*A+3*D+2*u)+(A-2*D) := by
  nlinarith

/-- Mix old and new moments only as far as the existing excess price can pay. -/
theorem moment_mix {c base u gain r : ℚ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hold : c ≤ base+u) (hnew : c ≤ base-gain+2*u) :
    c ≤ base-r*gain+(1+r)*u := by
  have h1 := mul_le_mul_of_nonneg_left hold (sub_nonneg.mpr hr1)
  have h2 := mul_le_mul_of_nonneg_left hnew hr
  nlinarith

/-- Complete on/off coefficient price at the extended agreement count. -/
theorem off_core_price :
    let n : ℕ := 1073741824
    let D : ℕ := 134217727
    let A : ℕ := 321921000
    let on := 558*((4*D+2)*9-2*D)+9*(n-A+1)
    let off := 1023*(2*D+2)+(n-A+1)
    on = 2553145114113 ∧ off = 275361292313 ∧
    on+off = 2828506406426 ∧ on+off < 3000000000000 := by norm_num

/-- One global double count of anchor incidences, without a separate loss
at each integration level. -/
theorem anchor_counting {ι κ : Type*} (labels : Finset ι) (anchors : Finset κ)
    (inc : ι → κ → ℕ) {lower upper : ℕ}
    (hrow : ∀ i ∈ labels, lower ≤ ∑ j ∈ anchors, inc i j)
    (hcol : ∀ j ∈ anchors, (∑ i ∈ labels, inc i j) ≤ upper) :
    labels.card*lower ≤ anchors.card*upper := by
  calc
    labels.card*lower = ∑ i ∈ labels, lower := by simp
    _ ≤ ∑ i ∈ labels, ∑ j ∈ anchors, inc i j := Finset.sum_le_sum hrow
    _ = ∑ j ∈ anchors, ∑ i ∈ labels, inc i j := Finset.sum_comm
    _ ≤ ∑ j ∈ anchors, upper := Finset.sum_le_sum hcol
    _ = anchors.card*upper := by simp

/-- Third-derivative branch integer accounting, including integration constants. -/
theorem single_jet_numbers :
    let n : ℕ := 1073741824
    let D : ℕ := 134217727
    let A : ℕ := 321921000
    let C : ℕ := (4*(D-3)+2)*9-2*(D-3)
    let low : ℕ := 8*36+4*(n-A+1)
    low = 3007283588 ∧ 558*C+9*low = 2573444222064 ∧
    35*A-120-9*n = 1603558464 ∧
    2573444222064 < 154095187621958656428822154526901524485 := by norm_num

/-- Exact integer boundary of the fixed-translate rank flag at production. -/
theorem rank_flag_numbers :
    let n : ℕ := 1073741824
    let gap : ℕ := 321921000-134217727
    let budget : ℕ := 154095187621958656428822154526901524485
    n.descFactorial 39 / gap^38 = 65037598599589569575709856767361558313 ∧
    n.descFactorial 39 ≤ budget*gap^38 ∧
    budget*gap^39 < n.descFactorial 40 := by
  norm_num [Nat.descFactorial]

/-- Literal arithmetic for the union of the four coefficient branches. -/
theorem production_numbers :
    let n : ℕ := 1073741824
    let D : ℕ := 134217727
    let A : ℕ := 321942000
    let C : ℕ := (4*D+2)*9-2*D
    C = 4563402736 ∧
    558*C+9*(n-A+1) = 2553144925113 ∧
    2553144925113 < 154095187621958656428822154526901524485 ∧
    9*D+32000000+9*D = 2447919086 := by norm_num

#print axioms rank_flag_numbers
#print axioms direction_kernel_trivial
#print axioms prefix_supply
#print axioms implicit_step
#print axioms taylor_truncation
#print axioms anchor_counting
#print axioms single_jet_numbers
#print axioms cleared_step
#print axioms cleared_eq
#print axioms cleared_vanishes
#print axioms taylor_gap
#print axioms small_residual_zero
#print axioms numerator_degree_step
#print axioms resultant_stair
#print axioms scalar_root_budget
#print axioms generic_population
#print axioms production_numbers
#print axioms off_core_source
#print axioms off_core_trivial
#print axioms off_core_moment
#print axioms moment_mix
#print axioms off_core_price
end ProximityGap.AlgebraicSectionDescent
