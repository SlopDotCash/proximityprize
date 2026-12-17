/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Interpolation with clocks on the parameter fibres

The distribution of the time to observe more than q labels, obtained
by differentiation of a truncated product. This analytic identity is
independent of the rational map and the alphabet.
-/

set_option autoImplicit false
namespace ProximityGap.ListFibreClocks
open Real Filter
open scoped Topology

/-- Sum of the first q+1 coefficients of the arrival generating polynomial. -/
noncomputable def partialSum : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 1
  | _ :: _, 0, _ => 1
  | x :: l, q+1, b =>
    partialSum l (q+1) b + (exp (x*b)-1) * partialSum l q b

/-- Coefficient of degree q weighted by the rate outside the selected subset. -/
noncomputable def flux : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | x :: l, 0, _ => x + l.sum
  | x :: l, q+1, b =>
    x * (partialSum l (q+1) b - partialSum l q b) +
      flux l (q+1) b + (exp (x*b)-1) * flux l q b

/-- Arrival rates cancel between successive levels except at the last one. -/
theorem derivative (l : List ℝ) (q : ℕ) (b : ℝ) :
    HasDerivAt (partialSum l q) (l.sum * partialSum l q b - flux l q b) b := by
  induction l generalizing q with
  | nil =>
    simpa [show partialSum [] q = fun _ => 1 from rfl, flux]
      using hasDerivAt_const b (1 : ℝ)
  | cons x l ih =>
    cases q with
    | zero =>
      simpa [show partialSum (x :: l) 0 = fun _ => 1 from rfl, flux]
        using hasDerivAt_const b (1 : ℝ)
    | succ q =>
      have h := (((hasDerivAt_id' b).const_mul x).exp.sub_const (1 : ℝ)).mul (ih q)
      convert (ih (q+1)).add h using 1
      · funext y
        simp only [partialSum, Pi.add_apply, Pi.mul_apply]
      · simp only [partialSum, flux, List.sum_cons]
        ring

theorem flux_continuous (l : List ℝ) (q : ℕ) : Continuous (flux l q) := by
  have hc (s : List ℝ) (k : ℕ) : Continuous (partialSum s k) :=
    continuous_iff_continuousAt.mpr fun b => (derivative s k b).continuousAt
  induction l generalizing q with
  | nil => exact continuous_const
  | cons x l ih =>
    cases q with
    | zero => exact continuous_const
    | succ q =>
      exact ((continuous_const.mul ((hc l (q+1)).sub (hc l q))).add (ih (q+1))).add
        ((((continuous_const.mul continuous_id').rexp).sub continuous_const).mul (ih q))

theorem at_zero (l : List ℝ) (q : ℕ) : partialSum l q 0 = 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons x l ih => cases q <;> simp [partialSum, ih]

/-- The integral of the crossing density up to an arbitrary cutoff. -/
theorem integral_flux (l : List ℝ) (q : ℕ) (a : ℝ) :
    (∫ b in (0 : ℝ)..a, exp (-l.sum*b) * flux l q b) =
      1 - exp (-l.sum*a) * partialSum l q a := by
  have hd (b : ℝ) : HasDerivAt (fun x => 1 - exp (-l.sum*x) * partialSum l q x)
      (exp (-l.sum*b) * flux l q b) b := by
    convert ((((hasDerivAt_id' b).const_mul (-l.sum)).exp.mul
      (derivative l q b)).const_sub (1 : ℝ)) using 1
    ring
  have hc : Continuous (fun b => exp (-l.sum*b) * flux l q b) :=
    (continuous_const.mul continuous_id').rexp.mul (flux_continuous l q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    (hc.intervalIntegrable _ _)]
  simp [at_zero]

theorem growth (l : List ℝ) (q : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ partialSum l q b ∧ partialSum l q b ≤ 2^l.length * exp (q*b) := by
  induction l generalizing q with
  | nil =>
    simp only [partialSum, List.length_nil, pow_zero, one_mul]
    exact ⟨zero_le_one, Real.one_le_exp (by positivity)⟩
  | cons x l ih =>
    obtain ⟨hx, hx'⟩ := hl x (by simp)
    have ht : ∀ y ∈ l, 0 ≤ y ∧ y ≤ 1 := fun y hy => hl y (List.mem_cons_of_mem x hy)
    cases q with
    | zero =>
      simp only [partialSum, Nat.cast_zero, zero_mul, exp_zero, mul_one]
      exact ⟨zero_le_one, one_le_pow₀ (by norm_num)⟩
    | succ q =>
      obtain ⟨h₁, h₂⟩ := ih (q+1) ht
      obtain ⟨h₃, h₄⟩ := ih q ht
      have h₅ : 0 ≤ exp (x*b)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
      have h₆ : exp (x*b)-1 ≤ exp b :=
        (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr (by nlinarith))
      rw [partialSum]
      refine ⟨add_nonneg h₁ (mul_nonneg h₅ h₃), ?_⟩
      refine (add_le_add h₂ (mul_le_mul h₆ h₄ h₃ (Real.exp_pos _).le)).trans ?_
      rw [List.length_cons, pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
      exact le_of_eq (by ring)

/-- With enough total hit mass the interpolation count charges exactly one unit. -/
theorem total_flux (l : List ℝ) (q : ℕ) (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1)
    (hq : (q : ℝ) < l.sum) :
    Tendsto (fun a => ∫ b in (0 : ℝ)..a, exp (-l.sum*b) * flux l q b) atTop (𝓝 1) := by
  have ht : Tendsto (fun b => exp (-l.sum*b) * partialSum l q b) atTop (𝓝 0) := by
    have hlim : Tendsto (fun b => 2^l.length * exp (-((l.sum-q)*b))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hq))).const_mul ((2:ℝ)^l.length)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      exact mul_nonneg (Real.exp_pos _).le (growth l q b hb hl).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
      refine (mul_le_mul_of_nonneg_left (growth l q b hb hl).2 (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add, show -l.sum*b + q*b = -((l.sum-q)*b) by ring]
  simp_rw [integral_flux]
  simpa using ht.const_sub (1:ℝ)

#print axioms derivative
#print axioms integral_flux
#print axioms total_flux
end ProximityGap.ListFibreClocks
