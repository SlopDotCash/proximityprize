/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSurfaceChart

/-! # Pricing a cofactor by one section outside it

A polynomial section not contained in a cofactor bounds its total received-site
order. Each disagreement costs only the cofactor's value degree. No separability,
squarefreeness, nonzero coordinate fibers, or characteristic bound is required.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineWitnessOrder
open Polynomial Finset
open ReceivedLineNewtonLoss PrimeHDQuadraticDiscriminant ReceivedLineChartOrder
variable {K I : Type} [Field K] [Fintype I]

lemma eval_taylor_sub (P : K[X][X]) (q : K[X]) (y : K) :
    (P.taylor (C y)).eval (q - C y) = P.eval q := by
  rw [taylor_apply, eval_comp]
  congr 1
  simp

/-- Even off the received ordinate, restriction loses at most the value degree. -/
theorem off_site (P : K[X][X]) (hP : P ≠ 0) (q : K[X]) (x y : K) :
    (Polynomial.X - C x) ^ (order P x y - P.natDegree) ∣ P.eval q := by
  rw [← eval_taylor_sub P q y, eval_eq_sum]
  apply Finset.dvd_sum
  intro j hj
  have hdeg : j ≤ P.natDegree := by
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hj)
    simpa only [natDegree_taylor] using this
  have hc := local_coeff_divisibility P x y (order P x y)
    ((order_ge_iff P hP x y _).mp le_rfl) j
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans hc) _

/-- At an agreement site the full mixed order survives restriction. -/
theorem on_site (P : K[X][X]) (hP : P ≠ 0) (q : K[X]) (x y : K)
    (hag : q.eval x = y) : (Polynomial.X - C x) ^ (order P x y) ∣ P.eval q := by
  have hq : Polynomial.X - C x ∣ q - C y := dvd_iff_isRoot.mpr (by simp [hag])
  rw [← eval_taylor_sub P q y, eval_eq_sum]
  apply Finset.dvd_sum
  intro j _
  have hc := local_coeff_divisibility P x y (order P x y)
    ((order_ge_iff P hP x y _).mp le_rfl) j
  have hh := mul_dvd_mul hc (pow_dvd_pow_of_dvd hq j)
  rw [← pow_add] at hh
  exact (pow_dvd_pow _ (by omega)).trans hh

/-- Total order paid by an actual nonzero restriction, with one degree charge
per disagreement. Repeated factors and coordinate content are permitted. -/
theorem witness_order [DecidableEq K] (P : K[X][X]) (q : K[X]) (he : P.eval q ≠ 0)
    (dom : I ↪ K) (y : I → K) :
    (∑ i, order P (dom i) (y i)) ≤ (P.eval q).natDegree +
      (Finset.univ.filter fun i => q.eval (dom i) ≠ y i).card * P.natDegree := by
  classical
  have hP : P ≠ 0 := by intro hz; simp [hz] at he
  let loss : I → ℕ := fun i => if q.eval (dom i) = y i then 0 else P.natDegree
  let r : I → ℕ := fun i => order P (dom i) (y i) - loss i
  have hd : ∀ i, (Polynomial.X - C (dom i)) ^ (r i) ∣ P.eval q := by
    intro i
    by_cases ha : q.eval (dom i) = y i
    · simpa [r, loss, ha] using on_site P hP q (dom i) (y i) ha
    · simpa [r, loss, ha] using off_site P hP q (dom i) (y i)
  have hs := sum_orders_le_natDegree_of_dvd (P.eval q) he dom dom.injective r hd
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show order P (dom i) (y i) ≤ r i + loss i by dsimp [r]; omega)
  rw [Finset.sum_add_distrib] at ht
  have hl : ∑ i, loss i =
      (Finset.univ.filter fun i => q.eval (dom i) ≠ y i).card * P.natDegree := by
    calc
      _ = ∑ i, if q.eval (dom i) ≠ y i then P.natDegree else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : q.eval (dom i) = y i <;> simp [loss, h]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [hl] at ht
  omega

/-- Restriction to a degree-bounded section respects the coordinate weight. -/
theorem eval_degree (P : K[X][X]) (q : K[X]) (d : ℕ) (hq : q.natDegree ≤ d) :
    (P.eval q).natDegree ≤ coordinateWeight d P := by
  classical
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj0 := mem_support_iff.mp hj
  have hw := Bivariate.coeff_natDegree_le_degreeX (P.comp (C (Polynomial.X ^ d) * Polynomial.X)) j
  rw [comp_C_mul_X_coeff, ← pow_mul,
    natDegree_mul hj0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hw
  have hd : (P.coeff j * q ^ j).natDegree ≤ (P.coeff j).natDegree +
      (q ^ j).natDegree := natDegree_mul_le
  rw [natDegree_pow] at hd
  change _ ≤ coordinateWeight d P at hw
  rw [Nat.mul_comm j q.natDegree] at hd
  exact hd.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right j hq) _).trans hw)

/-- A nonzero cofactor restriction prices all contacts, including repeated
factors and coordinate content, using only its weight and the error count. -/
theorem weighted_witness_order [DecidableEq K] (P : K[X][X]) (q : K[X])
    (he : P.eval q ≠ 0) (dom : I ↪ K) (y : I → K) (d e : ℕ)
    (hq : q.natDegree ≤ d)
    (herr : (Finset.univ.filter fun i => q.eval (dom i) ≠ y i).card ≤ e) :
    (∑ i, order P (dom i) (y i)) ≤ coordinateWeight d P + e * P.natDegree := by
  exact (witness_order P q he dom y).trans
    (Nat.add_le_add (eval_degree P q d hq) (Nat.mul_le_mul_right _ herr))

/-- Specializing the scalar may increase received-line order. A nonzero
restriction then bounds the original orders, not assumed geometric orders. -/
theorem scalar_witness_order [DecidableEq K] (P : K[X][X][X])
    (z : K) (q : K[X])
    (he : (ReceivedLineSurfaceChart.mapBi (evalRingHom z) P).eval q ≠ 0)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ) (hq : q.natDegree ≤ d)
    (herr : (Finset.univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e) :
    (∑ i, order P (C (dom i)) (C (u i) + Polynomial.X * C (v i))) ≤
      coordinateWeight d (ReceivedLineSurfaceChart.mapBi (evalRingHom z) P) +
        e * P.natDegree := by
  classical
  let Pz := ReceivedLineSurfaceChart.mapBi (evalRingHom z) P
  have hPz : Pz ≠ 0 := by
    intro h
    apply he
    change Pz.eval q = 0
    rw [h, eval_zero]
  have hP : P ≠ 0 := by
    intro h
    apply hPz
    simp [Pz, ReceivedLineSurfaceChart.mapBi, h]
  have ho : ∀ i, order P (C (dom i)) (C (u i) + Polynomial.X * C (v i)) ≤
      order Pz (dom i) (u i + z * v i) := by
    intro i
    apply (order_ge_iff Pz hPz _ _ _).mpr
    have hm := (order_ge_iff P hP _ _ _).mp
        (le_refl (order P (C (dom i)) (C (u i) + Polynomial.X * C (v i))))
    have hm' : biMultGE ((evalRingHom z) (C (dom i)))
        ((evalRingHom z) (C (u i) + Polynomial.X * C (v i))) Pz
        (order P (C (dom i)) (C (u i) + Polynomial.X * C (v i))) := by
      intro a b hab
      rw [← ReceivedLineSurfaceChart.mapBi_shift]
      simpa only [ReceivedLineSurfaceChart.mapBi, coeff_map, coe_mapRingHom, map_zero]
        using congrArg (evalRingHom z) (hm a b hab)
    simpa only [coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X] using hm'
  exact (Finset.sum_le_sum (fun i _ => ho i)).trans
    ((weighted_witness_order Pz q he dom (fun i => u i + z * v i) d e hq herr).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left e natDegree_map_le) _))

/-- Removing all copies of a factor: the integer accounting needs no
square-free hypothesis. The contact and degree identities are explicit. -/
theorem repeated_factor_budget (a rF rH wF wH b c R W l e : ℕ)
    (ha : 0 < a) (hr : R ≤ a * rF + rH) (hh : rH ≤ wH + e * c)
    (hw : a * wF + wH ≤ W) (hd : a * b + c = l)
    (hdef : R ≤ W + e * l) :
    wF + e * b - (W + e * l - R) ≤ rF := by
  have h1 : a * (wF + e * b) ≤ a * rF + (W + e * l - R) := by
    have h2 : W + e * l - R + R = W + e * l := Nat.sub_add_cancel hdef
    nlinarith
  by_cases h : wF + e * b ≤ rF
  · omega
  · have h2 : 1 ≤ a := ha
    have h3 := Nat.mul_le_mul_right (wF + e * b - rF) h2
    have h4 : wF + e * b - rF + rF = wF + e * b := Nat.sub_add_cancel (by omega)
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith [congrArg (a*·) h4]

#print axioms scalar_witness_order
#print axioms eval_degree
#print axioms weighted_witness_order
#print axioms repeated_factor_budget
#print axioms off_site
#print axioms on_site
#print axioms witness_order
end ArkLib.ProximityGap.Frontier.ReceivedLineWitnessOrder
