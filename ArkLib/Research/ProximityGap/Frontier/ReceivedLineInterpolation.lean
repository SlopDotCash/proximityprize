/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticOwnershipSurface
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSurfaceChart

/-! # Interpolation retaining actual received-line orders -/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineInterpolation
open Polynomial Finset
open SecondPrimeQuarticInterpolation HalfSuccessorJetInterpolation QuadraticOwnershipSurface
open SecondPrimeResidualAccounting SecondPrimeConditionedPipeline
open ReceivedLineNewtonLoss ReceivedLineHeightDiscount ReceivedLineSurfaceChart
open PrimeHDQuadraticDiscriminant
open private fiber_jet fiber_eval from
  ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJetInterpolation
variable {K : Type} [Field K]

lemma shift_coeff_hasse {A : Type*} [CommRing A] (P : A[X][X]) (x y : A) (i j : ℕ) :
    ((shiftBi x y P).coeff j).coeff i = GS.hasseCoeff i j P x y := by
  have he : shiftBi x y P = (P.taylor (C y)).map (compRingHom (C x + Polynomial.X)) := by
    simp only [shiftBi, taylor_apply, map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, coe_compRingHom, C_comp]
    rw [add_comm Polynomial.X (C (C y))]
  rw [he, coeff_map]
  change (((P.taylor (C y)).coeff j).comp (C x + Polynomial.X)).coeff i = _
  rw [add_comm (C x) Polynomial.X, ← taylor_apply, taylor_coeff]
  rfl

lemma oriented_fiber {s b d w : ℕ} (a : Monomials s b d w → K) (z : K) :
    mapBi (evalRingHom z) (IntegralSectionChart.orient (surface a)) = fiber a z := by
  rw [show mapBi (evalRingHom z) (IntegralSectionChart.orient (surface a)) =
      IntegralSectionChart.fiber (IntegralSectionChart.orient (surface a)) z from rfl,
    IntegralSectionChart.fiber_orient]
  apply Polynomial.funext
  intro q
  rw [eval_map, surface_eval, fiber_eval]

lemma surface_order [Infinite K] {s b d w : ℕ} (a : Monomials s b d w → K)
    (ha : a ≠ 0) (x u v : K) (r : ℕ)
    (hj : ∀ i j, i + j < r → ∑ m, C (a m) * jetTerm m i j x u v = 0) :
    r ≤ receivedOrder (surface a) x u v := by
  have hP : (surface a).map Bivariate.swap.toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr (surface_ne_zero ha)
  apply (order_ge_iff _ hP _ _ r).mpr
  intro i j hij
  apply Polynomial.funext
  intro z
  rw [eval_zero]
  have he : biMultGE x (u + z * v) (fiber a z) r := by
    intro ii jj hh
    rw [shift_coeff_hasse, fiber_jet, hj ii jj hh, eval_zero]
  have hzero := he i j hij
  have hm := mapBi_shift (evalRingHom z) (IntegralSectionChart.orient (surface a))
    (C x) (C u + Polynomial.X * C v)
  rw [oriented_fiber] at hm
  simp only [coe_evalRingHom, eval_C, eval_add, eval_mul, eval_X] at hm
  have hmc := congrArg (fun p : K[X][X] => (p.coeff j).coeff i) hm
  simp only [mapBi, coeff_map, coe_mapRingHom, coe_evalRingHom] at hmc
  exact hmc.trans hzero

theorem exists_surface_orders {K : Type} [Field K] [Infinite K]
    {ι : Type*} [Fintype ι] (dom : ι ↪ K)
    (u v : ι → K) {r b s drop d t w p c : ℕ} (E : Envelope) (own : ι → ℕ) (hown : ∀ x, own x ≤ p)
    (hsum : ∑ x, own x = p * c) (hsq : ∑ x, own x ^ 2 ≤ p * c + p * (p - 1) * d)
    (hw : 0 < w) (hdrop : drop * p ≤ r) (hrs : r ≤ s + 1) (hwt : w ≤ r * t - p * drop * d)
    (hscale : 0 < E.scale)
    (hlocal : ∀ m ≤ p, E.scale * rows s (r - drop * m) + E.slope * m ≤
      E.offset + E.pair * m ^ 2)
    (hcount : Fintype.card ι * E.offset + E.pair * (p * c + p * (p - 1) * d) <
      E.scale * cols s b d w + E.slope * (p * c)) :
    ∃ Q : K[X][X][X], Q ≠ 0 ∧
      (∀ j i x, ((Q.coeff j).coeff i).coeff x ≠ 0 → j ≤ b ∧ i + j ≤ s ∧ x + j * d < w) ∧
      (∀ x, r - drop * own x ≤ receivedOrder Q (dom x) (u x) (v x)) ∧
      ∀ z : K, ∀ q : K[X], q.natDegree ≤ d → ∀ S : Finset ι, t ≤ S.card →
        ∑ x ∈ S, own x ≤ p * d →
        (∀ x ∈ S, q.eval (dom x) = u x + z * v x) → Q.eval₂ (evalRingHom (C z)) q = 0 := by
  classical
  have hm (x : ι) : drop * own x ≤ r := (Nat.mul_le_mul_left _ (hown x)).trans hdrop
  have hroom : Fintype.card ((x : ι) × JetRows s (r - drop * own x)) <
      Fintype.card (Monomials s b d w) := by
    rw [Fintype.card_sigma, card_cols]
    simp_rw [card_rows]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hlocal (own x) (hown x))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at total
    rw [hsum] at total
    have sq := Nat.mul_le_mul_left E.pair hsq
    have count : E.scale * (∑ x, rows s (r - drop * own x)) <
        E.scale * cols s b d w := by omega
    exact (Nat.mul_lt_mul_left hscale).mp count
  obtain ⟨a, ha, hj, hf⟩ := exists_order_surface dom u v (fun x => r - drop * own x) hw
    (fun x => (Nat.sub_le _ _).trans hrs) hroom
  refine ⟨surface a, surface_ne_zero ha, fun _ _ _ hq => surface_support a hq,
    (fun x => surface_order a ha (dom x) (u x) (v x) _ (hj x)), ?_⟩
  intro z q hq S hS hov ag
  rw [surface_eval]
  apply hf z q hq S _ ag
  have add := Finset.sum_congr (s₁ := S) rfl (fun x _ => Nat.sub_add_cancel (hm x))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at add
  simp only [Finset.sum_const, smul_eq_mul] at add
  have low := Nat.mul_le_mul_left r hS
  have high := Nat.mul_le_mul_left drop hov
  rw [Nat.mul_comm S.card r] at add
  have rearrange : drop * (p * d) = p * drop * d := by ring
  omega

#print axioms surface_order
#print axioms exists_surface_orders
end ArkLib.ProximityGap.Frontier.ReceivedLineInterpolation
