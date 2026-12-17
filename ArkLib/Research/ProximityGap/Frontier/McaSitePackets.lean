/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSiteCredit
import ArkLib.Research.ProximityGap.Frontier.McaNewtonCuts

/-! # The same packets for grid credit and exposed coefficients

A primitive squarefree bivariate polynomial determines a finite set
of centered roots in the chosen algebraic closure. At each rational
slope the very same clipped orders give the ordinate and horizontal
order of an exposed coefficient. The discriminant estimate counts
these orders in whole packets, including at sites with poles.
-/

set_option autoImplicit false
namespace ProximityGap.McaSitePackets
open Finset Polynomial McaNewtonCuts McaSite McaSiteCredit McaRootPackets NewtonSylvester

noncomputable section
variable {F : Type} [Field F] {P : F[X][X]} {y z : F}
variable {hs : (P.map (algebraMap F[X] (RatFunc F))).Separable}

/-- Clipping first at one, then accounting for poles by taking the
positive part, agrees with the actual score in the site chart. -/
theorem same_score (hp : P ≠ 0) (i : Ω F) :
    (ofChart (chart P y z hs) hp).x i = (chart P y z hs).x i := by
  let d := ofChart (chart P y z hs) hp
  have hw := d.w_eq i
  change (d.w i : WithTop ℚ) = min (site y i) ((1 : ℚ) : WithTop ℚ) at hw
  change max 0 (d.w i) = score (site y i)
  cases he : site y i with
  | top =>
    rw [he, min_eq_right le_top, WithTop.coe_eq_coe] at hw
    rw [hw, max_eq_right zero_le_one]
    rfl
  | coe a =>
    rw [he, ← WithTop.coe_min, WithTop.coe_eq_coe] at hw
    rw [hw]
    rfl

/-- Each proper fractional score occurs in whole packets. -/
theorem width_dvd (hp : P ≠ 0) (t : ℚ) (ht : 0 < t) (ht' : t < 1) :
    let c := chart P y z hs
    t.den ∣ (c.roots.filter fun i => c.x i = t).card := by
  intro c
  let d := ofChart c hp
  have hx : d.x = c.x := funext (same_score hp)
  rw [← hx]
  exact d.packet_dvd t ht ht'

/-- At every positive cut through one, the sum below the cut is
integral and a coefficient actually attains it. -/
theorem vertex (hp : P.IsPrimitive) (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1) :
    let c := chart P y z hs
    ∃ n : ℕ, (n : ℚ) = ∑ i ∈ below c.roots c.x t, c.x i ∧
      Face y t.den t.num.toNat (taylor (C z) P) n
        (c.roots.filter fun i => t ≤ c.x i).card := by
  intro c
  have hx : (ofChart c hp.ne_zero).x = c.x := funext (same_score hp.ne_zero)
  rw [← hx]
  exact chart_vertex c hp t ht ht'

/-- The width formula for the grid discriminant is evaluated on this
same score function, with no local choice of a chart. -/
theorem packet_score (P : F[X][X]) (y z : F)
    (hs : (P.map (algebraMap F[X] (RatFunc F))).Separable) :
    let c := chart P y z hs
    pairSum P y z = packetOrder (c.roots.image c.x)
      (fun t => width c.roots c.x t * t) (fun t => width c.roots c.x t * (1 - t)) := by
  classical
  intro c
  rw [pairSum, dite_eq_left hs]
  exact pairOrder_packets c.roots (c.roots.image c.x) c.x
    (fun _ hi => mem_image_of_mem _ hi) id

/-- The nonzero endpoint survives in the actual product, including an
arbitrary nonzero site content and any multiplicity for each group.
The first order counts the content and all scores strictly below t.
The second counts all remaining roots with their multiplicities. -/
theorem product_vertex {G : Type*} (s : Finset G) (m : G → ℕ) (f : G → F[X][X])
    (hp : ∀ a ∈ s, (f a).IsPrimitive)
    (sep : ∀ a, ((f a).map (algebraMap F[X] (RatFunc F))).Separable)
    (c : F[X]) (hc : c ≠ 0) (y z : F) (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1) :
    let g := fun a => chart (f a) y z (sep a)
    ∃ n : ℕ, (n : ℚ) = c.rootMultiplicity y +
        ∑ a ∈ s, m a * ∑ r ∈ below (g a).roots (g a).x t, (g a).x r ∧
      Face y t.den t.num.toNat (taylor (C z) (C c * ∏ a ∈ s, (f a) ^ m a)) n
        (∑ a ∈ s, m a * ((g a).roots.filter fun r => t ≤ (g a).x r).card) := by
  classical
  intro g
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨c.rootMultiplicity y, by simp, by simpa using
      (content_face y t.den t.num.toNat hc)⟩
  | @insert a s ha ih =>
    obtain ⟨n, hn, hf⟩ := ih (fun b hb => hp b (mem_insert_of_mem hb))
    obtain ⟨v, hv, hface⟩ := vertex (hs := sep a) (y := y) (z := z)
      (hp a (mem_insert_self _ _)) t ht ht'
    refine ⟨m a * v + n, ?_, ?_⟩
    · rw [sum_insert ha, Nat.cast_add, Nat.cast_mul, hn, hv]
      exact add_left_comm _ _ _
    · rw [sum_insert ha, prod_insert ha, mul_left_comm, taylor_mul, taylor_pow]
      exact (hface.pow t.den_pos (m a)).mul hf t.den_pos

#print axioms product_vertex
#print axioms same_score
#print axioms width_dvd
#print axioms vertex
#print axioms packet_score

end
end ProximityGap.McaSitePackets
