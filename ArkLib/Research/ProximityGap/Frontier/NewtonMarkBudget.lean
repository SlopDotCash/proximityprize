/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonTwoOrders

/-! # Both nonlinear mark budgets for quadratic covariance

All local prices are integers after scaling by eight. Two different
slopes bound the same sum of marks. The second price has a small
overhead only at degree four. Multiplicities are represented by
repeated indices.
-/
set_option autoImplicit false
open Finset Polynomial
namespace ProximityGap.NewtonSylvester

def mark8 (u b y : ℕ) := 8*b + 2*y - 3*u

private def slope12 (u : ℕ) : ℕ :=
  if u ≤ 3 then 12 else if u = 5 then 16 else if u = 6 then 15 else 18

private def valid (u b y s f : ℕ) : Prop :=
  18*(u-1)*mark8 u b y + 3*s*(u*(u-1)) ≤
    54*u*(u-1)+4*f*(u-1)+6*s*(b*(b-1)+y^2)

private instance (u b y s f : ℕ) : Decidable (valid u b y s f) := by
  unfold valid
  infer_instance

private theorem prices :
    ∀ u b y : Fin 15, 2 ≤ u.val → y.val ≤ b.val → b.val+y.val ≤ u.val →
      valid u.val b.val y.val (slope12 u.val) 0 ∧
      valid u.val b.val y.val (min (slope12 u.val) 16) (if u.val=4 then 1 else 0) := by
  decide +kernel

theorem mark_le {u b y : ℕ} (_hy : y ≤ b) (hu : b+y ≤ u) :
    mark8 u b y ≤ 5*u := by unfold mark8; omega

private theorem total {K : Type*} {u D E s f : ℕ} {b y : K → ℕ} (I : Finset K)
    (hu : 2 ≤ u) (hn : 2*D ≤ I.card)
    (hd : ∑ i ∈ I, (b i*(b i-1)+(y i)^2) ≤ u*(u-1)*D+2*(u-1)*E)
    (hp : ∀ i ∈ I, valid u (b i) (y i) s f) :
    36 * (∑ i ∈ I, mark8 u (b i) (y i)) ≤ 108*I.card*u+8*I.card*f+24*s*E := by
  have h := sum_le_sum (s := I) fun i hi => (show
      18*(u-1)*mark8 u (b i) (y i) + 3*s*(u*(u-1)) ≤
        54*u*(u-1)+4*f*(u-1)+6*s*(b i*(b i-1)+(y i)^2) from hp i hi)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u-1 by omega)
  rw [sum_add_distrib] at hd
  linarith only [h, Nat.mul_le_mul_left (6*s) hd,
    Nat.mul_le_mul_left (3*s*(u*(u-1))) hn]

variable {K : Type*} [Field K]

theorem nonlinear_budget {F : K[X][X]} (I : Finset K) (z : K → K)
    (b y : K → ℕ) {D E : ℕ}
    (hn : 2*D ≤ I.card) (hd : 2 ≤ F.natDegree) (hu : F.natDegree ≤ 14)
    (hd' : F.derivative.natDegree = F.natDegree-1)
    (hb : DegreeBound F F.natDegree D E 0)
    (hne : resultant F F.derivative ≠ 0)
    (hp : ∀ a ∈ I, F.map (evalRingHom a) ≠ 0)
    (h : ∀ a ∈ I, TwoOrders F a (z a) (b a) (y a)) :
    let u := F.natDegree
    (∀ a ∈ I, mark8 u (b a) (y a) ≤ 5*u) ∧
    36 * (∑ i ∈ I, mark8 u (b i) (y i)) ≤ 108*I.card*u+432*E ∧
    36 * (∑ i ∈ I, mark8 u (b i) (y i)) ≤
      108*I.card*u+8*I.card*(if u=4 then 1 else 0)+384*E := by
  let u := F.natDegree
  have hdisc := two_order_budget I z b y (by omega : 0 < F.natDegree) hd' hb hne hp h
  have hh (a : K) (ha : a ∈ I) :
      valid u (b a) (y a) (slope12 u) 0 ∧
      valid u (b a) (y a) (min (slope12 u) 16) (if u=4 then 1 else 0) := by
    obtain ⟨hy,hs⟩ := (h a ha).bounds (hp a ha)
    exact prices ⟨u,by omega⟩ ⟨b a,by omega⟩ ⟨y a,by omega⟩ hd hy hs
  refine ⟨fun a ha => mark_le ((h a ha).bounds (hp a ha)).1
    ((h a ha).bounds (hp a ha)).2,?_,?_⟩
  · apply (total I hd hn hdisc (fun a ha => (hh a ha).1)).trans
    have hs : slope12 u ≤ 18 := by unfold slope12; split_ifs <;> decide
    rw [mul_zero,add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right E (by omega : 24*slope12 u ≤ 432)) _
  · apply (total I hd hn hdisc (fun a ha => (hh a ha).2)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right E
      (by omega : 24*min (slope12 u) 16 ≤ 384)) _

#print axioms nonlinear_budget
end ProximityGap.NewtonSylvester
