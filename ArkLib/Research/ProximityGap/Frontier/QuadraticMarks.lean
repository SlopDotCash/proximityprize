/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticForward
import ArkLib.Research.ProximityGap.Frontier.NewtonMarkBudget

/-! # Covariance marks of a factored leading coefficient

Each index contributes one primitive nonlinear factor. Repeated factors
are allowed. The other two factors are the content and the product of
the linear factors. All marks below are scaled by eight.
-/

set_option autoImplicit false
open Finset Polynomial
namespace ProximityGap.NewtonSylvester

open TraceBands TraceBands.Quadratic

variable {K ι : Type*} [Field K]

theorem two_prod (S : Finset ι) (F : ι → K[X][X]) (a z : K) (b y : ι → ℕ)
    (h : ∀ i ∈ S, TwoOrders (F i) a z (b i) (y i)) :
    TwoOrders (∏ i ∈ S, F i) a z (∑ i ∈ S, b i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : (1 : K[X]).rootMultiplicity a = 0 := by
      simp
    simpa [hz] using (two_content (K := K) (P := 1) one_ne_zero a z)
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

def charge8 (g l U : ℕ) : ℕ := 8*g - (8*l+12+3*U)

theorem local_marks (S : Finset ι) (F : ι → K[X][X]) (a z : K) (b y : ι → ℕ)
    {B : Key → K[X][X]} {P : K[X]} {L : K[X][X]} {g l : ℕ}
    (h₂ : (2:K) ≠ 0) (hc : QuadraticContact B a z g)
    (hfactor : B top = C P * L * ∏ i ∈ S, F i) (hp : P ≠ 0)
    (hl : TwoOrders L a z l 0)
    (h : ∀ i ∈ S, TwoOrders (F i) a z (b i) (y i)) :
    charge8 g l (∑ i ∈ S, (F i).natDegree) ≤
      10*P.rootMultiplicity a + ∑ i ∈ S, mark8 (F i).natDegree (b i) (y i) := by
  have ht := ((two_content hp a z).mul hl).mul (two_prod S F a z b y h)
  rw [← hfactor] at ht
  obtain ⟨h₁,h₃⟩ := top_bound h₂ hc ht
  have hs := sum_le_sum (s := S) (fun i _ => show 8*b i + 2*y i ≤
      3*(F i).natDegree + mark8 (F i).natDegree (b i) (y i) by unfold mark8; omega)
  simp only [sum_add_distrib,← mul_sum] at hs
  unfold charge8
  omega

theorem aggregate (I : Finset K) (S : Finset ι) (F : ι → K[X][X])
    (z : K → K) (b y : ι → K → ℕ) (E : ι → ℕ) (l g : K → ℕ)
    {D : ℕ} {B : Key → K[X][X]} {P : K[X]} {L : K[X][X]}
    (hn : 2*D ≤ I.card) (h₂ : (2:K) ≠ 0)
    (hfactor : B top = C P * L * ∏ i ∈ S, F i) (hp : P ≠ 0)
    (hl : ∀ a ∈ I, TwoOrders L a (z a) (l a) 0)
    (hc : ∀ a ∈ I, QuadraticContact B a (z a) (g a))
    (hg : ∀ a ∈ I, g a ≤ 24)
    (hd : ∀ i ∈ S, 2 ≤ (F i).natDegree)
    (hU : (∑ i ∈ S, (F i).natDegree) ≤ 14)
    (hd' : ∀ i ∈ S, (F i).derivative.natDegree = (F i).natDegree-1)
    (hb : ∀ i ∈ S, DegreeBound (F i) (F i).natDegree D (E i) 0)
    (hne : ∀ i ∈ S, resultant (F i) (F i).derivative ≠ 0)
    (hprim : ∀ i ∈ S, ∀ a ∈ I, (F i).map (evalRingHom a) ≠ 0)
    (h : ∀ i ∈ S, ∀ a ∈ I, TwoOrders (F i) a (z a) (b i a) (y i a)) :
    let U := ∑ i ∈ S, (F i).natDegree
    let w := fun a => charge8 (g a) (l a) U
    (∀ a ∈ I, w a ≤ 184 ∧ w a ≤ 5*U+10*P.rootMultiplicity a) ∧
    36*(∑ a ∈ I, w a) ≤ 108*I.card*U+432*(∑ i ∈ S, E i)+360*(∑ a ∈ I, P.rootMultiplicity a) ∧
    36*(∑ a ∈ I, w a) ≤ 108*I.card*U+24*I.card+384*(∑ i ∈ S, E i)+
      360*(∑ a ∈ I, P.rootMultiplicity a) := by
  let u := fun i => (F i).natDegree
  have hu (i : ι) (hi : i ∈ S) : (F i).natDegree ≤ 14 :=
    (single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hi).trans hU
  have H (i : ι) (hi : i ∈ S) := nonlinear_budget I z (b i) (y i) hn (hd i hi)
    (hu i hi) (hd' i hi) (hb i hi) (hne i hi) (hprim i hi) (h i hi)
  have hw (a : K) (ha : a ∈ I) := local_marks S F a (z a) (fun i => b i a)
    (fun i => y i a) h₂ (hc a ha) hfactor hp (hl a ha) (fun i hi => h i hi a ha)
  have htot := sum_le_sum (s := I) hw
  rw [sum_add_distrib,← mul_sum,sum_comm (s := I) (t := S)] at htot
  have hfirst := sum_le_sum (s := S) fun i hi => (H i hi).2.1
  have hsecond := sum_le_sum (s := S) fun i hi => (H i hi).2.2
  simp only [sum_add_distrib,← mul_sum] at hfirst hsecond
  have hfour := sum_le_sum (s := S) fun i _ => show
      4*(if (F i).natDegree = 4 then 1 else 0) ≤ (F i).natDegree by split <;> omega
  rw [← mul_sum] at hfour
  have hthree : (∑ i ∈ S, if (F i).natDegree = 4 then 1 else 0) ≤ 3 := by omega
  have htimes := Nat.mul_le_mul_left (8*I.card) hthree
  dsimp only
  refine ⟨?_,by linarith only [hfirst,htot],by linarith only [hsecond,htot,htimes]⟩
  intro a ha
  have hs := sum_le_sum (s := S) fun i hi => (H i hi).1 a ha
  rw [← mul_sum] at hs
  constructor
  · unfold charge8
    have := hg a ha
    omega
  · have := hw a ha
    omega

#print axioms aggregate
end ProximityGap.NewtonSylvester
