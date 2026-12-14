/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticAdaptive
import ArkLib.Research.ProximityGap.Frontier.QuadraticPrimitive
import ArkLib.Research.ProximityGap.Frontier.NewtonHeight

/-! # A single degree budget for the leading coefficient

Construct all local orders and all factor budgets internally.
The coefficient need only come with a primitive factorization
and its original height cap.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
namespace ProximityGap.GradedCurvature

open TriangularContact NewtonSylvester TraceBands TraceBands.Quadratic

variable {ι κ τ : Type*} {K J : Type} [Field K]

private theorem linear_orders (a z : K) (R : Finset τ) (G : τ → K[X][X])
    (hd : ∀ i ∈ R, (G i).natDegree = 1)
    (hp : ∀ i ∈ R, (G i).map (evalRingHom a) ≠ 0) :
    ∃ l, TwoOrders (∏ i ∈ R, G i) a z l 0 := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    have ho : (1 : K[X]).rootMultiplicity a = 0 := rootMultiplicity_eq_zero (by simp)
    exact ⟨0, by simpa [ho] using (two_content (K := K) (P := 1) one_ne_zero a z)⟩
  | @insert i R hi ih =>
    have hdeg := hd i (mem_insert_self _ _)
    have hprim := hp i (mem_insert_self _ _)
    have hn : G i ≠ 0 := by intro he; simp [he] at hdeg
    obtain ⟨b,y,h⟩ := exists_two_orders a z hn
    obtain ⟨h₁,h₂⟩ := h.bounds hprim
    have hy : y=0 := by omega
    subst y
    obtain ⟨l,hl⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj))
      (fun j hj => hp j (mem_insert_of_mem hj))
    rw [prod_insert hi]
    exact ⟨_,h.mul hl⟩

variable [Fintype ι] [DecidableEq ι] [Fintype J]

set_option maxHeartbeats 1200000 in
theorem from_coefficient
    (x : ι ↪ K) (z : K → K) (g : K → ℕ) (hn : Fintype.card ι = 1073741824)
    {A : Finset (Finset ι)} (hne : A.Nonempty) (hsize : ∀ H ∈ A, H.card = 723145000)
    {h V t : ℝ} {T : ℕ} (hb : Band h T V t) (hv : 0 < V) (hv' : V ≤ 1/1000)
    {B : Key → K[X][X]} {P : K[X]} {Δ : ℕ}
    (S : Finset κ) (F : κ → K[X][X]) (R : Finset τ) (G : τ → K[X][X])
    (h₂ : (2:K) ≠ 0)
    (hfactor : B top = Polynomial.C P * (∏ j ∈ R, G j) * ∏ j ∈ S, F j)
    (hp : B top ≠ 0)
    (hcap : ∀ j ≤ (B top).natDegree,
       ((B top).coeff j).natDegree + j*536870911 + 2*536870911 ≤ Δ+8)
    (hc : ∀ a ∈ univ.map x, QuadraticContact B a (z a) (g a))
    (hg : ∀ a ∈ univ.map x, ∃ e : Key, wt e ≤ 8 ∧
      (B e).natDegree + len e ≤ 16 ∧ (B e).map (evalRingHom a) ≠ 0)
    (hgd : ∀ j ∈ R, (G j).natDegree = 1)
    (hgp : ∀ j ∈ R, ∀ a ∈ univ.map x, (G j).map (evalRingHom a) ≠ 0)
    (hd : ∀ j ∈ S, 2 ≤ (F j).natDegree)
    (hU : (∑ j ∈ S, (F j).natDegree) ≤ 14)
    (hh : (↑(∑ j ∈ S, (F j).natDegree) : ℝ) ≤ h)
    (hd' : ∀ j ∈ S, (F j).derivative.natDegree = (F j).natDegree-1)
    (hr : ∀ j ∈ S, resultant (F j) (F j).derivative ≠ 0)
    (hprim : ∀ j ∈ S, ∀ a ∈ univ.map x, (F j).map (evalRingHom a) ≠ 0)
    (hmsg : ∀ H ∈ A, ∃ f : K[X], f.natDegree ≤ 536870911 ∧ (∏ j ∈ R, G j).eval f ≠ 0 ∧
      ∀ i ∈ H, f.eval (x i) = z (x i))
    (htight : ∀ H ∈ A, Δ+186274093 ≤ (∑ i ∈ H, g (x i)) + T)
    (D : Finset Tuple) (hD : ∀ d : Tuple, d.wt ≤ 69216 → d.r ≤ 9216 → d ∈ D)
    (es : J → JetVariable 4 →₀ ℕ)
    (he : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j))) :
    ∃ m : ι → ℕ,
      (∀ H ∈ A, 95999*723145000 + 76698*(1073741824*V) ≤ (↑(∑ i ∈ H, m i) : ℝ)) ∧
      (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (z (x i))
          (MvPolynomial.monomial (es j) (1:K)) k).rank : ℝ)) ≤
        1073741824 * rank D (rows 69216 129408 9216 453024) 96000 +
          D.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8)) := by
  classical
  have hf (j : κ) (hj : j ∈ S) : F j ≠ 0 := by
    have := hd j hj
    intro he'
    simp [he'] at this
  have hl (a : K) (ha : a ∈ univ.map x) :=
    linear_orders a (z a) R G hgd (fun j hj => hgp j hj a ha)
  choose! l hl using hl
  have hnon (j : κ) (hj : j ∈ S) (a : K) := exists_two_orders a (z a) (hf j hj)
  choose! b y hnon using hnon
  have h₁ := hp
  rw [hfactor] at h₁
  have h₂' := left_ne_zero_of_mul h₁
  have hP : P ≠ 0 := by
    intro he'
    simp [he'] at h₂'
  have hbound (j : ℕ) (hj : j ≤ (B top).natDegree) :
      ((B top).coeff j).natDegree+j*536870911 ≤ Δ+8-2*536870911 := by
    have := hcap j hj
    omega
  have hbudget := factor_budget S F hp hfactor hbound
  refine factored_adaptive x z g l hn hne hsize hb hv hv' S F b y
    (fun j => excess (F j) 536870911) h₂ hfactor hP hl hc ?_ hd hU hh hd'
    (fun j hj => height_degree_bound (hf j hj) _) hr hprim (fun j hj a _ => hnon j hj a)
    (height_coeff (right_ne_zero_of_mul h₂') 536870911) hmsg ?_ D hD es he
  · intro a ha
    obtain ⟨e,hw,hdg,hp'⟩ := hg a ha
    exact primitive_cap (hc a ha) hw hdg hp'
  · intro H hH
    have hx := hcap 0 (Nat.zero_le _)
    have ht := htight H hH
    omega

#print axioms from_coefficient
end ProximityGap.GradedCurvature
