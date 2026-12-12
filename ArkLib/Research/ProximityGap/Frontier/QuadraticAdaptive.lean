/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticTight
import ArkLib.Research.ProximityGap.Frontier.GradedAdaptive

/-! # Quadratic Adaptive, from factored coefficients to integer orders

At the signed half-rate parameters and over any injective grid,
the tight contact test is sufficient for the simultaneous hit threshold
and the sum of actual local ranks. No mark budgets or probabilities
are assumed. The input includes a factorization, weighted degree
bounds, primitive nonlinear factors with nonzero discriminants, and
regular nonroot hits.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open Polynomial
namespace ProximityGap.GradedCurvature

open TriangularContact NewtonSylvester TraceBands TraceBands.Quadratic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {K J : Type} [Field K] [Fintype J]

set_option maxHeartbeats 1200000 in
theorem factored_adaptive
    (x : ι ↪ K) (z : K → K) (g l : K → ℕ) (hn : Fintype.card ι = 1073741824)
    {A : Finset (Finset ι)} (hne : A.Nonempty) (hsize : ∀ H ∈ A, H.card = 723145000)
    {h V t : ℝ} {T : ℕ} (hb : Band h T V t) (hv : 0 < V) (hv' : V ≤ 1/1000)
    {B : Key → K[X][X]} {P : K[X]} {L : K[X][X]} {R : ℕ}
    (S : Finset κ) (F : κ → K[X][X]) (b y : κ → K → ℕ) (E : κ → ℕ)
    (h₂ : (2:K) ≠ 0) (hfactor : B top = Polynomial.C P * L * ∏ j ∈ S, F j) (hp : P ≠ 0)
    (hl : ∀ a ∈ univ.map x, TwoOrders L a (z a) (l a) 0)
    (hc : ∀ a ∈ univ.map x, QuadraticContact B a (z a) (g a))
    (hg : ∀ a ∈ univ.map x, g a ≤ 24)
    (hd : ∀ j ∈ S, 2 ≤ (F j).natDegree)
    (hU : (∑ j ∈ S, (F j).natDegree) ≤ 14)
    (hh : (↑(∑ j ∈ S, (F j).natDegree) : ℝ) ≤ h)
    (hd' : ∀ j ∈ S, (F j).derivative.natDegree = (F j).natDegree-1)
    (hdeg : ∀ j ∈ S, DegreeBound (F j) (F j).natDegree 536870911 (E j) 0)
    (hr : ∀ j ∈ S, resultant (F j) (F j).derivative ≠ 0)
    (hprim : ∀ j ∈ S, ∀ a ∈ univ.map x, (F j).map (evalRingHom a) ≠ 0)
    (hord : ∀ j ∈ S, ∀ a ∈ univ.map x, TwoOrders (F j) a (z a) (b j a) (y j a))
    (hlin : ∀ j ≤ L.natDegree, (L.coeff j).natDegree + j*536870911 ≤ R)
    (hmsg : ∀ H ∈ A, ∃ f : K[X], f.natDegree ≤ 536870911 ∧ L.eval f ≠ 0 ∧
      ∀ i ∈ H, f.eval (x i) = z (x i))
    (htight : ∀ H ∈ A, 1260015907 + 536870911*(∑ j ∈ S, (F j).natDegree) +
      R + P.natDegree + (∑ j ∈ S, E j) ≤ (∑ i ∈ H, g (x i)) + T)
    (D : Finset Tuple) (hD : ∀ d : Tuple, d.wt ≤ 69216 → d.r ≤ 9216 → d ∈ D)
    (es : J → JetVariable 4 →₀ ℕ)
    (he : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j))) :
    ∃ m : ι → ℕ,
      (∀ H ∈ A, 95999*723145000 + 76698*(1073741824*V) ≤ (↑(∑ i ∈ H, m i) : ℝ)) ∧
      (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (z (x i))
          (MvPolynomial.monomial (es j) (1:K)) k).rank : ℝ)) ≤
        1073741824 * rank D (rows 69216 129408 9216 453024) 96000 +
          D.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8)) := by
  let U := ∑ j ∈ S, (F j).natDegree
  let w : ι → ℝ := fun i => (charge8 (g (x i)) (l (x i)) U : ℝ)/8
  let v : ι → ℝ := fun i => P.rootMultiplicity (x i)
  have hcard : (univ.map x).card = 1073741824 := by rw [card_map,card_univ,hn]
  obtain ⟨hpoint,hfirst,hsecond⟩ := aggregate (univ.map x) S F z b y E l g
    (D := 536870911) (by omega) h₂ hfactor hp hl hc hg hd hU hd' hdeg hr hprim hord
  rw [hcard,sum_map,sum_map] at hfirst hsecond
  refine adaptive hn hne hsize hb hh (E := ↑(∑ j ∈ S, E j)) hv hv' w v
    ?_ ?_ ?_ ?_ D hD x (fun i => z (x i)) es he
  · intro i
    obtain ⟨h₁,h₂'⟩ := hpoint (x i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    unfold w v U
    have ha := Nat.cast_le (α := ℝ) |>.mpr h₁
    have hc' := Nat.cast_le (α := ℝ) |>.mpr h₂'
    push_cast at ha hc' hh ⊢
    refine ⟨by positivity,by linarith,by positivity,by linarith⟩
  · have h₁ := Nat.cast_le (α := ℝ) |>.mpr hfirst
    push_cast at h₁ ⊢
    simp only [w,v,U,← sum_div]
    linarith only [h₁]
  · have h₁ := Nat.cast_le (α := ℝ) |>.mpr hsecond
    push_cast at h₁ ⊢
    simp only [w,v,U,← sum_div]
    linarith only [h₁]
  · intro H hH
    obtain ⟨f,hf,hnf,hfz⟩ := hmsg H hH
    have ht := tight_marks (univ.map x) (H.map x) z g l (P := P) (U := U)
      (E := ∑ j ∈ S, E j) (T := T) (by rw [card_map,hsize H hH])
      (fun a ha => hl a ((map_subset_map.mpr (subset_univ H)) ha)) hlin hf hnf
      (by intro a ha; obtain ⟨i,hi,rfl⟩ := mem_map.mp ha; exact hfz i hi)
      (by rw [sum_map]; exact htight H hH)
    rw [sum_map,sum_map] at ht
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast at h₁ ⊢
    simp only [w,v,← sum_div]
    simp only [U] at h₁ ⊢
    push_cast at h₁ ⊢
    linarith only [h₁]

#print axioms factored_adaptive
end ProximityGap.GradedCurvature
