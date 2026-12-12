/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticFactors
import ArkLib.Research.ProximityGap.Frontier.QuadraticFromCoefficient

/-! # Weighted Adaptive orders for arbitrary tight message families

The only loss is at most the ordinate degree of the leading
coefficient in exceptional messages. The proof constructs the
factorization, prices and common orders over the given field.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
namespace ProximityGap.GradedCurvature
open TriangularContact NewtonSylvester TraceBands TraceBands.Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J : Type} [Field K] [Fintype J]

set_option maxHeartbeats 1400000 in
theorem tight_family
    (x : ι ↪ K) (z : K → K) (g : K → ℕ) (hn : Fintype.card ι = 1073741824)
    (hchar : ∀ d : ℕ, 0 < d → d ≤ 14 → (d : K) ≠ 0)
    {h V t : ℝ} {T : ℕ} (hb : Band h T V t) (hv : 0 < V) (hv' : V ≤ 1/1000)
    {B : Key → K[X][X]} {Δ : ℕ} (hp : B top ≠ 0)
    (hdeg : (B top).natDegree ≤ 14) (hh : ((B top).natDegree : ℝ) ≤ h)
    (hcap : ∀ j ≤ (B top).natDegree,
       ((B top).coeff j).natDegree + j*536870911 + 2*536870911 ≤ Δ+8)
    (hc : ∀ a ∈ univ.map x, QuadraticContact B a (z a) (g a))
    (hg : ∀ a ∈ univ.map x, ∃ e : Key, wt e ≤ 8 ∧
      (B e).natDegree + len e ≤ 16 ∧ (B e).map (evalRingHom a) ≠ 0)
    (L : Finset K[X]) (H : K[X] → Finset ι)
    (hsize : ∀ f ∈ L, (H f).card = 723145000)
    (hmsg : ∀ f ∈ L, f.natDegree ≤ 536870911 ∧ ∀ i ∈ H f, f.eval (x i) = z (x i))
    (htight : ∀ f ∈ L, Δ+186274093 ≤ (∑ i ∈ H f, g (x i)) + T)
    (D : Finset Tuple) (hD : ∀ d : Tuple, d.wt ≤ 69216 → d.r ≤ 9216 → d ∈ D)
    (es : J → JetVariable 4 →₀ ℕ)
    (he : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j))) :
    L.card ≤ (B top).natDegree ∨
    ∃ (E : Finset K[X]) (m : ι → ℕ), E ⊆ L ∧ E.card ≤ (B top).natDegree ∧
      (∀ f ∈ L, f ∉ E → 95999*723145000 + 76698*(1073741824*V) ≤
          (↑(∑ i ∈ H f, m i) : ℝ)) ∧
      (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (z (x i))
          (MvPolynomial.monomial (es j) (1:K)) k).rank : ℝ)) ≤
        1073741824 * rank D (rows 69216 129408 9216 453024) 96000 +
          D.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8)) := by
  classical
  by_cases hsmall : L.card ≤ (B top).natDegree
  · exact Or.inl hsmall
  right
  let E := L.filter fun f => (B top).eval f = 0
  have hE : E.card ≤ (B top).natDegree := by
    by_contra! h
    apply hp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ E _ h
    exact fun f hf => (mem_filter.mp hf).2
  let A := (L \ E).image H
  have ha : A.Nonempty := by
    have hi : ¬ L ⊆ E := fun h => hsmall ((card_le_card h).trans hE)
    obtain ⟨f,hf,hf'⟩ := not_subset.mp hi
    exact ⟨H f,mem_image_of_mem _ (mem_sdiff.mpr ⟨hf,hf'⟩)⟩
  have hs (I : Finset ι) (hi : I ∈ A) : I.card = 723145000 := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact hsize f (mem_sdiff.mp hf).1
  obtain ⟨P,R,S,F,hfactor,hR,hS,hsum⟩ := factor_groups hp
  have hU : (∑ j ∈ S, (F j).natDegree) ≤ (B top).natDegree := by omega
  have hder (j : ℕ) (hj : j ∈ S) :=
    derivative_ok (hS j hj).1 (by have := (hS j hj).2; omega)
      (hchar _ (by have := (hS j hj).2; omega)
        ((single_le_sum (f := fun i => (F i).natDegree)
          (fun _ _ => Nat.zero_le _) hj).trans (hU.trans hdeg)))
  have hnf (I : Finset ι) (hi : I ∈ A) : ∃ f : K[X], f.natDegree ≤ 536870911 ∧
      (∏ j ∈ R, F j).eval f ≠ 0 ∧ ∀ i ∈ I, f.eval (x i) = z (x i) := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hnr⟩ := mem_sdiff.mp hf
    refine ⟨f,(hmsg f hm).1,?_,(hmsg f hm).2⟩
    intro h
    apply hnr
    exact mem_filter.mpr ⟨hm,by rw [hfactor,eval_mul,eval_mul,h,mul_zero,zero_mul]⟩
  have ht (I : Finset ι) (hi : I ∈ A) : Δ+186274093 ≤ (∑ i ∈ I, g (x i)) + T := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact htight f (mem_sdiff.mp hf).1
  have h₂ : (2:K) ≠ 0 := by simpa using hchar 2 (by decide) (by decide)
  obtain ⟨m,hcut,hcost⟩ := from_coefficient x z g hn ha hs hb hv hv' S F R F h₂ hfactor hp
    hcap hc hg (fun j hj => (hR j hj).2)
    (fun j hj a _ => primitive_site (hR j hj).1 (by rw [(hR j hj).2]; decide) a)
    (fun j hj => (hS j hj).2) (hU.trans hdeg) ((Nat.cast_le.mpr hU).trans hh)
    (fun j hj => (hder j hj).1) (fun j hj => (hder j hj).2)
    (fun j hj a _ => primitive_site (hS j hj).1 (by have := (hS j hj).2; omega) a)
    hnf ht D hD es he
  exact ⟨E,m,filter_subset _ _,hE,fun f hf hn' =>
    hcut (H f) (mem_image_of_mem _ (mem_sdiff.mpr ⟨hf,hn'⟩)),hcost⟩

#print axioms tight_family
end ProximityGap.GradedCurvature
