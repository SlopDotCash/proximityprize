/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import ArkLib.Research.ProximityGap.Frontier.QuadraticHitFamily
import ArkLib.Research.ProximityGap.Frontier.GradedStack

/-! # Simultaneously satisfying the local equations outside a forbidden space

Choose a subspace of forbidden coefficient vectors before choosing
the individual site orders. A single numerical surplus suffices to
produce one coefficient vector outside that space satisfying all
local equations, with the same order sum on every retained message
bounded from below.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
namespace ProximityGap.GradedCurvature
open TriangularContact NewtonSylvester TraceBands TraceBands.Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J : Type} [Field K] [Fintype J]

set_option maxHeartbeats 1400000 in
theorem escape_forbidden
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
    (he : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j)))
    (W : Submodule K (J → K))
    (hsurplus : 1073741824 * rank D (rows 69216 129408 9216 453024) 96000 +
      D.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8)) +
      Module.finrank K W < (Fintype.card J : ℝ)) :
    L.card ≤ (B top).natDegree ∨
    ∃ (E : Finset K[X]) (m : ι → ℕ) (u : J → K), E ⊆ L ∧ E.card ≤ (B top).natDegree ∧
      (∀ f ∈ L, f ∉ E → 95999*723145000 + 76698*(1073741824*V) ≤
          (↑(∑ i ∈ H f, m i) : ℝ)) ∧
      u ∉ W ∧ (stack m x (fun i => z (x i)) es).mulVec u = 0 := by
  rcases tight_family x z g hn hchar hb hv hv' hp hdeg hh hcap hc hg L H
    hsize hmsg htight D hD es he with small | ⟨E,m,hE,hsizeE,hcut,hprice⟩
  · exact Or.inl small
  right
  have hk := kernel_dimension m x (fun i => z (x i)) es hprice
  let A := stack m x (fun i => z (x i)) es
  have bad : ¬ LinearMap.ker A.mulVecLin ≤ W := by
    intro hle
    have hbound : (Module.finrank K (LinearMap.ker A.mulVecLin) : ℝ) ≤
        Module.finrank K W := Nat.cast_le.mpr (Submodule.finrank_mono hle)
    exact hsurplus.not_ge (hk.trans (add_le_add le_rfl hbound))
  obtain ⟨u,hu,hout⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.ker A.mulVecLin : Set (J → K)) ⊆ (W : Set (J → K)) from bad)
  exact ⟨E,m,u,hE,hsizeE,hcut,hout,LinearMap.mem_ker.mp hu⟩

#print axioms escape_forbidden

end ProximityGap.GradedCurvature
