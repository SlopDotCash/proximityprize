/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedInterpolation
import ArkLib.Research.ProximityGap.Frontier.GradedTop
import ArkLib.Research.ProximityGap.Frontier.QuadraticHitFamily

/-! # Quotient interpolation on tight last-quadratic families

Use all columns of the adaptive window, including their true parameter
widths. The top block supplies the grade cell, degree and coefficient
bounds. The rank theorem supplies the orders and the exceptional set.
The numerical margin, primitive sites, forward coefficient contacts,
exact local orders and hit hypotheses remain inputs.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial
noncomputable section
namespace ProximityGap.GradedQuotient
open GradedCurvature TriangularContact NewtonSylvester TraceBands TraceBands.Quadratic

def adaptiveWindow (V : ℝ) : Window :=
  ⟨536870911,129408,69216,9216,3,2,453024,
    ⌊95999*723145000 + 76698*(1073741824*V)⌋₊,186274093⟩

def adaptivePrice (D : Finset Tuple) (V : ℝ) : ℝ :=
  1073741824 * GradedCurvature.rank D (rows 69216 129408 9216 453024) 96000 +
    D.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8))

private theorem adaptive_cut {V : ℝ} (hv : 0 < V) {n : ℕ}
    (h : 95999*723145000 + 76698*(1073741824*V) ≤ (n : ℝ)) :
    (adaptiveWindow V).L ≤ n := by
  have hn : 0 ≤ 95999*723145000 + 76698*(1073741824*V) := by positivity
  exact (Nat.cast_le (α := ℝ)).mp ((Nat.floor_le hn).trans h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

set_option maxHeartbeats 1800000 in
theorem interpolate_tight
    (x : ι ↪ K) (z : K → K) (g : K → ℕ) (hn : Fintype.card ι = 1073741824)
    (hchar : ∀ d : ℕ, 0 < d → d ≤ 14 → (d : K) ≠ 0)
    {h V t : ℝ} {T : ℕ} (hb : Band h T V t) (hv : 0 < V) (hv' : V ≤ 1/1000)
    (G : DifferentialPolynomial K 4)
    (hd : MvPolynomial.weightedTotalDegree jetDegreeWeight G ≤ 16)
    (hw : MvPolynomial.weightedTotalDegree orderWt G ≤ 8)
    (hq : 2 ≤ MvPolynomial.weightedTotalDegree lastWt G)
    {lo : ℕ} (hl : lo ≤ (topBlock G).natDegree) (hh : ((topBlock G).natDegree : ℝ) ≤ h)
    {B : Key → K[X][X]} (htop : B top = topBlock G)
    (hc : ∀ a ∈ univ.map x, QuadraticContact B a (z a) (g a))
    (hg : ∀ a ∈ univ.map x, ∃ e : Key, wt e ≤ 8 ∧
      (B e).natDegree + len e ≤ 16 ∧ (B e).map (evalRingHom a) ≠ 0)
    (hlocal : ∀ i, SatisfiesLocalConstraints (g (x i)) (x i) (z (x i)) G)
    (hmax : ∀ i, ¬ SatisfiesLocalConstraints (g (x i)+1) (x i) (z (x i)) G)
    (L : Finset K[X]) (H : K[X] → Finset ι)
    (hsize : ∀ f ∈ L, (H f).card = 723145000)
    (hmsg : ∀ f ∈ L, f.natDegree ≤ 536870911 ∧ ∀ i ∈ H f, f.eval (x i) = z (x i))
    (htight : ∀ f ∈ L, differentialWeightedDegree 536870911 G + 186274093 ≤
      (∑ i ∈ H f, g (x i)) + T)
    (hpay : ∀ f ∈ L, (∑ i ∈ H f, g (x i)) ≤
      differentialWeightedDegree 536870911 G + 186274093)
    (D : Finset Tuple) (hD : ∀ d : Tuple, d.wt ≤ 69216 → d.r ≤ 9216 → d ∈ D)
    (hm : Margin (adaptiveWindow V) ⟨lo+2,8,2,3*lo+10⟩ (adaptivePrice D V)) :
    L.card ≤ (topBlock G).natDegree ∨
    ∃ E : Finset K[X], E ⊆ L ∧ E.card ≤ (topBlock G).natDegree ∧
      ∃ i < 9217, ∃ Q ∈ windowSpace (adaptiveWindow V) G i 0,
        ¬ G ∣ Q ∧ ∀ f ∈ L, f ∉ E → differentialSpecialization Q f = 0 := by
  classical
  let r := adaptiveWindow V
  have hr : 4 < r.D := by change 4 < 536870911; decide
  have hp := top_nonzero G hw hq
  have hne : G ≠ 0 := by
    intro he
    simp [he, topBlock] at hp
  have hp' : B top ≠ 0 := by rwa [htop]
  have hdeg : (B top).natDegree ≤ 14 := by rw [htop]; exact top_degree G hd
  have hh' : ((B top).natDegree : ℝ) ≤ h := by rwa [htop]
  have hcap : ∀ j ≤ (B top).natDegree,
      ((B top).coeff j).natDegree + j*536870911 + 2*536870911 ≤
        differentialWeightedDegree 536870911 G + 8 := by
    rw [htop]
    exact top_cap G r hr hp
  let : Fintype (exponents r G 0 0) := (exponents_finite r G hr 0 0).fintype
  let es := fun e : exponents r G 0 0 => e.val
  have hfit : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j)) :=
    fun j => initial_fits r G rfl rfl j.property
  rcases tight_family x z g hn hchar hb hv hv' hp' hdeg hh' hcap hc hg L H
      hsize hmsg htight D hD es hfit with small | ⟨E,m,hE,hsizeE,hcut,hprice⟩
  · rw [htop] at small
    exact Or.inl small
  rw [htop] at hsizeE
  have hz := top_valid G r rfl rfl hp hl
  obtain ⟨i,hi,Q,hQ,hnd,hvan⟩ := interpolate r G m (fun j => g (x j)) x
    (fun j => z (x j)) x.injective hr (by change 3*129408 ≤ 453024; decide)
    rfl rfl hne (by change 536870911 ≤ 3*186274093; decide) hz (by change 0 < 2; decide)
    hm hprice hlocal hmax (L \ E) H
    (fun f hf => hmsg f (mem_sdiff.mp hf).1)
    (fun f hf => adaptive_cut hv (hcut f (mem_sdiff.mp hf).1 (mem_sdiff.mp hf).2))
    (fun f hf => hpay f (mem_sdiff.mp hf).1)
  exact Or.inr ⟨E,hE,hsizeE,i,hi,Q,hQ,hnd,fun f hf he => hvan f (mem_sdiff.mpr ⟨hf,he⟩)⟩

#print axioms interpolate_tight
end ProximityGap.GradedQuotient
