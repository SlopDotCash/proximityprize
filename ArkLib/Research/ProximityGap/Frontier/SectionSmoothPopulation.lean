/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionPopulation
import ArkLib.Research.ProximityGap.Frontier.SectionBranches
import ArkLib.Research.ProximityGap.Frontier.SectionSmooth

/-! # Proper section charges on a smooth one-fraction chart

A common triple of graph equations suffices when it supplies smooth
parameters near each target. The local algebra may vary by target.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.ExtendedGradeBudget
open MvPolynomial SectionHilbert

variable {K A T : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype T]

/-- Use the geometric data of a smooth parameter map in place of any
hypothesis on Hilbert growth. The denominator can be a nonzerodivisor in
a reducible algebra. The ambient algebra must impose both equations. -/
theorem smoothPopulation {H G : MvPolynomial (Fin 5) K} (hH : Prime H) (proper : ¬ H ∣ G)
    (φ : MvPolynomial (Fin 5) K →ₐ[K] A) (hh : φ H = 0) (hg : φ G = 0)
    {c : Cut} {q w d mu : ℕ} (hc : c ∈ tests)
    (hr : (q,w,d) ∈ LadderCeiling.cases) (ha : relevant c q w d mu)
    (hd : deg H = d) (hw : weightedTotalDegree (fun j => j.val) H = w)
    (hu : deg G ≤ c.spec.v) (hz : weightedTotalDegree (fun j => j.val) G ≤ c.spec.W)
    (t S u : A) (hs : Function.Injective (fun a : A => S*a))
    (hS : S ∈ levels φ d (w+1) 1) (hN : t*S ∈ levels φ d (w+1) 2)
    (hv : u ∈ levels φ d (w+1) 1)
    (g : Fin 3 → A) (hcost : ∀ j, g j ∈ graph (levels φ d (w+1)) t depth)
    (B : T → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Algebra (MvPolynomial (Fin 3) K) (B i)] [∀ i, IsScalarTower K (MvPolynomial (Fin 3) K) (B i)]
    [∀ i, Algebra.FormallySmooth (MvPolynomial (Fin 3) K) (B i)]
    (res : ∀ i, A →ₐ[K] B i) (ev : ∀ i, B i →ₐ[K] K)
    (coord : ∀ i j, res i (g j) = algebraMap (MvPolynomial (Fin 3) K) (B i) (MvPolynomial.X j))
    (vanish : ∀ i j, ev i (res i (g j)) = 0)
    (inj : Function.Injective (fun i => ev i (res i u))) :
    Fintype.card T ≤ c.test.sectionCap := by
  classical
  have atPoint (i : T) := smoothBranch (ev i)
    (fun j => by rw [← coord i j]; exact vanish i j)
  let p := fun i => Classical.choose (atPoint i)
  have hp (i : T) := Classical.choose_spec (atPoint i)
  apply population hH proper φ hh hg hc hr ha hd hw hu hz
  refine branchEstimate (T := T) φ d (w+1) t S u (g 0) (g 1) (g 2) depth hs hS hN hv
    (hcost 0) (hcost 1) (hcost 2) (fun i => (p i).comp (res i)) ?_ ?_ ?_
    (fun i => (ev i).comp (res i)) (fun i a => (hp i).2 (res i a)) inj
  all_goals
    intro i
    rw [AlgHom.comp_apply,coord]
    exact (hp i).1 _

#print axioms smoothPopulation
end ProximityGap.ExtendedGradeBudget
