/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SyndromeLiftCount

/-! # Counting syndrome lifts by their labels -/

namespace ProximityGap.SyndromeDepth

variable {K V A I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

/-- Any label invariant classifying admissible lifts by their restrictions
to the syndrome space gives the same count. -/
theorem liftCount_eq_ncard_image (U : I → Submodule K V) (E : I → V →ₗ[K] A)
    (X : Submodule K V) (b : I → J)
    (h : ∀ i j, X ≤ U i → X ≤ U j → (b i = b j ↔ ∀ x ∈ X, E i x = E j x)) :
    liftCount U E X = (b '' {i | X ≤ U i}).ncard := by
  classical
  let f (i : I) (x : X) := E i x.val
  let S : Set (X → A) := {g | ∃ i, X ≤ U i ∧ f i = g}
  have rep (g) (hg : g ∈ S) : ∃ i, X ≤ U i ∧ f i = g := hg
  choose r hr heq using rep
  change S.ncard = _
  refine Set.ncard_congr (fun g hg => b (r g hg))
    (fun g hg => ⟨r g hg, hr g hg, rfl⟩) ?_ ?_
  · intro g g' hg hg' hb
    have hfun := (h _ _ (hr g hg) (hr g' hg')).mp hb
    rw [← heq g hg, ← heq g' hg']
    exact funext fun x => hfun x.val x.property
  · rintro _ ⟨i, hi, rfl⟩
    have hg : f i ∈ S := ⟨i, hi, rfl⟩
    exact ⟨f i, hg, (h _ _ (hr _ hg) hi).mpr fun x hx => congrFun (heq _ hg) ⟨x, hx⟩⟩

#print axioms liftCount_eq_ncard_image

end ProximityGap.SyndromeDepth
