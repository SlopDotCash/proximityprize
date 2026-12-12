/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirteenSeptics
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerOrbit
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.Tactic.NormNum

/-! # Thirteen codewords in a smooth half-rate ball at six errors -/

open Polynomial Finset Code
namespace ProximityGap.ThirteenSeptics
variable {F : Type} [Field F]

/-- In the prize conventions the code list size is at least thirteen
at radius 6/16 for every order-sixteen coset and every positive width. -/
theorem smooth [DecidableEq F] {I : Type} [Fintype I]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    13 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 8 : Set (I → F))) (6 / 16) := by
  classical
  obtain ⟨z, a, e, hz, he⟩ := SmoothPowerOrbit.reindex D hn
  obtain ⟨f, y, deg, inj, hit⟩ := thirteen hz
  let E : Fin 16 ↪ F := ⟨fun j => z ^ j.val, fun j k h => Fin.ext (hz.pow_inj j.isLt k.isLt h)⟩
  let w (i : Fin 13) (j : I) (_ : Fin m) := (f i).eval (z ^ (e j).val)
  let center' (j : I) (_ : Fin m) := y (e j)
  have unique : Function.Injective w := by
    intro i k h
    apply inj
    funext j
    simpa [w] using congrFun (congrFun h (e.symm j)) 0
  let W := univ.image w
  have size : W.card = 13 := (card_image_of_injective _ unique).trans (by simp)
  have ball : (W : Set (I → Fin m → F)) ⊆ closeCodewordsRel
      (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D 8 : Set (I → F)))
      center' (6 / 16) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    apply mem_closeCodewordsRel_iff.mpr
    constructor
    · intro j
      apply SmoothDomainMcaEquivalence.mem_code_scale (E := E)
        (w := fun x => (f i).eval (E x)) e a he
      exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f i) (deg i) (fun _ => rfl)
    · have enough : 10 ≤ Code.agree (w i) center' := by
        apply (hit i).trans
        unfold Code.agree
        apply card_le_card_of_injOn e.symm
        · intro j hj
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          funext k
          simpa [w, center'] using (mem_filter.mp hj).2
        · exact e.symm.injective.injOn
      have bound := relHammingDist_le_one_sub_div_of_le_agree enough
      norm_num [hn] at bound ⊢
      exact bound
  simpa [size] using encard_le_Lambda_of_subset_closeCodewordsRel ball

#print axioms smooth

end ProximityGap.ThirteenSeptics
