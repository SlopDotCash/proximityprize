/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (be032f7c220f59bf2f39cca2a7b83b71dac1b531).
-/
import ArkLib.Extensions.Commitments.Functional.Akita.PartialBinding
import ArkLib.Extensions.Data.Lattices.CyclotomicRing.SetupView

/-!
# A collision at the balanced digit diameter

The row $[1,1]$ sends both $[1,-2]$ and $[-2,1]$ to $-1$. Their difference reaches
the base-four diameter of three over the field of order eleven.
The degree-one ring uses four evaluation points, as it could in a batch with a
degree-two block.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Ajtai.InnerOuter (cyclotomicPresentation)
open Akita CompPoly RingSwitching.Lift VanishingCheck.DigitRange

namespace ArkLibTest.PartialBinding

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev F := ZMod 11
private abbrev Cell := PrimePowTwoRing 11 0

private def view (_ : Unit) : (Fin 2 → F) ≃ PolyMatrix Cell 1 2 × (Fin 0 → F) :=
  SetupView.split 0 1 2 (by decide)

private def short (radius : ℕ) (_ : Unit) (z : PolyVec Cell 2) : Bool :=
  decide (vecLInftyNorm _ z ≤ radius)

private def digit (a : F) : Cell :=
  ⟨CPolynomial.C a, (primePowTwoModulus 11 0).reduce_eq_self_of_degree_lt
    (Polynomial.degree_lt_degree (by
      rw [← CPolynomial.natDegree_toPoly (primePowTwoModulus 11 0).φ,
        primePowTwoModulus_natDegree, CPolynomial.C_toPoly]
      simp))⟩

private def opening (a : Fin 2 → F) : PartialOpening 11 0 1 2 where
  z := fun j ↦ digit (a j)
  ρ := fun _ ↦ 0
  hρ := fun _ ↦ by simp [CPolynomial.toPoly_zero]

private def loc (j : Fin 2) (_ : Fin (2 ^ 0)) (_ : Fin 1) : Fin 2 := j

private theorem checked (a : Fin 2 → F) (hs : a 0 + a 1 = -1)
    (ha : ∀ j, residual .b4 (a j) = 0) :
    PartialChecks (RingHom.id F) .b4 2 loc (view () 1).1 ![-1] (opening a) := by
  rw [show (view () 1).1 = (fun _ _ ↦ digit 1 : PolyMatrix Cell 1 2) by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j <;> decide +kernel]
  constructor
  · refine ⟨![1, 2, 3, 4], by decide, fun j ↦ ⟨fun i ↦ ?_, trivial⟩⟩
    rw [show (![-1] : PolyVec Cell 1) = fun _ ↦ digit (-1) by decide +kernel]
    simp [Presentation.rowSum, cyclotomicPresentation, opening, digit, Fin.sum_univ_two,
      CPolynomial.toPoly_one, CPolynomial.toPoly_zero, CPolynomial.C_toPoly,
      RingSwitching.evalAt_apply, hs]
  · refine ⟨fun x ↦ a (x 0), .node ![5, 6] (fun _ ↦ .leaf), ?_, ⟨by decide, fun _ ↦ trivial⟩, ?_⟩
    · intro j l
      rw [(by decide : ∀ i : Fin (2 ^ 0), i = 0) l]
      change (CPolynomial.C (a j)).coeff 0 = a j
      exact (by decide +kernel : ∀ u : F, (CPolynomial.C u).coeff 0 = u) _
    · intro i
      rw [NestedEvaluationTree.Vanishes]
      exact rangeSum_eq_zero .b4 _ (fun x ↦ (residual_eq_zero_iff .b4 _).mp (ha (x 0))) _

private def difference : PolyVec Cell 2 := (opening ![1, -2]).z - (opening ![-2, 1]).z

example : SharedSetup.successTag view (short 3) 1 (some ⟨(), difference⟩) = some () :=
  successTag_of_partial_collision view (short 3) 1 () rfl (by decide)
    (checked ![1, -2] (by decide) (by decide)) (checked ![-2, 1] (by decide) (by decide))
    (by decide +kernel)

example : vecLInftyNorm _ difference = 3 := by decide +kernel

example : SharedSetup.successTag view (short 2) 1 (some ⟨(), difference⟩) = none := by
  decide +kernel

example : ¬ PartialChecks (RingHom.id F) .b4 2 loc (view () 1).1 0 (opening ![1, -2]) := by
  intro h
  exact (by decide +kernel : (view () 1).1 *ᵥ (opening ![1, -2]).z ≠ 0) (h.mulVec_eq (by decide))

example : ¬ PartialChecks (RingHom.id F) .b4 2 loc (view () 1).1 ![-1] (opening ![2, -3]) := by
  intro h
  obtain ⟨z, hz, hlo, hhi⟩ := h.coeff_mem 0 0
  change -2 ≤ z at hlo
  change z < 2 at hhi
  interval_cases z <;> revert hz <;> decide +kernel

end ArkLibTest.PartialBinding
