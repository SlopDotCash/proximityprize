/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
import ArkLib.Extensions.Commitments.Functional.Akita.WeakBinding
import ArkLib.Extensions.Data.Lattices.CyclotomicRing.SetupView

/-!
# Three collision tags on a single shared setup

All three views read the same row $[1,4]$ over the field of order eleven. Both
$[1,1]$ and $[-2,-1]$ give five. The partials $[1,0]$ and $[-2,-2]$ both give one.
Each pair of openings changes only one component of the source or the partials.

Parts of this file were produced with OpenAI Codex.
-/

open Akita Akita.FoldShape ArkLib.Lattices VanishingCheck.DigitRange

namespace ArkLibTest.WeakBinding

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F : FoldShape where
  source := ⟨⟨1, 1, 1, 1, 2, 0, 0, by decide, by decide⟩, 2, 1, 4, 4, .b4, 1⟩
  degree := 0
  rank := 1
  le := by decide

private abbrev K := ZMod 11
private abbrev R := PrimePowTwoRing 11 0

private def setup : Fin 2 → K := ![1, 4]
private abbrev Tail (t : Tag) :=
  Fin (2 - F.height t * F.width t * 2 ^ F.exponent t) → K

private def view (t : Tag) :
    (Fin 2 → K) ≃ PolyMatrix (PrimePowTwoRing 11 (F.exponent t)) (F.height t) (F.width t) ×
      Tail t :=
  SetupView.split _ _ _ (by cases t <;> decide)

private def st : F.Commitments 11 := ⟨fun t ↦ (view t setup).1, fun _ ↦ ![5], ![1]⟩

private def ev : F.Evaluation 11 K where
  position := ![-2, 3]
  observe a := a.1.coeff 0
  block := ![1]
  weight := ![1]
  value := 1

private def x : F.Opening 11 where
  src := ⟨fun _ _ ↦ ![1, 1], fun _ _ ↦ ![1, 1]⟩
  factors := fun _ _ ↦ 1
  digits := ![1, 0]

private def a : F.Opening 11 :=
  { x with src.blocks := fun _ _ ↦ ![-2, -1], factors := fun _ _ ↦ -1 }

private def b : F.Opening 11 := { x with src.digits := fun _ _ ↦ ![-2, -1] }
private def d : F.Opening 11 := { x with digits := ![-2, -2] }

private theorem row (z : PolyVec R 2) (h : (![![1, 4]] : PolyMatrix R 1 2) *ᵥ z = ![1]) :
    st.matrix .opening *ᵥ z = st.v := by
  have hD : (show PolyMatrix R 1 2 from st.matrix .opening) = ![![1, 4]] := by
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j <;> decide +kernel
  change (show PolyMatrix R 1 2 from st.matrix .opening) *ᵥ z = ![1]
  rw [hD]
  exact h

private theorem valid : x.Weak st ev 1 1 := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, ?_⟩,
    ⟨fun _ _ ↦ isUnit_one, by decide +kernel, by decide +kernel⟩,
    ⟨row _ (by decide +kernel), ?_⟩⟩, by decide +kernel, by decide +kernel⟩
  · intro p i j l
    apply (residual_eq_zero_iff _ _).mp
    revert p i j l
    decide +kernel
  · intro j l
    apply (residual_eq_zero_iff _ _).mp
    revert j l
    decide +kernel

private theorem validA : a.Weak st ev 1 2 :=
  ⟨⟨⟨by decide +kernel, valid.source.outer, valid.source.balanced⟩,
    ⟨fun _ _ ↦ isUnit_one.neg, by decide +kernel, by decide +kernel⟩,
    valid.opening⟩, by decide +kernel, valid.scalar⟩

private theorem validB : b.Weak st ev 1 1 := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, ?_⟩,
      ⟨valid.certificate.unit, valid.certificate.factor, valid.certificate.scaled⟩,
      valid.opening⟩,
    valid.partials, valid.scalar⟩
  intro p i j l
  apply (residual_eq_zero_iff _ _).mp
  revert p i j l
  decide +kernel

private theorem validD : d.Weak st ev 1 1 := by
  refine ⟨⟨valid.source, valid.certificate, ⟨row _ (by decide +kernel), ?_⟩⟩,
    by decide +kernel, by decide +kernel⟩
  intro j l
  apply (residual_eq_zero_iff _ _).mp
  revert j l
  decide +kernel

private def result (r : ℕ) (y : F.Opening 11) : Option Tag :=
  SharedSetup.successTag view (F.short r) setup (collision x y)

example : (result 3 a).isSome = true :=
  successTag_of_weak view setup (fun _ ↦ rfl) valid validA
    (.inl fun h ↦ (by decide +kernel : x.src.blocks ≠ a.src.blocks) (congrArg _ h))

example : (result 2 b).isSome = true :=
  successTag_of_weak view setup (fun _ ↦ rfl) valid validB
    (.inl fun h ↦ (by decide +kernel : x.src.digits ≠ b.src.digits) (congrArg _ h))

example : (result 2 d).isSome = true :=
  successTag_of_weak view setup (fun _ ↦ rfl) valid validD (.inr (by decide +kernel))

example : result 3 a = some .inner := by decide +kernel
example : result 2 a = none := by decide +kernel
example : result 2 b = some .outer := by decide +kernel
example : result 2 d = some .opening := by decide +kernel
example : result 3 { x with factors := a.factors } = none := by decide +kernel

example : ¬ x.Weak st { ev with value := 0 } 1 1 := by
  intro h
  exact (by decide +kernel : ev.scalar x.evaluation ≠ 0) h.scalar

example : ¬ x.Weak st { ev with position := 0 } 1 1 := by
  intro h
  exact (by decide +kernel : x.evaluation 0 0 ≠ dot 0 (x.src.message 0 0)) (h.partials 0 0)

example : ev.scalar (fun p i ↦ dot ev.position (x.src.message p i)) = 1 :=
  valid.scalar_eq

private def bad : F.Opening 11 := { x with digits := ![5, -1] }

example : st.matrix .opening *ᵥ bad.digits = st.v := row _ (by decide +kernel)

example : ¬ bad.Weak st ev 1 1 := by
  intro h
  have h0 := h.opening.balanced (0 : Fin 2) (0 : Fin 1)
  exact (by decide +kernel : residual .b4 ((bad.digits (0 : Fin 2)).1.coeff 0) ≠ 0)
    ((residual_eq_zero_iff _ _).mpr h0)

private abbrev mixed : FoldShape where
  source := ⟨⟨2, 2, 1, 1, 2, 1, 0, by decide, by decide⟩, 2, 1, 4, 4, .b4, 1⟩
  degree := 0
  rank := 1
  le := by decide

private def mixedDigits : mixed.Opening 11 where
  src := ⟨0, 0⟩
  factors := 1
  digits := ![1, 0, 0, 0, 0, 1, 1, -1, -1, 1, 1, 0, 0, -2, 1, 1]

example : (mixedDigits.evaluation 0 1).1.coeff 0 = 4 := by decide +kernel
example : (mixedDigits.evaluation 0 1).1.coeff 1 = -3 := by decide +kernel
example : (mixedDigits.evaluation 1 0).1.coeff 0 = 3 := by decide +kernel
example : (mixedDigits.evaluation 1 1).1.coeff 1 = 5 := by decide +kernel

end ArkLibTest.WeakBinding
