/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
import ArkLib.Extensions.Commitments.Functional.Akita.SourceBinding

/-!
# Source collisions with and without a change of digits

Over the field of order eleven, both rows of the inner matrix sum the two source
entries. The outer matrix subtracts the two equal digits. The outer collision
attains the full diameter of the base-four alphabet.

Parts of this file were produced with OpenAI Codex.
-/

open Akita Akita.SourceShape ArkLib.Lattices VanishingCheck.DigitRange

namespace ArkLibTest.SourceBinding

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev S : SourceShape where
  layout := ⟨1, 1, 1, 2, 1, 0, 0, by decide, by decide⟩
  entries := 2
  depth := 1
  base := 4
  radix := 4
  alphabet := .b4
  outerRows := 1

private def key : S.Key 11 := ⟨![![1, 1], ![1, 1]], ![![1, -1]]⟩
private def x : S.Source 11 := ⟨fun _ _ ↦ ![1, 0], fun _ _ ↦ ![1, 1]⟩
private def y : S.Source 11 := ⟨fun _ _ ↦ ![0, 1], fun _ _ ↦ ![1, 1]⟩
private def z : S.Source 11 := ⟨fun _ _ ↦ ![-2, 0], fun _ _ ↦ ![-2, -2]⟩
private def c : S.Factors 11 := fun _ _ ↦ 1
private def d : S.Factors 11 := fun _ _ ↦ -1

private theorem ox : x.Opens key 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro p i j l
  exact ⟨1, by decide, Or.inl (by revert p i j l; decide +kernel)⟩

private theorem oy : y.Opens key 0 :=
  ⟨by decide +kernel, by decide +kernel, ox.balanced⟩

private theorem oz : z.Opens key 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro p i j l
  exact ⟨1, by decide, Or.inr (by revert p i j l; decide +kernel)⟩

private theorem cx : x.Certified c 1 1 :=
  ⟨fun _ _ ↦ isUnit_one, by decide +kernel, by decide +kernel⟩

private theorem cy : y.Certified d 1 1 :=
  ⟨fun _ _ ↦ isUnit_one.neg, by decide +kernel, by decide +kernel⟩

private theorem cz : z.Certified d 1 2 :=
  ⟨fun _ _ ↦ isUnit_one.neg, by decide +kernel, by decide +kernel⟩

example : (collision x y c d).any (key.accepts 2) = true :=
  accepts_collision_of_decode_ne id ox oy cx cy (by decide +kernel)

example : (collision x z c d).any (key.accepts 3) = true :=
  accepts_collision ox oz cx cz (fun h ↦ (by decide +kernel : x.digits ≠ z.digits)
    (congrArg Source.digits h))

example : (collision x y c d).any (fun
    | .inl v => decide (v 0 = -1 ∧ v 1 = 1)
    | .inr _ => false) = true := by decide +kernel

example : (collision x z c d).any (fun
    | .inl _ => false
    | .inr v => decide (v (0 : Fin 2) = 3 ∧ v (1 : Fin 2) = 3)) = true := by decide +kernel

example : collision x x c d = none := by decide +kernel
example : (collision x y c d).any (key.accepts 0) = false := by decide +kernel
example : ModuleSIS.relation _ (within 2) key.B ![3, 3] = false := by decide +kernel

example : ¬ x.Opens key (fun _ ↦ ![1]) := by
  intro h
  exact (by decide +kernel : key.commit x.digits ≠ fun _ ↦ ![1]) h.outer

example : ¬ x.Certified c 1 0 := by
  intro h
  exact (by decide +kernel : ¬ _ ≤ 0) (h.scaled 0 0)

end ArkLibTest.SourceBinding
