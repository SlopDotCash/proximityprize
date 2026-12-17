/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (c58c040c3d40a1dc3fd637c6a05e60adef321906).
-/
import ArkLib.Extensions.Commitments.Functional.Akita.Slicing

/-!
# Two polynomials with three blocks and two slices

The first slice has one block per polynomial. Each block has two degree-two digits.
The outer ring has degree one. The second slice fills both slots of each polynomial.

Parts of this file were produced with OpenAI Codex.
-/

open Akita ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus

namespace ArkLibTest.Slicing

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev L : SliceLayout := ⟨2, 3, 2, 1, 2, 1, 0, by decide, by decide⟩
private def digits : L.Digits 17 := fun p i t ↦
  (Rq.powTwoCoeffEquiv 1).symm fun k ↦ (1 + 5 * p.val + 3 * i.val + 2 * t.val + k.val : ℕ)

private def row (s : Fin 2) : Fin 16 → ZMod 17 :=
  fun j ↦ (L.input digits s j).1.coeff 0

example : row 0 = ![1, 3, 2, 4, 0, 0, 0, 0, 6, 8, 7, 9, 0, 0, 0, 0] := by decide +kernel
example : row 1 = ![4, 6, 5, 7, 7, 9, 8, 10, 9, 11, 10, 12, 12, 14, 13, 15] := by decide +kernel

example (x : L.Digits 17) (h : L.input x = L.input digits) : x = digits :=
  L.input_injective h

end ArkLibTest.Slicing
