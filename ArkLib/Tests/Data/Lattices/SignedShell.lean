/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pdezk

Adapted from Verified-zkEVM/ArkLib PR #1707 (944d126b1b54adb0dc178579238b99c7209097b4).
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.Lattices.SignedShell

/-!
# Tests for fixed-weight signed integer vectors

Compare small shells with the Cartesian product of the coordinate alphabet. Check dense supports,
zero weight, and a weight larger than the dimension by kernel reduction.
-/

open ArkLib.Lattices.SignedIndex
namespace SignedShellTest

/-- Compare the shell elements and their count with direct enumeration for weights up to `d + 1`. -/
def grid {α : Type} (d : ℕ) (alphabet : List ℤ)
    (shell : ℕ → ℕ → Finset α) (read : α → List ℤ) : Bool :=
  let words := (List.replicate d alphabet).sections
  (List.range (d + 2)).all fun a => (List.range (d + 2)).all fun b =>
    let actual := shell a b
    let want := (words.filter fun w => w.all (fun z => z.natAbs ≤ 2) &&
      w.countP (·.natAbs = 1) == a && w.countP (·.natAbs = 2) == b).toFinset
    actual.image read == want && actual.card == want.card

/-- info: true -/
#guard_msgs in
#eval (List.range 5).all fun d => grid d [-2, -1, 0, 1, 2] (vectors d) List.ofFn

example : vectors 2048 1024 1025 = ∅ := by decide +kernel
example : (supports 32 31).card = 32 ∧ (supports 32 32).card = 1 := by decide +kernel

example : (vectors 0 0 0).card = 1 := by decide +kernel

end SignedShellTest

/-! Check the kernel dependencies of the exported statements. -/
run_cmd do
  for decl in [``ArkLib.Lattices.SignedIndex.mem_vectors,
      ``ArkLib.Lattices.SignedIndex.card_vectors] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
