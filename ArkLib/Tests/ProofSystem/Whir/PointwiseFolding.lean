/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.SingleRound.Folding

/-! # Pointwise folding and the canonical iterated word fold -/

run_cmd do
  for decl in [``Whir.Spec.foldAtPoint_eq_foldWord,
      ``Whir.Spec.foldAtPointRec_eq_iteratedFoldWord] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
