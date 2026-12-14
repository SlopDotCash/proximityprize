/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Security.PermutationProgramming.PermutationTrace

/-! # Kernel dependencies of PermutationTrace -/

run_cmd do
  for decl in [``OracleComp.PermutationTrace.map_inverseAnswer_uniformExtensions,
      ``OracleComp.PermutationTrace.lazyRunWith_eq_eagerRunWith] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
