/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.EagerTable
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.LazyTable

/-! # Kernel dependencies of PermutationProgramming -/

run_cmd do
  for decl in [``Interactive.DuplexSponge.EagerTable.hybrid_table_eq_lazy,
      ``Interactive.DuplexSponge.LazyTable.hybrid_bad_eq_history_bad] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
