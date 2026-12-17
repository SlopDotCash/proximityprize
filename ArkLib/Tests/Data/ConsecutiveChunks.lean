/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ToMathlib.List.SplitLengths
import ArkLib.Extensions.Data.Fin.ConsecutiveChunks

/-! # Kernel dependencies of ConsecutiveChunks -/

run_cmd do
  for decl in [``Fin.nodup_disjoint_of_consecutiveChunks?_eq_some,
      ``Fin.length_getElem_eq_remainder_of_last,
      ``Fin.count_flatten_of_consecutiveChunks?_eq_some] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
