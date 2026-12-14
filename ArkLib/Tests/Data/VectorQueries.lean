/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.OracleComp.Vector

/-! # Kernel dependencies of VectorQueries -/

run_cmd do
  for decl in [``OracleComp.simulateQ_vectorOfFnM_id,
      ``OracleComp.withQueryLog_map,
      ``OracleComp.withQueryLog_ofFnM_const_length] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
