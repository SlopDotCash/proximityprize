/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Logup.Lookup.Language
import ArkLib.Extensions.ProofSystem.Logup.Lookup.Tuple.Provider
import ArkLib.Extensions.ProofSystem.Logup.Prover.Helpers

/-! # Kernel dependencies of LookupProvider -/

run_cmd do
  for decl in [``Logup.Lookup.checkIndices_eq_true,
      ``Logup.Lookup.inLanguage_iff_exists_validIndices,
      ``Logup.Lookup.exists_mapped_weighted_fiber_ne_zero,
      ``Logup.Lookup.Tuple.PreparedProvider.rawData_of_prepareRaw?_eq_some,
      ``Logup.Lookup.Tuple.PreparedProvider.get_coefficientTable,
      ``Logup.Prover.sum_helpers_eq_zero_of_base_balance] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
