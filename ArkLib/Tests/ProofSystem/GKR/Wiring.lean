/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.GKR.Wiring

/-! # GKR wiring and degree-bound dependencies -/

run_cmd do
  for decl in [``GKR.layerMLE_eq_wiringPoly,
      ``GKR.honest_mem_relationRound,
      ``GKR.degreeOf_roundPolyFin_le,
      ``GKR.sum_roundPolyFin_eq,
      ``GKR.combine_check_passes,
      ``GKR.combine_output_claim] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
