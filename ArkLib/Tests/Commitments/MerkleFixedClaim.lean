/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib PR #1611 (ddce50ecfc6360997130863634d4a87e696b08e3).
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Commitments.FunctionalCommitment.MerkleBinding

/-! # Merkle binding kernel dependencies -/

/-! Check the kernel dependencies of the exported statements. -/
run_cmd do
  for decl in [``FunctionalCommitment.Merkle.fixedClaimBindingAdvantage_le_birthday] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
