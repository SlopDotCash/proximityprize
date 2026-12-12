/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib PR #1611 (4dd0c5255ce61133ac139924afd78b44cf4f6770).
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
