/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestFreshness

/-! # Kernel dependencies of HonestFreshness -/

run_cmd do
  for decl in [``Interactive.DuplexSponge.HonestFreshness.Invariant.of_step,
      ``Interactive.DuplexSponge.HonestFreshness.firstProgram,
      ``Interactive.DuplexSponge.HonestFreshness.firstNormal] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
