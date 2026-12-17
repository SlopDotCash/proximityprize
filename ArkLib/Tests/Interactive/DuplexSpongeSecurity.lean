/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Completeness
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Soundness
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness

/-! # Kernel dependencies of the duplex-sponge security theorems -/

run_cmd do
  for decl in [
      ``Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_perfectCompleteness_fixed,
      ``Interactive.DuplexSponge.Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith,
      ``Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_soundness,
      ``Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
