/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.AbsorbTrace

/-! # Kernel dependencies of AbsorbTrace -/

run_cmd do
  for decl in [``Interactive.DuplexSponge.AbsorbTraceProof.matchesSalt_unique,
      ``Interactive.DuplexSponge.AbsorbTraceProof.absorbTrace_of_mem_support_withQueryLog,
      ``Interactive.DuplexSponge.AbsorbTraceProof.prEvent_prefixCandidate_le] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
