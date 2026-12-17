/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Security.Composition.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.Completeness

/-!
# End-to-end completeness of the Binius64 single-oracle opening

The ring-switching head forwards the original oracle and a true product-sum claim.
The opening verifies that claim using the same input oracle and freshly drawn challenges.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Interactive OracleComp

/-- The composed native proof accepts a true source evaluation on the exact encoding of its
packed, zero-padded witness with probability one. -/
theorem oracleProof_perfectCompleteness (config : Fri.Config) (s : ℕ) :
    (oracleProof config s).completeness (.ofStateless (uniformDraw config))
      (exactEncodingRelation config s) Set.univ 0 := by
  unfold oracleProof
  apply OracleReduction.append_perfectCompleteness
  · exact head_perfectCompleteness config s _
  · exact fun _ => Interaction.oracleProof_perfectCompleteness config _

end Binius.Binius64.RingSwitchInteraction
