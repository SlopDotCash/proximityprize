/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/

import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction
import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.Modular
import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitch
import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.Unrolled
import CompPoly.Fields.Binary.Tower.Concrete.Basis

/-!
# Interactive FRI-Binius regression checks

Use a four-element ground field, separate packing and additive-domain bases, and two folds per
block. The Interactive verifiers agree with the reference verifiers on every transcript. The two
small-field openings use the same exact-encoding and proximity relations but different ordinary
soundness bounds.
-/

open ConcreteBinaryTower Module Sumcheck.Structured
open scoped Binius.FRIBinius NNReal

noncomputable section

namespace ArkLibTests.FRIBinius.Interaction

private abbrev 𝔽₂ := ConcreteBTField 0
private abbrev K := ConcreteBTField 1
private abbrev L := ConcreteBTField 3

local instance : Algebra K L := ConcreteBTFieldAlgebra (h_le := by decide)
local instance : Algebra 𝔽₂ L := ConcreteBTFieldAlgebra (h_le := by decide)
local instance : Fact (Fintype.card 𝔽₂ = 2) := ⟨(getBTFResult 0).fieldFintypeCard⟩
local instance : Fintype L := (getBTFResult 3).instFintype
local instance : SampleableType L := SampleableType.ofFintype L
local instance : Fact ((2 : ℕ) ∣ 2) := ⟨dvd_refl 2⟩

private def packingBasis : Basis (Fin (2 ^ 2)) K L := multilinearBasis 1 3 (by decide)
private def domainBasis : Basis (Fin 8) 𝔽₂ L := multilinearBasis 0 3 (by decide)

local instance : Fact (domainBasis 0 = 1) := ⟨by
  rw [domainBasis, multilinearBasis_apply]
  simp [Nat.getBit_zero_eq_zero]⟩

private theorem hRate : 2 + 2 < 8 := by decide
private theorem hDim : 4 = 2 + 2 := rfl

open Binius.FRIBinius.Interaction

example :=
  Binius.BinaryBasefold.Interaction.nativeEvaluationVerifier_agrees 𝔽₂ domainBasis 8
    (id : RingSwitching.MLPEvalStatement L 2 → _) (ϑ := 2) (h_rate := hRate)

example :=
  Binius.BinaryBasefold.Interaction.nativeEvaluationReduction_perfectCompleteness 𝔽₂ domainBasis 8
    (Equiv.refl (MultilinearPoly L 2)) id (ϑ := 2) (h_rate := hRate)

example :
    Modular.strictInputRelation 2 K packingBasis domainBasis (ϑ := 2) hRate hDim =
      Unrolled.strictInputRelation 2 K packingBasis domainBasis (ϑ := 2) hRate hDim := rfl

example :
    Modular.inputRelation 2 K packingBasis domainBasis (ϑ := 2) hRate hDim =
      Unrolled.inputRelation 2 K packingBasis domainBasis (ϑ := 2) hRate hDim := rfl

example :
    (Modular.reduction 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8).verifier.Agrees
      (Interactive.Legacy.embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (Binius.FRIBinius.RingSwitch.fullVerifier 2 K packingBasis domainBasis (ϑ := 2)
          hRate hDim 8)) :=
  Modular.verifier_agrees 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8

example :
    (Unrolled.reduction 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8).verifier.Agrees
      (Interactive.Legacy.embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (Binius.FRIBinius.Unrolled.fullVerifier 2 K packingBasis domainBasis (ϑ := 2)
          hRate hDim 8)) :=
  Unrolled.verifier_agrees 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8

example :=
  RingSwitch.perfectCompleteness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim

example :=
  And.intro (Modular.perfectCompleteness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)
    (Unrolled.perfectCompleteness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)

example :=
  And.intro (Modular.rbrKnowledgeSoundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)
    (Unrolled.rbrKnowledgeSoundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)

example :=
  And.intro (Modular.knowledgeSoundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)
    (Unrolled.knowledgeSoundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)

example :=
  And.intro (Modular.soundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)
    (Unrolled.soundness 2 K packingBasis domainBasis (ϑ := 2) hRate hDim 8)

end ArkLibTests.FRIBinius.Interaction
