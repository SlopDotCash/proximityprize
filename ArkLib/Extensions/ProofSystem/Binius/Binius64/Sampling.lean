/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Domain
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Uniform GHASH sampling

The sampler maps the uniform 128-bit vector through the GHASH polynomial-basis equivalence.
-/

@[expose] public section

namespace Binius.Binius64

/-- Sample a GHASH field element uniformly by its 128 polynomial-basis bits. -/
@[instance_reducible]
def sampleableGhash : SampleableType Ghash :=
  SampleableType.ofEquiv BF128Ghash.equivBitVec.symm

/-- The GHASH field has one element for each 128-bit vector. -/
theorem card_ghash : Fintype.card Ghash = 2 ^ 128 := by
  rw [Fintype.card_congr BF128Ghash.equivBitVec, Fintype.card_bitVec]

end Binius.Binius64
