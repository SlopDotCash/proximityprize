/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
import ArkLib.OracleReduction.FiatShamir.DuplexSponge.Defs
import ArkLib.Data.Hash.DomainSep

/-! Both duplex-sponge APIs can be imported by the same caller. -/

namespace ArkLibTest.Compatibility.DuplexSponge

/-- Matching rates and widths give the same capacity in the two models. -/
theorem capacity_eq (U : Type) [size : SpongeSize U] [legacy : LegacyDuplex.SpongeSize]
    (width : size.N = legacy.N) (rate : size.R = legacy.R) :
    SpongeSize.C U = LegacyDuplex.SpongeSize.C := by
  simp only [SpongeSize.C, LegacyDuplex.SpongeSize.C, width, rate]

#check ProtocolSpec.Codec
#check ProtocolSpec.LegacyCodec
#check Prover.duplexSpongeFiatShamir
#check Prover.legacyDuplexSpongeFiatShamir
#print axioms capacity_eq

end ArkLibTest.Compatibility.DuplexSponge
