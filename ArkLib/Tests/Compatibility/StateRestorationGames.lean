/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness
import ArkLib.OracleReduction.FiatShamir.StateRestorationTransport

/-! The canonical salted game and the legacy transcript game coexist in one environment. -/

#check Prover.LegacyStateRestoration.Soundness
#check Prover.StateRestoration.Soundness
#check Extractor.LegacyStateRestoration
#check Extractor.StateRestoration
#check legacySrSoundnessGame
#check srSoundnessGame
#check Verifier.LegacyStateRestoration.knowledgeSoundness
#check Verifier.StateRestoration.knowledgeSoundness
