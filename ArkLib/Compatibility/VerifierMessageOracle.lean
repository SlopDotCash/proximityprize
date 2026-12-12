/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.OracleReduction.ProtocolSpec.Basic

/-! # Challenge-oracle names for transcript-based clients

Both historical names use the canonical verifier-message oracle, with the same dependent
key and response types. The table and its sampling law remain owned by the canonical API.
-/

namespace ProtocolSpec

alias srChallengeOracle := srVerifierMessageOracle
alias fsChallengeOracle := fsVerifierMessageOracle

end ProtocolSpec
