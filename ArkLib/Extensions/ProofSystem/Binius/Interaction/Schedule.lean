/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Legacy.OracleAppend

/-!
# Schedules for composing the Binius phases

Composing two fixed oracle trees gives the same schedule as concatenating their indexed
round descriptions. The equality lets the Binius phases share challenge indices with the
existing security proofs.
-/

@[expose] public section

namespace Binius.Interaction

open PFunctor FreeM Interactive Interactive.Legacy _root_.ProtocolSpec

variable {a b : ℕ} (A : _root_.ProtocolSpec a) (B : _root_.ProtocolSpec b)
  [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)]

/-- Starting inside the second phase skips every round of the first. -/
theorem oracleSuffix_natAdd (k m : ℕ) (h : k + m = b) :
    oracleSuffix (A ++ₚ B) (a + k) m (by omega) = oracleSuffix B k m h :=
  chain_natAdd (P := OraclePoly) (a := a) (M := b) (oracleRound (A ++ₚ B)) (oracleRound B)
    (oracleRound_append_natAdd A B) k m (by omega) h

/-- The remaining rounds of the first phase precede those of the second. -/
theorem oracleSuffix_append :
    ∀ (k m : ℕ) (h : k + m = a),
      oracleSuffix (A ++ₚ B) k (m + b) (by omega) =
        (oracleSuffix A k m h).append (fun _ => oracleProtocol B)
  | k, 0, h => by
    have hk : k = a := by omega
    subst k
    have tail := oracleSuffix_natAdd A B 0 b (Nat.zero_add b)
    change chain (oracleRound (A ++ₚ B)) a (0 + b) _ = oracleProtocol B
    simpa only [Nat.zero_add, Nat.add_zero] using tail
  | k, m + 1, h => by
    change chain (oracleRound (A ++ₚ B)) k (m + 1 + b) _ =
      (chain (oracleRound A) k (m + 1) h).append (fun _ => oracleProtocol B)
    rw [chain_congr_len (P := OraclePoly) (oracleRound (A ++ₚ B)) k
      (show m + 1 + b = m + b + 1 by omega) _ (by omega)]
    rw [chain_succ, chain_succ, FreeM.append_liftBind]
    have hround := oracleRound_append_castAdd A B (⟨k, by omega⟩ : Fin a)
    simp only [Fin.castAdd_mk] at hround
    rw [hround]
    exact congrArg (fun t => FreeM.liftBind (oracleRound A ⟨k, by omega⟩) (fun _ => t))
      (oracleSuffix_append (k + 1) m (by omega))

/-- Native tree composition preserves the order and interfaces of the indexed rounds. -/
theorem oracleProtocol_append :
    oracleProtocol (A ++ₚ B) = (oracleProtocol A).append (fun _ => oracleProtocol B) :=
  oracleSuffix_append A B 0 a (Nat.zero_add a)

end Binius.Interaction
