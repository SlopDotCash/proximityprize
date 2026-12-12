/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù

Adapted from mmaker/arklib-public at 9390c44e0f9fc210dd938c97c7a0beebab1a09ef.
-/
module

public import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Compiler
public import ArkLib.Interactive.NonInteractive.Security

/-!
# Native duplex-sponge verifier execution

A full-oracle verifier uses only hash and forward permutation queries to complete the
proof path. Its adaptive soundness experiment can expose the completed transcript and
the final sponge state before applying the ambient decision. Both identities hold at
the program level and require no assumptions on the distribution of oracle replies.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- Route hash and forward queries to the full duplex-sponge oracle. -/
def forwardSpongeToFull :
    QueryImpl (duplexSpongeForwardOracle StmtIn U) (OracleComp (duplexSpongeOracle StmtIn U)) where
  toFun
  | .inl stmt => query (spec := duplexSpongeOracle StmtIn U) (.inl stmt)
  | .inr input => query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input))

/-- The DSFS decision completes the proof path through the sponge and then runs the source
decision. -/
theorem duplexSpongeFiatShamir_verify_run_eq_completeFromStart {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨proof, ()⟩
    ((Verifier.duplexSpongeFiatShamir V codec δ).verify stmt tr).run =
      (liftComp (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2))
          (ambient + duplexSpongeOracle StmtIn U) >>= fun x =>
        liftComp (V.verify stmt x.1.1).run (ambient + duplexSpongeOracle StmtIn U)) := by
  intro tr
  simp only [Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir,
    Interactive.Verifier.liftWorld,
    Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamirForward, OptionT.run_mk,
    liftComp_bind]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · rfl
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1

/-- The DSFS soundness program: choose a statement and proof, then run the compiled verifier.
It returns the statement with the accepted output, or `none` on rejection. -/
def dsfsSoundnessCore {δ : Nat} {protocol : ProtocolSpec} {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (StmtIn × StmtOut)) := do
  let (stmt, ⟨proof, _⟩) ← adv.nargProgram
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨proof, ()⟩
  let verdict ← liftComp
    ((Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir V codec δ).verify stmt tr).run
    (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
  pure (verdict.map (stmt, ·))

variable {StmtOut : Type}

local notation "Public" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

/-- The chosen statement, proof, completed transcript and residual sponge state. -/
abbrev SoundnessView (StmtIn U : Type) [SpongeUnit U] [SpongeSize U]
    (δ : Nat) (protocol : ProtocolSpec) :=
  Σ input : StmtIn × Proof U δ protocol,
    TranscriptAt plainRoles protocol input.2.2 × CanonicalDuplexSponge U

/-- Complete the supplied path using the full public sponge interface. -/
def soundnessView (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (duplexSpongeOracle StmtIn U)
      (TranscriptAt plainRoles protocol proof.2 × CanonicalDuplexSponge U) :=
  simulateQ forwardSpongeToFull (completeFromStart protocol codec stmt proof.1 proof.2)

/-- Choose the statement and proof, then complete the verifier view. -/
def soundnessPrefix (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp Public (SoundnessView StmtIn U δ protocol) := do
  let (stmt, ⟨proof, _⟩) ← adv.nargProgram
  let run ← liftComp (soundnessView codec stmt proof) Public
  pure ⟨(stmt, proof), run⟩

/-- Pair the selected statement with an accepted output of the source verifier. -/
def soundnessDecision
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (view : TranscriptAt plainRoles protocol proof.2) :
    OracleComp ambient (Option (StmtIn × StmtOut)) :=
  Option.map (stmt, ·) <$> (V.verify stmt view.1).run

/-- Factor an adaptive DSFS soundness experiment at the completed transcript. -/
theorem dsfsSoundnessCore_eq_prefix
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    dsfsSoundnessCore V codec adv =
      (soundnessPrefix codec adv >>= fun run =>
        liftComp (soundnessDecision V run.1.1 run.1.2 run.2.1) Public) := by
  unfold dsfsSoundnessCore soundnessPrefix
  simp only [bind_assoc, LawfulMonad.pure_bind]
  apply bind_congr
  rintro ⟨stmt, proof, out⟩
  rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart, liftComp_bind, bind_assoc]
  have hS := liftComp_liftComp (spec₁ := duplexSpongeOracle StmtIn U)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl) (soundnessView codec stmt proof)
  have hA (v : TranscriptAt plainRoles protocol proof.2) :=
    liftComp_liftComp (spec₁ := ambient)
      (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
      (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
      (fun _ => rfl) ((V.verify stmt v.1).run)
  change ((liftComp (liftComp (soundnessView codec stmt proof)
    (ambient + duplexSpongeOracle StmtIn U)) Public) >>= _) = _
  rw [hS]
  exact bind_congr fun r => by
    rw [hA, soundnessDecision, liftComp_map, map_eq_pure_bind]

end Interactive.DuplexSponge

#print axioms Interactive.DuplexSponge.duplexSpongeFiatShamir_verify_run_eq_completeFromStart
#print axioms Interactive.DuplexSponge.dsfsSoundnessCore_eq_prefix
