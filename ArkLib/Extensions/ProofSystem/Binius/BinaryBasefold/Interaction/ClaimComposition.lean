/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Composition
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Sampling
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction.Claim

/-!
# Binary Basefold openings after zero-message claim setup

The opening initializes the honest witness and the public statement, then uses the Interactive
tail directly. This setup does not add verifier checks or challenge draws. The honest witness
uses the existing noncomputable prefix-fixing and codeword operations.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Interaction

open PFunctor FreeM Interactive Interactive.Legacy Interaction.TwoParty.Lens
open OracleComp OracleSpec _root_.ProtocolSpec
open scoped ENNReal

private theorem cast_draw_cancel {s t : OracleProtocolSpec} (e : s = t)
    (d : QueryImpl (challengeSpec oracleRoles t) ProbComp) :
    e ▸ e.symm ▸ d = d := by
  subst t
  rfl

variable {n : ℕ} (p : _root_.ProtocolSpec n) [∀ i, OracleInterface (p.Message i)]

local instance : ∀ i, OracleInterface (((!p[] : _root_.ProtocolSpec 0) ++ₚ p).Message i) :=
  instOracleInterfaceMessageAppend

/-- The zero-message front end and active tail have the same oracle tree as the tail alone. -/
theorem claimSchedule_eq :
    oracleProtocol ((!p[] : _root_.ProtocolSpec 0) ++ₚ p) = oracleProtocol p :=
  Binius.Interaction.oracleProtocol_append !p[] p

variable [∀ i, SampleableType (p.Challenge i)]

noncomputable local instance :
    ∀ i, SampleableType (((!p[] : _root_.ProtocolSpec 0) ++ₚ p).Challenge i) :=
  instSampleableTypeChallengeAppend

/-- Reindexing at the empty front end preserves each individual challenge sample. -/
theorem claimDraw_eq :
    claimSchedule_eq p ▸ Binius.Interaction.draw (pSpec := (!p[] : _root_.ProtocolSpec 0) ++ₚ p) =
      Binius.Interaction.draw (pSpec := p) := by
  have joined := Binius.Interaction.appendDrawCast_eq !p[] p
  change (claimSchedule_eq p).symm ▸ Binius.Interaction.draw (pSpec := p) =
    Binius.Interaction.draw (pSpec := (!p[] : _root_.ProtocolSpec 0) ++ₚ p) at joined
  rw [← joined, cast_draw_cancel]

private theorem cast_stateless {s t : OracleProtocolSpec} (e : s = t)
    (d : QueryImpl (challengeSpec oracleRoles s) ProbComp) :
    e ▸ (StatefulOracle.ofStateless d) = StatefulOracle.ofStateless (e ▸ d) := by
  subst t
  rfl

/-- The execution oracle likewise does not change across zero-message setup. -/
theorem claimChallengeOracle_eq :
    claimSchedule_eq p ▸
        Binius.Interaction.challengeOracle (pSpec := (!p[] : _root_.ProtocolSpec 0) ++ₚ p) =
      Binius.Interaction.challengeOracle (pSpec := p) :=
  (cast_stateless (claimSchedule_eq p) _).trans
    (congrArg StatefulOracle.ofStateless (claimDraw_eq p))

private theorem completeness_cast_iff {s t : OracleProtocolSpec} (e : s = t)
    {S W T W' : Type} {I O : OracleBundle}
    (reduction : Interactive.OracleReduction t S I W T O W')
    (draw : StatefulOracle unifSpec (challengeSpec oracleRoles s))
    (relIn : Set ((S × I.Data) × W))
    (relOut : Set (Interactive.OracleVerifier.Output T O × W'))
    (ε : ℝ≥0∞) :
    (e.symm ▸ reduction).completeness draw relIn relOut ε ↔
      reduction.completeness (e ▸ draw) relIn relOut ε := by
  subst t
  rfl

section OpenProductClaim

open AdditiveNTT Sumcheck.Structured

variable {r : ℕ} [NeZero r] {L : Type} [Field L] [Fintype L] [DecidableEq L]
  (K : Type) [Field K] [Fintype K] [Fact (Fintype.card K = 2)] [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable {StmtIn WitIn Context StmtOut WitOut : Type} {outputOracles : OracleBundle}
  (toClaim : StmtIn → Context × L)
  (multiplier : Multiplier Context L ℓ) (witnessEquiv : WitIn ≃ MultilinearPoly L ℓ)

local notation "inputs" =>
  family (OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) 0)
local notation "stmt₀" => Statement (L := L) (ℓ := ℓ) Context 0
local notation "wit₀" => Witness K β (h_ℓ_add_R_rate := h_rate) (ℓ := ℓ) 0
local notation "claimStmt" =>
  (fun stmt => initialStatement (ℓ := ℓ) (Prod.fst (toClaim stmt)) (Prod.snd (toClaim stmt)))

/-- Feed the round-zero product claim to a verifier on its original protocol tree. -/
def claimMapVerifier
    (tail : Interactive.OracleVerifier (oracleProtocol p) stmt₀ StmtOut inputs outputOracles) :
    Interactive.OracleVerifier (oracleProtocol p) StmtIn StmtOut inputs outputOracles where
  verify stmt view := tail.verify (claimStmt stmt) view
  outputMap stmt view := tail.outputMap (claimStmt stmt) view

/-- Give the Interactive tail verifier the round-zero statement of the input claim. -/
def openProductClaimVerifier
    (tail : Interactive.OracleVerifier (oracleProtocol p) stmt₀ StmtOut inputs outputOracles) :
    Interactive.OracleVerifier (oracleProtocol ((!p[] : _root_.ProtocolSpec 0) ++ₚ p))
      StmtIn StmtOut inputs outputOracles :=
  (claimSchedule_eq p).symm ▸ claimMapVerifier p K β toClaim tail

/-- Initialize the product-claim opening on the tail's protocol tree. -/
noncomputable def openProductClaimOn
    (tail : Interactive.OracleReduction (oracleProtocol p) stmt₀ inputs wit₀
      StmtOut outputOracles WitOut) :
    Interactive.OracleReduction (oracleProtocol p) StmtIn inputs WitIn
      StmtOut outputOracles WitOut where
  prover stmt data w := tail.prover (claimStmt stmt) data
    (initialWitness K β multiplier.polynomial (h_rate := h_rate)
      (toClaim stmt).1 (witnessEquiv w))
  verifier := claimMapVerifier p K β toClaim tail.verifier

/-- Set up the initial statement and witness before continuing as the Interactive tail. -/
noncomputable def openProductClaim
    (tail : Interactive.OracleReduction (oracleProtocol p) stmt₀ inputs wit₀
      StmtOut outputOracles WitOut) :
    Interactive.OracleReduction (oracleProtocol ((!p[] : _root_.ProtocolSpec 0) ++ₚ p))
      StmtIn inputs WitIn StmtOut outputOracles WitOut :=
  (claimSchedule_eq p).symm ▸ openProductClaimOn p K β toClaim multiplier witnessEquiv tail

private theorem cast_reduction_verifier {s t : OracleProtocolSpec} (e : s = t)
    {S W T W' : Type} {I O : OracleBundle}
    (R : Interactive.OracleReduction s S I W T O W') :
    (e ▸ R : Interactive.OracleReduction t S I W T O W').verifier = e ▸ R.verifier := by
  subst t
  rfl

private theorem agrees_cast {s t : OracleProtocolSpec} (e : s = t) {S T : Type} {I O : OracleBundle}
    {V V' : Interactive.OracleVerifier s S T I O} (h : V.Agrees V') :
    (V.cast e).Agrees (V'.cast e) := by
  subst t
  exact h

omit [∀ i, SampleableType (p.Challenge i)] [Fact (ϑ ∣ ℓ)] in
/-- The prover and verifier of the opening use the same initial statement. -/
theorem openProductClaim_verifier
    (tail : Interactive.OracleReduction (oracleProtocol p) stmt₀ inputs wit₀
      StmtOut outputOracles WitOut) :
    (openProductClaim p K β toClaim multiplier witnessEquiv tail).verifier =
      openProductClaimVerifier p K β toClaim tail.verifier := by
  simp only [openProductClaim, openProductClaimVerifier, cast_reduction_verifier,
    openProductClaimOn]

local notation "strictClaim" =>
  ProductClaim.strictInputRelation K β multiplier toClaim witnessEquiv
    (ϑ := ϑ) (h_rate := h_rate)
local notation "strictZero" =>
  strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := boolEmbedding L) 0

private theorem initialize_strict (stmt : StmtIn) (data : (inputs).Data) (w : WitIn)
    (h : ((stmt, data), w) ∈ strictClaim) :
    ((claimStmt stmt, data),
      initialWitness K β multiplier.polynomial (h_rate := h_rate)
        (toClaim stmt).1 (witnessEquiv w)) ∈ strictZero := by
  obtain ⟨hs, ho⟩ := h
  exact mem_strictRoundRelation_zero_initialWitness K β multiplier.polynomial
    (toClaim stmt).1 (toClaim stmt).2 (witnessEquiv w) data hs ho

/-- Claim initialization preserves perfect completeness for an exact first-oracle encoding. -/
theorem openProductClaim_perfectCompleteness
    (tail : Interactive.OracleReduction (oracleProtocol p) stmt₀ inputs wit₀
      StmtOut outputOracles WitOut)
    (relOut : Set (Interactive.OracleVerifier.Output StmtOut outputOracles × WitOut))
    (h : tail.completeness (Binius.Interaction.challengeOracle (pSpec := p))
      strictZero relOut 0) :
    (openProductClaim p K β toClaim multiplier witnessEquiv tail).completeness
      (Binius.Interaction.challengeOracle (pSpec := (!p[] : _root_.ProtocolSpec 0) ++ₚ p))
      strictClaim relOut 0 := by
  refine (completeness_cast_iff (claimSchedule_eq p)
    (openProductClaimOn p K β toClaim multiplier witnessEquiv tail)
    (Binius.Interaction.challengeOracle (pSpec := (!p[] : _root_.ProtocolSpec 0) ++ₚ p))
    strictClaim relOut 0).2 ?_
  rw [claimChallengeOracle_eq p]
  rintro ⟨stmt, data⟩ w hw
  exact h (claimStmt stmt, data)
    (initialWitness K β multiplier.polynomial (h_rate := h_rate) (toClaim stmt).1 (witnessEquiv w))
    (initialize_strict K β toClaim multiplier witnessEquiv stmt data w hw)

local notation "noOracle" => Binius.Interaction.noOutputOracles
local notation "claimV" => claimVerifier K β toClaim (ϑ := ϑ) (h_rate := h_rate)
local notation "legacyClaimV" =>
  ProductClaim.frontVerifier K β toClaim (ϑ := ϑ) (h_rate := h_rate)

omit [∀ i, SampleableType (p.Challenge i)] [Fact (Fintype.card K = 2)]
  [NeZero R] [Fact (ϑ ∣ ℓ)] in
private theorem claimMapVerifier_agrees_append
    (tail : Interactive.OracleVerifier (oracleProtocol p) stmt₀ StmtOut inputs noOracle) :
    (claimMapVerifier p K β toClaim tail).Agrees
      ((claimV).append (fun _ => tail) (Binius.Interaction.noOutputCompatibility claimV tail)) := by
  apply Interactive.OracleVerifier.Agrees.of_verifyWith
  · intro stmt data tr
    let compatibility := Binius.Interaction.noOutputCompatibility claimV tail
    change tail.verifyOn (claimStmt stmt) data tr =
      ((claimV).append (fun _ => tail) compatibility).verifyOn stmt data
        (Generic.Transcript.append OracleProtocolSpec.done (fun _ => oracleProtocol p) ⟨⟩ tr)
    rw [Interactive.OracleVerifier.append_verifyOn_append]
    rfl
  · intro stmt data tr out hout
    funext i
    exact Empty.elim i

omit [∀ i, SampleableType (p.Challenge i)] [Fact (Fintype.card K = 2)]
  [NeZero R] [Fact (ϑ ∣ ℓ)] in
/-- Native initialization and the former zero-message prefix make the same opening decision. -/
theorem openProductClaimVerifier_agrees
    (legacy : _root_.OracleVerifier emptySpec0 stmt₀
      (OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) 0)
      StmtOut (fun _ : Empty => Unit) p (Oₛₒ := fun i : Empty => nomatch i))
    (tail : Interactive.OracleVerifier (oracleProtocol p) stmt₀ StmtOut inputs noOracle)
    (h : tail.Agrees (embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i) legacy)) :
    (openProductClaimVerifier p K β toClaim tail).Agrees
      (embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (_root_.OracleVerifier.append (Oₛ₃ := fun i : Empty => nomatch i) legacyClaimV
          legacy)) := by
  let compatibility := Binius.Interaction.noOutputCompatibility claimV tail
  have h₁ := agrees_cast (claimSchedule_eq p).symm
    (claimMapVerifier_agrees_append p K β toClaim tail)
  have h₂ := @Binius.Interaction.appendVerifier_agrees 0 n !p[] p inferInstance inferInstance
    StmtIn stmt₀ StmtOut _ _ Empty _ _ (fun _ => Unit) inferInstance inferInstance
    (fun i : Empty => nomatch i) legacyClaimV legacy claimV tail
    (claimVerifier_agrees K β toClaim) h compatibility
  rw [openProductClaimVerifier, ← Interactive.OracleVerifier.cast_eq_eqRec]
  intro stmt data tr
  exact (h₁ stmt data tr).trans (h₂ stmt data tr)

end OpenProductClaim

end Binius.BinaryBasefold.Interaction
