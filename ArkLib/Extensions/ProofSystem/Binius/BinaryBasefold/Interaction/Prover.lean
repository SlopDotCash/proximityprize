/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.StageChain
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Sampling
public import ArkLib.ProofSystem.Binius.BinaryBasefold.General

/-!
# Binary Basefold honest prover on oracle trees

The fold step sends the round polynomial, receives a challenge, and folds the witness.
The next step either sends the folded word or retains the earlier oracle data. The final scalar
is read from the fully folded word. The prover receives the final query challenge without
another message.
-/

@[expose] public section

noncomputable section

namespace Binius.BinaryBasefold.Interaction

open AdditiveNTT Interactive Interactive.Legacy Interaction.TwoParty.Lens
open OracleComp OracleSpec Polynomial _root_.ProtocolSpec Sumcheck.Structured
open Binius.BinaryBasefold.CoreInteraction

variable {r : ℕ} [NeZero r] {L : Type} [Field L] [Fintype L] [DecidableEq L]
variable (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (Fintype.card K = 2)]
  [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)] [Fact (β 0 = 1)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable {Context : Type} {𝓑 : Fin 2 ↪ L}

/-- The oracle values held at a Binary Basefold round boundary. -/
abbrev oracleDataAt (i : Fin (ℓ + 1)) :=
  ∀ j, OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) i j

local notation "dataAt" => oracleDataAt K β (ϑ := ϑ) (h_rate := h_rate)
local notation "witAt" => Witness (L := L) K β (h_ℓ_add_R_rate := h_rate) (ℓ := ℓ)
local notation "stmtAt" => Statement (L := L) (ℓ := ℓ) Context
local notation "stateAt" => fun i => (stmtAt i × dataAt i) × witAt i

/-- Send the round polynomial as a readable oracle, then receive the fold challenge. -/
abbrev foldTree (L : Type) [Field L] :=
  OracleProtocolSpec.oracle L⦃≤ 2⦄[X] OracleInterface.instDefault
    (OracleProtocolSpec.challenge L OracleProtocolSpec.done)

/-- At a block boundary, send a point-query oracle for the folded word. -/
abbrev commitTree (i : Fin ℓ) :=
  OracleProtocolSpec.oracle (OracleFunction K β (h_ℓ_add_R_rate := h_rate) ⟨i.val + 1, by omega⟩)
    OracleInterface.instFunction OracleProtocolSpec.done

/-- The final scalar can be read through a whole-value oracle query. -/
abbrev finalScalarTree (L : Type) :=
  OracleProtocolSpec.oracle L OracleInterface.instDefault OracleProtocolSpec.done

/-- Sample the vector of starting-domain query points in a single challenge. -/
abbrev queryTree (γ : ℕ) :=
  OracleProtocolSpec.challenge (Fin γ → sDomain K β h_rate 0) OracleProtocolSpec.done

/-- The fold prover sends the round polynomial and updates its witness at the challenge. -/
def foldProver (multpoly : Context → MultilinearPoly L ℓ) (i : Fin ℓ)
    (inState : stateAt i.castSucc) :
    OracleProverStrategy unifSpec (foldTree L)
      (fun _ => (stmtAt i.succ × dataAt i.castSucc) × witAt i.succ) :=
  let ((stmt, oStmt), wit) := inState
  let msg := foldProverComputeMsg K β (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) i wit
  pure ⟨msg, pure fun challenge =>
    pure ((foldStepLogic K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly) i).proverOut stmt wit oStmt
      (FullTranscript.mk2 msg challenge))⟩

/-- At a commitment boundary the prover sends its folded word and appends it to its output
oracles. -/
def commitProver (i : Fin ℓ)
    (inState : (stmtAt i.succ × dataAt i.castSucc) × witAt i.succ) :
    OracleProverStrategy unifSpec (commitTree K β (h_rate := h_rate) i)
      (fun _ => stateAt i.succ) :=
  let ((stmt, oStmt), wit) := inState
  let (msg, stmt', oStmt', wit') := getCommitProverFinalOutput K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) i (stmt, oStmt, wit)
  pure ⟨msg, pure ((stmt', oStmt'), wit')⟩

/-- Between commitment boundaries the prover reindexes its oracle data without making a move. -/
def relayProver (i : Fin ℓ) (hNCR : ¬ IsCommitmentRound ℓ ϑ i)
    (inState : (stmtAt i.succ × dataAt i.castSucc) × witAt i.succ) :
    OracleProverStrategy unifSpec OracleProtocolSpec.done (fun _ => stateAt i.succ) :=
  let ((stmt, oStmt), wit) := inState
  pure ((stmt, mapOStmtOutRelayStep K β (h_ℓ_add_R_rate := h_rate) i hNCR oStmt), wit)

/-- The closing sumcheck message is the value at zero of the fully folded word. -/
def finalScalarProver (multiplier : Multiplier Context L ℓ) (inState : stateAt (Fin.last ℓ)) :
    OracleProverStrategy unifSpec (finalScalarTree L)
      (fun _ =>
        (FinalSumcheckStatementOut (L := L) (ℓ := ℓ) × dataAt (Fin.last ℓ)) × Unit) :=
  let ((stmt, oStmt), wit) := inState
  let constant : L := wit.f ⟨0, zero_mem _⟩
  pure ⟨constant, pure ((finalSumcheckStepLogic K β multiplier (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)).proverOut stmt wit oStmt
    (FullTranscript.mk1 constant))⟩

/-- The prover has no message to send after the final query challenges. -/
def queryProver (γ : ℕ) :
    OracleProverStrategy unifSpec (queryTree K β (h_rate := h_rate) γ)
      (fun _ => (Bool × (Empty → Unit)) × Unit) :=
  pure fun _ => pure ((true, Empty.elim), ())

private def appendProver {a b : ℕ} (A : _root_.ProtocolSpec a) (B : _root_.ProtocolSpec b)
    [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)]
    {Mid Out : Type} (p : OracleProverStrategy unifSpec (oracleProtocol A) (fun _ => Mid))
    (q : Mid → OracleProverStrategy unifSpec (oracleProtocol B) (fun _ => Out)) :
    OracleProverStrategy unifSpec (oracleProtocol (A ++ₚ B)) (fun _ => Out) :=
  (Binius.Interaction.oracleProtocol_append A B).symm ▸ Focal.compFlatPure p (fun _ => q)

private def castProver {P : OracleProtocolSpec} {α η : Type} {S : α → Type} {T : η → Type}
    {i i' : α} {j j' : η} (hi : i = i') (hj : j = j')
    (p : S i → OracleProverStrategy unifSpec P (fun _ => T j)) :
    S i' → OracleProverStrategy unifSpec P (fun _ => T j') :=
  fun s => hj ▸ p (cast (congrArg S hi.symm) s)

private def seqProver : ∀ {m : ℕ} {n : Fin m → ℕ} (spec : ∀ i, _root_.ProtocolSpec (n i))
    [∀ i j, OracleInterface ((spec i).Message j)] (S : Fin (m + 1) → Type),
    ((i : Fin m) → S i.castSucc →
      OracleProverStrategy unifSpec (oracleProtocol (spec i)) (fun _ => S i.succ))
    → S 0 → OracleProverStrategy unifSpec (oracleProtocol (seqCompose spec))
      (fun _ => S (Fin.last m))
  | 0, _, _, _, _, _, s => pure s
  | m + 1, _, spec, _, S, steps, s =>
    appendProver (spec 0) (seqCompose (fun i : Fin m => spec i.succ)) (steps 0 s)
      (seqProver (fun i => spec i.succ) (S ∘ Fin.succ) (fun i => steps i.succ))

section Full

variable (multpoly : Context → MultilinearPoly L ℓ)

local notation "foldSpec" => pSpecFold (L := L)
local notation "commitSpec" i => pSpecCommit K β (h_ℓ_add_R_rate := h_rate) i
local notation "relaySpec" => pSpecFoldRelay (L := L)
local notation "relaysSpec" n => pSpecFoldRelaySequence (L := L) n
local notation "nonLastSpec" b =>
  pSpecFullNonLastBlock K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) b

private def foldRelayProver (i : Fin ℓ) (hNCR : ¬ IsCommitmentRound ℓ ϑ i)
    (s : stateAt i.castSucc) :
    OracleProverStrategy unifSpec (oracleProtocol relaySpec) (fun _ => stateAt i.succ) :=
  appendProver foldSpec pSpecRelay (foldProver K β (𝓑 := 𝓑) multpoly i s)
    (relayProver K β i hNCR)

private def foldCommitProver (i : Fin ℓ) (s : stateAt i.castSucc) :
    OracleProverStrategy unifSpec (oracleProtocol
      (pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) i)) (fun _ => stateAt i.succ) :=
  appendProver foldSpec (commitSpec i) (foldProver K β (𝓑 := 𝓑) multpoly i s)
    (commitProver K β i)

private def nonLastBlockStart (b : Fin (ℓ / ϑ - 1 + 1)) : Fin (ℓ + 1) :=
  ⟨b * ϑ, blockIdx_mul_ϑ_lt_ℓ_succ b⟩

private def nonLastBlockProver (b : Fin (ℓ / ϑ - 1))
    (s : stateAt (nonLastBlockStart b.castSucc)) :
    OracleProverStrategy unifSpec (oracleProtocol (nonLastSpec b))
      (fun _ => stateAt (nonLastBlockStart b.succ)) := by
  let i := nonLastSingleBlockCommitIdx (ℓ := ℓ) (ϑ := ϑ) b
  let preceding := seqProver (fun (_ : Fin (ϑ - 1)) => relaySpec)
    (fun j => stateAt (nonLastBlockRoundIndex b j))
    (fun j => foldRelayProver K β (𝓑 := 𝓑) multpoly
      ⟨b * ϑ + j, bIdx_mul_ϑ_add_i_fin_ℓ_pred_lt_ℓ b j⟩
      (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b j (hx := j.isLt)))
    (show stateAt (nonLastBlockRoundIndex b 0) from s)
  have hOut : i.succ = nonLastBlockStart b.succ := nonLastSingleBlockCommitIdx_succ b
  exact appendProver (relaysSpec (ϑ - 1)) (pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) i)
    preceding (fun x => hOut ▸ foldCommitProver K β (𝓑 := 𝓑) multpoly i x)

private def lastBlockProver
    (s : stateAt (nonLastBlockStart (Fin.last (ℓ / ϑ - 1)))) :
    OracleProverStrategy unifSpec (oracleProtocol (pSpecLastBlock (L := L) (ϑ := ϑ)))
      (fun _ => stateAt (Fin.last ℓ)) := by
  let roundAt (j : Fin (ϑ + 1)) : Fin (ℓ + 1) :=
    ⟨(ℓ / ϑ - 1) * ϑ + j, lastBlockIdx_mul_ϑ_add_x_lt_ℓ_succ j (hx := Fin.is_le j)⟩
  have hIn : roundAt 0 = nonLastBlockStart (Fin.last (ℓ / ϑ - 1)) := lastBlockStartIdx_eq
  let p := seqProver (fun (_ : Fin ϑ) => relaySpec) (fun j => stateAt (roundAt j))
    (fun j => foldRelayProver K β (𝓑 := 𝓑) multpoly
      ⟨(ℓ / ϑ - 1) * ϑ + j, lastBlockIdx_mul_ϑ_add_fin_lt_ℓ j⟩
      (not_isCommitmentRound_lastBlock j))
    (cast (congrArg stateAt hIn.symm) s)
  exact (show roundAt (Fin.last ϑ) = Fin.last ℓ from lastBlockEndIdx_eq) ▸ p

private def sumcheckFoldProver :
    stateAt (0 : Fin (ℓ + 1)) → OracleProverStrategy unifSpec (oracleProtocol
      (pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)))
        (fun _ => stateAt (Fin.last ℓ)) :=
  castProver (S := stateAt) (T := stateAt)
    (show nonLastBlockStart (0 : Fin (ℓ / ϑ - 1 + 1)) = 0 from fin_zero_mul_eq _) rfl
    fun s => appendProver (pSpecNonLastBlocks K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
      (pSpecLastBlock (L := L) (ϑ := ϑ))
      (seqProver (fun b : Fin (ℓ / ϑ - 1) => nonLastSpec b)
        (fun b => stateAt (nonLastBlockStart b))
        (nonLastBlockProver K β (𝓑 := 𝓑) multpoly) s)
      (lastBlockProver K β (𝓑 := 𝓑) multpoly)

end Full

private def coreProver (multiplier : Multiplier Context L ℓ) (s : stateAt (0 : Fin (ℓ + 1))) :
    OracleProverStrategy unifSpec (oracleProtocol
      (pSpecCoreInteraction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)))
      (fun _ => (FinalSumcheckStatementOut (L := L) (ℓ := ℓ) × dataAt (Fin.last ℓ)) × Unit) :=
  appendProver (pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (pSpecFinalSumcheckStep (L := L)) (sumcheckFoldProver K β (𝓑 := 𝓑) multiplier.polynomial s)
    (finalScalarProver K β (𝓑 := 𝓑) multiplier)

/-- The honest Binary Basefold prover composes the fold and commit blocks, closing scalar, and
final query phase on the Interactive oracle tree. -/
@[no_expose]
def fullProver (γ : ℕ) (multiplier : Multiplier Context L ℓ) (s : stmtAt (0 : Fin (ℓ + 1)))
    (o : dataAt 0) (w : witAt 0) :
    OracleProverStrategy unifSpec (oracleProtocol
      (fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)))
      (fun _ => (Bool × (Empty → Unit)) × Unit) :=
  appendProver (pSpecCoreInteraction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (pSpecQuery K β γ (h_ℓ_add_R_rate := h_rate)) (coreProver K β (𝓑 := 𝓑) multiplier ((s, o), w))
    (fun _ => queryProver K β (h_rate := h_rate) γ)

omit [DecidableEq K] [Fact (β 0 = 1)] in
/-- The direct fold prover has the same oracle strategy as the legacy fold on the same tree. -/
theorem foldProver_eq_legacy (multpoly : Context → MultilinearPoly L ℓ) (i : Fin ℓ)
    (s : stmtAt i.castSucc) (o : dataAt i.castSucc) (w : witAt i.castSucc) :
    foldProver K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) multpoly i ((s, o), w) =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver (foldOracleProver K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
          (𝓑 := 𝓑) (multpoly := multpoly) i) s o w) := rfl

omit [DecidableEq K] [Fact (Fintype.card K = 2)] [Fact (β 0 = 1)] [NeZero R] in
/-- The direct commit prover emits and retains exactly the legacy prover's word. -/
theorem commitProver_eq_legacy (i : Fin ℓ)
    (s : stmtAt i.succ) (o : dataAt i.castSucc) (w : witAt i.succ) :
    commitProver K β (ϑ := ϑ) (h_rate := h_rate) i ((s, o), w) =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver (commitOracleProver K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) i)
          s o w) := rfl

omit [DecidableEq K] [Fact (Fintype.card K = 2)] [Fact (β 0 = 1)] [NeZero R] in
/-- The direct relay retains the same reindexed oracle data as the legacy prover. -/
theorem relayProver_eq_legacy (i : Fin ℓ) (hNCR : ¬ IsCommitmentRound ℓ ϑ i)
    (s : stmtAt i.succ) (o : dataAt i.castSucc) (w : witAt i.succ) :
    relayProver K β (h_rate := h_rate) i hNCR ((s, o), w) =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver (relayOracleProver K β (h_ℓ_add_R_rate := h_rate) i hNCR)
          s o w) := rfl

omit [DecidableEq K] [Fact (β 0 = 1)] in
/-- The direct closing prover emits and outputs the same constant as the legacy prover. -/
theorem finalScalarProver_eq_legacy (multiplier : Multiplier Context L ℓ)
    (s : stmtAt (Fin.last ℓ)) (o : dataAt (Fin.last ℓ)) (w : witAt (Fin.last ℓ)) :
    finalScalarProver K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) multiplier ((s, o), w) =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver (finalSumcheckProver K β multiplier (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)) s o w) := rfl

/-- After the challenge, the direct query prover outputs the same verdict and empty oracle
data and witness. -/
theorem queryProver_eq_legacy (γ : ℕ) (s : FinalSumcheckStatementOut (L := L) (ℓ := ℓ))
    (o : dataAt (Fin.last ℓ)) (w : Unit) :
    queryProver K β (h_rate := h_rate) γ =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver (QueryPhase.queryOracleProver K β (ϑ := ϑ) γ
          (h_ℓ_add_R_rate := h_rate)) s o w) := rfl

section Completeness

open Binius.Interaction

private def compareReduction {n : ℕ} {p : _root_.ProtocolSpec n}
    [∀ i, OracleInterface (p.Message i)] {ι κ S T W Wout : Type}
    {I : ι → Type} {O : κ → Type}
    [∀ i, OracleInterface (I i)] [outputInterfaces : ∀ j, OracleInterface (O j)]
    (v : _root_.OracleVerifier emptySpec0 S I T O p)
    (f : ((S × (∀ i, I i)) × W) →
      OracleProverStrategy unifSpec (oracleProtocol p) (fun _ => (T × (∀ j, O j)) × Wout)) :
    Interactive.OracleReduction (oracleProtocol p) S (family I) W T (family O) Wout :=
  ⟨fun s o w => f ((s, o), w), embedOracleVerifier v⟩

private theorem completeStep {n : ℕ} {p : _root_.ProtocolSpec n}
    [∀ i, OracleInterface (p.Message i)] [∀ i, SampleableType (p.Challenge i)]
    {ι κ S T W Wout : Type} {I : ι → Type} {O : κ → Type}
    [∀ i, OracleInterface (I i)] [outputInterfaces : ∀ j, OracleInterface (O j)]
    (R : _root_.OracleReduction emptySpec0 S I W T O Wout p)
    (f : ((S × (∀ i, I i)) × W) →
      OracleProverStrategy unifSpec (oracleProtocol p) (fun _ => (T × (∀ j, O j)) × Wout))
    (hf : ∀ s o w, f ((s, o), w) = (Binius.Interaction.reduction R).prover s o w)
    {a : Set ((S × (∀ i, I i)) × W)} {b : Set ((T × (∀ j, O j)) × Wout)}
    (h : R.perfectCompleteness ambient.init ambient.impl a b) :
    (compareReduction R.verifier f).completeness challengeOracle a b 0 :=
  completenessOfAgreement R _ (fun _ _ _ => rfl) (funext fun s => funext fun o =>
    funext fun w => hf s o w) h

private theorem appendNativeProver_eq {p q pq : OracleProtocolSpec} {I M O : OracleBundle}
    {S T U W Wmid Wout : Type} (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M Wmid)
    (R₂ : Interactive.OracleReduction q T M Wmid U O Wout)
    (c : OracleVerifier.OutputCompatibility R₁.verifier
      (protocol₂ := fun _ => q) (fun _ => R₂.verifier))
    (s : S) (o : I.Data) (w : W) :
    (appendConstCast e R₁ R₂ c).prover s o w =
      (e ▸ (Focal.compFlatPure (R₁.prover s o w)
        (fun _ mid => R₂.prover mid.1.1 mid.1.2 mid.2)) :
        OracleProverStrategy unifSpec pq (fun _ => (U × O.Data) × Wout)) := by
  subst pq
  rfl

private theorem completeAppend {n m : ℕ} {p : _root_.ProtocolSpec n} {q : _root_.ProtocolSpec m}
    [∀ i, OracleInterface (p.Message i)] [∀ i, OracleInterface (q.Message i)]
    [∀ i, SampleableType (p.Challenge i)] [∀ i, SampleableType (q.Challenge i)]
    {ι κ ι' S T U W Wmid Wout : Type} {I : ι → Type} {M : κ → Type} {O : ι' → Type}
    [∀ i, OracleInterface (I i)] [∀ i, OracleInterface (M i)]
    [outputInterfaces : ∀ j, OracleInterface (O j)]
    (V₁ : _root_.OracleVerifier emptySpec0 S I T M p)
    (V₂ : _root_.OracleVerifier emptySpec0 T M U O q)
    (f : ((S × (∀ i, I i)) × W) →
      OracleProverStrategy unifSpec (oracleProtocol p) (fun _ => (T × (∀ j, M j)) × Wmid))
    (g : ((T × (∀ i, M i)) × Wmid) →
      OracleProverStrategy unifSpec (oracleProtocol q) (fun _ => (U × (∀ j, O j)) × Wout))
    {a : Set ((S × (∀ i, I i)) × W)} {b : Set ((T × (∀ j, M j)) × Wmid)}
    {c : Set ((U × (∀ j, O j)) × Wout)}
    (h₁ : (compareReduction V₁ f).completeness challengeOracle a b 0)
    (h₂ : (compareReduction V₂ g).completeness challengeOracle b c 0) :
    (compareReduction (_root_.OracleVerifier.append V₁ V₂)
      (fun s => appendProver p q (f s) g)).completeness challengeOracle a c 0 := by
  let R₁ := compareReduction V₁ f
  let R₂ := compareReduction V₂ g
  let e := (oracleProtocol_append p q).symm
  let compatibility := OracleVerifier.OutputCompatibility.ofStatementFree
    R₁.verifier (protocol₂ := fun _ => oracleProtocol q) (fun _ => R₂.verifier)
    (fun view => legacyOutputMap V₁ (viewChallenges view) view.path) (fun _ => rfl)
    (fun _ view => legacyOutputMap V₂ (viewChallenges view) view.path) (fun _ _ => rfl)
  let R := appendConstCast e R₁ R₂ compatibility
  have hPC := appendConstCast_perfectCompleteness e R₁ R₂ compatibility draw draw h₁ h₂
  rw [show appendDrawCast e draw draw = draw from appendDrawCast_eq p q] at hPC
  have hV : R.verifier.Agrees (embedOracleVerifier (_root_.OracleVerifier.append V₁ V₂)) := by
    rw [show R.verifier = (R₁.verifier.append (fun _ => R₂.verifier) compatibility).cast e
      from appendConstCast_verifier e R₁ R₂ compatibility]
    exact appendVerifier_agrees p q V₁ V₂ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      compatibility
  have hP : R.prover = (compareReduction (_root_.OracleVerifier.append V₁ V₂)
      (fun s => appendProver p q (f s) g)).prover := by
    funext s o w
    exact appendNativeProver_eq e R₁ R₂ compatibility s o w
  have h := (hV.oracleReduction_completeness_iff R.prover challengeOracle a c 0).mp hPC
  rw [hP] at h
  exact h

private theorem completeSeq {m : ℕ} {n : Fin m → ℕ} (p : ∀ i, _root_.ProtocolSpec (n i))
    [∀ i j, OracleInterface ((p i).Message j)] [∀ i j, SampleableType ((p i).Challenge j)]
    (S W : Fin (m + 1) → Type) {ι : Fin (m + 1) → Type}
    (O : (i : Fin (m + 1)) → ι i → Type) [∀ i j, OracleInterface (O i j)]
    (R : ∀ i : Fin m, _root_.OracleVerifier emptySpec0
      (S i.castSucc) (O i.castSucc) (S i.succ) (O i.succ) (p i))
    (f : ∀ i : Fin m, ((S i.castSucc × (∀ j, O i.castSucc j)) × W i.castSucc) →
      OracleProverStrategy unifSpec (oracleProtocol (p i))
        (fun _ => (S i.succ × (∀ j, O i.succ j)) × W i.succ))
    (rel : ∀ i, Set ((S i × (∀ j, O i j)) × W i))
    (h : ∀ i, (compareReduction (R i) (f i)).completeness challengeOracle
      (rel i.castSucc) (rel i.succ) 0) :
    (compareReduction (_root_.OracleVerifier.seqCompose S O R)
      (seqProver p (fun i => (S i × (∀ j, O i j)) × W i) f)).completeness
        challengeOracle (rel 0) (rel (Fin.last m)) 0 := by
  induction m with
  | zero =>
    let idR : _root_.OracleReduction emptySpec0 (S 0) (O 0) (W 0) (S 0) (O 0) (W 0) !p[] :=
      _root_.OracleReduction.id
    exact completeStep idR pure (fun _ _ _ => rfl) (_root_.OracleReduction.id_perfectCompleteness
      (init := ambient.init) (impl := ambient.impl) (rel := rel 0))
  | succ m ih =>
    exact completeAppend (R 0)
      (_root_.OracleVerifier.seqCompose (S ∘ Fin.succ) (fun i => O i.succ) (fun i => R i.succ))
      (f 0) (seqProver (fun i : Fin m => p i.succ)
        (fun i => (S i.succ × (∀ j, O i.succ j)) × W i.succ) (fun i => f i.succ))
      (h 0) (ih (fun i => p i.succ) (S ∘ Fin.succ) (W ∘ Fin.succ)
        (fun i => O i.succ) (fun i => R i.succ) (fun i => f i.succ)
        (fun i => rel i.succ) (fun i => h i.succ))

private theorem completeCast {n : ℕ} {p : _root_.ProtocolSpec n}
    [∀ i, OracleInterface (p.Message i)] [∀ i, SampleableType (p.Challenge i)]
    {α η : Type} {S W : α → Type} {T Wout : η → Type}
    {ι : α → Type} {κ : η → Type} {I : ∀ i, ι i → Type} {O : ∀ j, κ j → Type}
    [∀ i j, OracleInterface (I i j)] [∀ i j, OracleInterface (O i j)]
    {i i' : α} {j j' : η} (hi : i = i') (hj : j = j')
    (v : _root_.OracleVerifier emptySpec0 (S i) (I i) (T j) (O j) p)
    (f : ((S i × (∀ k, I i k)) × W i) →
      OracleProverStrategy unifSpec (oracleProtocol p) (fun _ => (T j × (∀ k, O j k)) × Wout j))
    {a : ∀ i, Set ((S i × (∀ k, I i k)) × W i)}
    {b : ∀ j, Set ((T j × (∀ k, O j k)) × Wout j)}
    (h : (compareReduction v f).completeness challengeOracle (a i) (b j) 0) :
    (compareReduction (v.castIdx hi hj)
      (castProver (S := fun i => (S i × (∀ k, I i k)) × W i)
        (T := fun j => (T j × (∀ k, O j k)) × Wout j) hi hj f)).completeness
          challengeOracle (a i') (b j') 0 := by
  subst i' j'
  exact h

section BinaryBasefold

variable [SampleableType L] (multpoly : Context → MultilinearPoly L ℓ)

local notation "strictAt" =>
  strictRoundRelation (multpoly := multpoly) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)
local notation "strictFoldOut" =>
  strictFoldStepRelOut (multpoly := multpoly) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)
local notation "foldV" i =>
  foldOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
    (𝓑 := 𝓑) (multpoly := multpoly) i
local notation "relayV" =>
  relayOracleVerifier (Context := Context) K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
local notation "commitV" =>
  commitOracleVerifier (Context := Context) K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeFold (i : Fin ℓ) :
    (compareReduction (foldV i) (foldProver K β (𝓑 := 𝓑) multpoly i)).completeness
      challengeOracle (strictAt i.castSucc) (strictFoldOut i) 0 :=
  completeStep (foldOracleReduction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)
    (multpoly := multpoly) i) _
    (foldProver_eq_legacy K β (𝓑 := 𝓑) multpoly i)
    (foldOracleReduction_perfectCompleteness K β i)

omit [DecidableEq K] [Fact (β 0 = 1)] [SampleableType L] in
private theorem completeRelay (i : Fin ℓ) (hn : ¬ IsCommitmentRound ℓ ϑ i) :
    (compareReduction (relayV i hn) (relayProver K β i hn)).completeness
      challengeOracle (strictFoldOut i) (strictAt i.succ) 0 :=
  completeStep (relayOracleReduction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) i hn) _
    (relayProver_eq_legacy K β i hn) (relayOracleReduction_perfectCompleteness K β i hn)

omit [DecidableEq K] [Fact (β 0 = 1)] [SampleableType L] in
private theorem completeCommit (i : Fin ℓ) (hc : IsCommitmentRound ℓ ϑ i) :
    (compareReduction (commitV i hc) (commitProver K β i)).completeness
      challengeOracle (strictFoldOut i) (strictAt i.succ) 0 :=
  completeStep (commitOracleReduction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) i hc) _
    (commitProver_eq_legacy K β i) (commitOracleReduction_perfectCompleteness K β i hc)

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeFoldRelay (i : Fin ℓ) (hn : ¬ IsCommitmentRound ℓ ϑ i) :
    (compareReduction (foldRelayOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly) i hn)
      (foldRelayProver K β (𝓑 := 𝓑) multpoly i hn)).completeness
        challengeOracle (strictAt i.castSucc) (strictAt i.succ) 0 :=
  completeAppend (foldV i) (relayV i hn) _ _
    (completeFold K β (𝓑 := 𝓑) multpoly i)
    (completeRelay K β (𝓑 := 𝓑) multpoly i hn)

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeFoldCommit (i : Fin ℓ) (hc : IsCommitmentRound ℓ ϑ i) :
    (compareReduction (foldCommitOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly) i hc)
      (foldCommitProver K β (𝓑 := 𝓑) multpoly i)).completeness
        challengeOracle (strictAt i.castSucc) (strictAt i.succ) 0 :=
  completeAppend (foldV i) (commitV i hc) _ _
    (completeFold K β (𝓑 := 𝓑) multpoly i)
    (completeCommit K β (𝓑 := 𝓑) multpoly i hc)

local notation "familyAt" =>
  OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
local notation "foldRelayV" =>
  foldRelayOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
    (𝓑 := 𝓑) (multpoly := multpoly)

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeNonLastBlock (b : Fin (ℓ / ϑ - 1)) :
    (compareReduction (nonLastSingleBlockOracleVerifier K β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (multpoly := multpoly) b)
      (nonLastBlockProver K β (𝓑 := 𝓑) multpoly b)).completeness challengeOracle
        (strictAt (nonLastBlockStart b.castSucc)) (strictAt (nonLastBlockStart b.succ)) 0 := by
  let roundAt (j : Fin (ϑ - 1 + 1)) := nonLastBlockRoundIndex b j
  let idx (j : Fin (ϑ - 1)) : Fin ℓ := ⟨b * ϑ + j, bIdx_mul_ϑ_add_i_fin_ℓ_pred_lt_ℓ b j⟩
  let hn (j : Fin (ϑ - 1)) :=
    not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b j (hx := j.isLt)
  have hF := completeSeq (fun (_ : Fin (ϑ - 1)) => pSpecFoldRelay (L := L))
    (fun j => stmtAt (roundAt j)) (fun j => witAt (roundAt j)) (fun j => familyAt (roundAt j))
    (fun j => foldRelayV (idx j) (hn j)) (fun j => foldRelayProver K β (𝓑 := 𝓑) multpoly
      (idx j) (hn j)) (fun j => strictAt (roundAt j))
    (fun j => completeFoldRelay K β (𝓑 := 𝓑) multpoly (idx j) (hn j))
  let i := nonLastSingleBlockCommitIdx (ℓ := ℓ) (ϑ := ϑ) b
  let hc := isCommitmentRound_nonlastBlock (r := r) (𝓡 := R) b
  have hC := completeCast (S := stmtAt) (T := stmtAt) (W := witAt) (Wout := witAt)
    (I := familyAt) (O := familyAt) (i := i.castSucc) rfl (nonLastSingleBlockCommitIdx_succ b)
    _ _ (a := strictAt) (b := strictAt) (completeFoldCommit K β (𝓑 := 𝓑) multpoly i hc)
  exact completeAppend _ _ _ _ hF hC

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeLastBlock :
    (compareReduction (lastBlockOracleVerifier K β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (multpoly := multpoly))
      (lastBlockProver K β (𝓑 := 𝓑) multpoly)).completeness challengeOracle
        (strictAt (nonLastBlockStart (Fin.last (ℓ / ϑ - 1)))) (strictAt (Fin.last ℓ)) 0 := by
  let roundAt (j : Fin (ϑ + 1)) : Fin (ℓ + 1) :=
    ⟨(ℓ / ϑ - 1) * ϑ + j, lastBlockIdx_mul_ϑ_add_x_lt_ℓ_succ j (hx := Fin.is_le j)⟩
  let idx (j : Fin ϑ) : Fin ℓ := ⟨(ℓ / ϑ - 1) * ϑ + j, lastBlockIdx_mul_ϑ_add_fin_lt_ℓ j⟩
  have hF := completeSeq (fun (_ : Fin ϑ) => pSpecFoldRelay (L := L))
    (fun j => stmtAt (roundAt j)) (fun j => witAt (roundAt j)) (fun j => familyAt (roundAt j))
    (fun j => foldRelayV (idx j) (not_isCommitmentRound_lastBlock j))
    (fun j => foldRelayProver K β (𝓑 := 𝓑) multpoly (idx j) (not_isCommitmentRound_lastBlock j))
    (fun j => strictAt (roundAt j))
    (fun j => completeFoldRelay K β (𝓑 := 𝓑) multpoly (idx j)
      (not_isCommitmentRound_lastBlock j))
  exact completeCast (S := stmtAt) (T := stmtAt) (W := witAt) (Wout := witAt)
    (I := familyAt) (O := familyAt) lastBlockStartIdx_eq lastBlockEndIdx_eq
    _ _ (a := strictAt) (b := strictAt) hF

omit [DecidableEq K] [Fact (β 0 = 1)] in
private theorem completeFolds :
    (compareReduction (sumcheckFoldOracleVerifier K β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (multpoly := multpoly))
      (sumcheckFoldProver K β (𝓑 := 𝓑) multpoly)).completeness challengeOracle
        (strictAt 0) (strictAt (Fin.last ℓ)) 0 := by
  have hN := completeSeq
    (fun b : Fin (ℓ / ϑ - 1) =>
      pSpecFullNonLastBlock K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) b)
    (fun j => stmtAt (nonLastBlockStart j)) (fun j => witAt (nonLastBlockStart j))
    (fun j => familyAt (nonLastBlockStart j))
    (fun b => nonLastSingleBlockOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly) b)
    (nonLastBlockProver K β (𝓑 := 𝓑) multpoly) (fun j => strictAt (nonLastBlockStart j))
    (completeNonLastBlock K β (𝓑 := 𝓑) multpoly)
  have hF := completeAppend
    (nonLastBlocksOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly))
    (lastBlockOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multpoly))
    _ _ hN (completeLastBlock K β (𝓑 := 𝓑) multpoly)
  exact completeCast
    (p := pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (S := stmtAt) (T := stmtAt) (W := witAt) (Wout := witAt)
    (I := familyAt) (O := familyAt) (i := nonLastBlockStart 0) (i' := 0)
    (j := Fin.last ℓ) (j' := Fin.last ℓ) (fin_zero_mul_eq (ϑ := ϑ) _) rfl
    _ _ (a := strictAt) (b := strictAt) hF

omit [DecidableEq K] in
private theorem completeScalar (multiplier : Multiplier Context L ℓ) :
    (compareReduction (finalSumcheckVerifier K β multiplier (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑))
      (finalScalarProver K β (𝓑 := 𝓑) multiplier)).completeness challengeOracle
        (strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (Fin.last ℓ))
        (strictFinalSumcheckRelOut K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)) 0 :=
  completeStep (finalSumcheckOracleReduction K β multiplier (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)) _
    (finalScalarProver_eq_legacy K β (𝓑 := 𝓑) multiplier)
    (finalSumcheckOracleReduction_perfectCompleteness K β multiplier ambient.init ambient.impl)

omit [SampleableType L] in
private theorem completeQuery (γ : ℕ) :
    (compareReduction (outputInterfaces := fun i : Empty => nomatch i)
      (QueryPhase.queryOracleVerifier K β (ϑ := ϑ) γ (h_ℓ_add_R_rate := h_rate))
      (fun _ => queryProver K β (h_rate := h_rate) γ)).completeness challengeOracle
        (strictFinalSumcheckRelOut K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
        acceptRejectOracleRel 0 :=
  completeStep (outputInterfaces := fun i : Empty => nomatch i)
    (QueryPhase.queryOracleReduction K β (ϑ := ϑ) γ (h_ℓ_add_R_rate := h_rate)) _
    (queryProver_eq_legacy K β (ϑ := ϑ) γ)
    (QueryPhase.queryOracleReduction_perfectCompleteness K β γ ambient.init ambient.impl)

omit [DecidableEq K] in
private theorem completeCore (multiplier : Multiplier Context L ℓ) :
    (compareReduction (coreInteractionOracleVerifier K β multiplier (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)) (coreProver K β (𝓑 := 𝓑) multiplier)).completeness
      challengeOracle (strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
        (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0)
      (strictFinalSumcheckRelOut K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)) 0 :=
  completeAppend
    (sumcheckFoldOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
      (𝓑 := 𝓑) (multpoly := multiplier.polynomial))
    (finalSumcheckVerifier K β multiplier (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑))
    (sumcheckFoldProver K β (𝓑 := 𝓑) multiplier.polynomial)
    (finalScalarProver K β (𝓑 := 𝓑) multiplier)
    (completeFolds K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) multiplier.polynomial)
    (completeScalar K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) multiplier)

/-- The native prover succeeds on exactly encoded inputs against the reference verifier.
Consequently any verifier agreeing with the reference is perfectly complete with this prover. -/
theorem fullProver_perfectCompleteness (γ : ℕ) (multiplier : Multiplier Context L ℓ) :
    (Interactive.OracleReduction.mk
      (fullProver K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) γ multiplier)
      (embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (FullBinaryBasefold.fullOracleVerifier K β multiplier γ (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)))).completeness challengeOracle
        (strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0) acceptRejectOracleRel 0 := by
  exact completeAppend (outputInterfaces := fun i : Empty => nomatch i)
    (coreInteractionOracleVerifier K β multiplier (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑))
    (QueryPhase.queryOracleVerifier K β (ϑ := ϑ) γ (h_ℓ_add_R_rate := h_rate))
    (coreProver K β (𝓑 := 𝓑) multiplier) (fun _ => queryProver K β (h_rate := h_rate) γ)
    (completeCore K β (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) multiplier)
    (completeQuery K β (ϑ := ϑ) (h_rate := h_rate) γ)

end BinaryBasefold

end Completeness

end Binius.BinaryBasefold.Interaction
