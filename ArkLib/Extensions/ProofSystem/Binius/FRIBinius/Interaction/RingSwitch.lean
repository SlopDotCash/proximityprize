/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.ProofSystem.Binius.FRIBinius.RingSwitch
public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitchTailAgreement
public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitchTailCompleteness
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Composition
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Sampling
public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.Interactive.Security.Agreement

/-!
# Tensor ring switching in the Interactive framework

The reduction forwards the input oracle and returns a packed-polynomial evaluation claim
together with the original query and batching challenge. Completeness uses exact first-oracle
encodings at both endpoints; knowledge soundness uses the existing proximity relations.
-/

@[expose] public section

noncomputable section

namespace Binius.FRIBinius.Interaction.RingSwitch

open PFunctor FreeM Interactive Interaction.TwoParty.Lens Module OracleComp OracleSpec
  RingSwitching.Packing
open Sumcheck.Structured (MultilinearPoly)
open scoped NNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
  {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] {r : ℕ} [NeZero r] (b : Basis (Fin r) 𝔽₂ L)
  {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)

local notation "profile" => biniusProfile κ L K β
local notation "interface" =>
  FRIBinius.RingSwitch.inputInterface b (ϑ := ϑ) h_rate
local notation "context" => FRIBinius.RingSwitch.Context κ (L := L) (ℓ := ℓ)

section Head

local notation "packing" => PackingData.ofBasis (RingSwitching.RingSwitchingProfile.basis profile)
local notation "layout" => TensorPrefix.layout profile h_dim
local notation "batching" => BatchingRule.eqFold L κ
local notation "commitment" => TensorPrefix.commitment interface
local notation "oracles" =>
  OracleBundle.ofIndexed (PackedCommitment.OStmt commitment) (PackedCommitment.Oᵢ commitment)
local notation "carrier" => TensorPrefix.messageEquiv profile
local notation "headIn" => Head.Input packing ℓ' layout
local notation "headOut" => Head.Output packing ℓ' layout batching

/-- The batching head sends the tensor carrier and receives one batching challenge. -/
@[implicit_reducible]
def headProtocol : OracleProtocolSpec :=
  .liftBind (.oracle (profile).A OracleInterface.instDefault) fun _ =>
    .liftBind (.challenge (Fin κ → L)) fun _ => .pure ⟨⟩

/-- Send the partial evaluations, then return the product claim and packed witness. -/
def headProver : Interactive.OracleProver (headProtocol κ K β) headIn oracles
    (layout).Source headOut oracles (Sumcheck.Structured.MultilinearPoly L ℓ') :=
  fun stmt data source =>
    let α := Head.partials packing ℓ' layout stmt.1 source
    let packed := (packing).packedMLE ((layout).components source)
    pure ⟨(carrier).symm α, pure fun chal =>
      pure ((Head.nextStatement packing ℓ' layout batching stmt α chal, data), packed)⟩

open scoped Classical in
/-- Query the carrier, check reconstruction, and pass the input oracle through. -/
def headVerifier : Interactive.OracleVerifier (headProtocol κ K β) headIn headOut oracles oracles
    where
  verify stmt view := OptionT.mk do
    let z : (profile).A ← liftM ((pathBundle oracles (headProtocol κ K β) view.path).spec.query
      (.inr (.inl ())))
    let α := (carrier) z
    return if Head.check packing ℓ' layout stmt α then
      some (Head.nextStatement packing ℓ' layout batching stmt α view.2.1) else none
  outputMap _ view := OracleMap.fst oracles (oracleMessageBundle (headProtocol κ K β) view.path)

/-- The batching head with its native prover and verifier. -/
def headReduction := Interactive.OracleReduction.mk
  (headProver κ K β b (ϑ := ϑ) h_rate h_dim)
  (headVerifier κ K β b (ϑ := ϑ) h_rate h_dim)

omit [Fintype L] [DecidableEq L] in
/-- The head has the same message and challenge shapes as the original tensor head. -/
theorem headProtocol_eq :
    headProtocol κ K β = Legacy.oracleProtocol (TensorPrefix.headPSpec profile) := rfl

omit [NeZero R] in
/-- The native head produces the same messages and packed output as the legacy head. -/
theorem headProver_eq :
    headProver κ K β b (ϑ := ϑ) h_rate h_dim =
      (Binius.Interaction.reduction (TensorPrefix.headReduction profile h_dim interface)).prover :=
  rfl

omit [NeZero R] in
open scoped Classical in
/-- The native and legacy heads make the same decision and forward the same oracle. -/
theorem headVerifier_agrees :
    (headVerifier κ K β b (ϑ := ϑ) h_rate h_dim).Agrees
      (Legacy.embedOracleVerifier (TensorPrefix.headVerifier profile h_dim interface)) := by
  intro stmt data tr
  let v := TensorPrefix.headVerifier profile h_dim interface
  let t := Legacy.oracleDecode (TensorPrefix.headPSpec profile) tr
  have hold :
      (Legacy.embedOracleVerifier v).decisionOn (stmt, data) tr =
        Legacy.emptyValue (v.toVerifier.verify (stmt, data) t).run := by
    exact (congrArg₂ (fun res out => res.map (fun s => (s, out)))
      (Legacy.embedOracleVerifier_verifyWith v stmt data tr)
      (Legacy.embedOracleVerifier_outputMap_f v stmt data tr)).trans
        (Legacy.emptyValue_map _ _).symm
  change _ = (Legacy.embedOracleVerifier v).decisionOn (stmt, data) tr
  rw [hold]
  let g := TensorPrefix.headGuardedForm profile h_dim interface
  have hg : v.toVerifier.verify (stmt, data) t =
      if g.check (stmt, data) t then pure (g.out (stmt, data) t) else failure :=
    g.verify_eq _ _
  rw [hg]
  rcases tr with ⟨z, ⟨c, ⟨⟩⟩⟩
  change (if Head.check packing ℓ' layout stmt (carrier z) then
        some (Head.nextStatement packing ℓ' layout batching stmt (carrier z) c)
        else none).map (fun s => (s, data)) =
      Legacy.emptyValue ((if decide (Head.check packing ℓ' layout stmt (carrier z)) then
        pure (Head.nextStatement packing ℓ' layout batching stmt (carrier z) c, data)
        else failure : OptionT (OracleComp emptySpec0) _).run)
  by_cases h : Head.check packing ℓ' layout stmt (carrier z) <;> simp [h] <;> rfl

omit [NeZero R] in
/-- The native head is perfectly complete from the strict input to the strict product claim. -/
theorem headPerfectCompleteness :
    (headReduction κ K β b (ϑ := ϑ) h_rate h_dim).completeness
      (Binius.Interaction.challengeOracle (pSpec := TensorPrefix.headPSpec profile))
      (TensorPrefix.relIn profile h_dim (interface).strictView)
      (TensorPrefix.headRelOut profile h_dim (interface).strictView) 0 := by
  apply (Interactive.OracleVerifier.Agrees.oracleReduction_completeness_iff
    (headVerifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim) _ _ _ _ _).mpr
  have hp := headProver_eq κ K β b (ϑ := ϑ) h_rate h_dim
  rw [hp]
  have hc := TensorPrefix.headReduction_perfectCompleteness profile h_dim (interface).strictView
    Binius.Interaction.ambient.init Binius.Interaction.ambient.impl
  rw [TensorPrefix.headReduction_strictView_eq] at hc
  exact Binius.Interaction.completeness (TensorPrefix.headReduction profile h_dim interface) hc

omit [NeZero R] in
/-- The native head has the same per-challenge knowledge error as the original tensor head. -/
theorem headRbrKnowledgeSoundness :
    (headVerifier κ K β b (ϑ := ϑ) h_rate h_dim).rbrKnowledgeSoundnessUsing
      (fun x w => (x, w) ∈ TensorPrefix.relIn profile h_dim interface)
      (fun _ _ out w => (out, w) ∈ TensorPrefix.headRelOut profile h_dim interface)
      (Binius.Interaction.draw (pSpec := TensorPrefix.headPSpec profile))
      (Binius.Interaction.nodeError (TensorPrefix.headRbrError profile)) := by
  have h := Binius.Interaction.rbrKnowledgeSoundness _
    (TensorPrefix.headVerifier_rbrKnowledgeSoundness profile h_dim interface
      (binaryBasefold_initialCompatibility_functional L b ℓ' R ϑ h_rate)
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)
  have hagrees := (headVerifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim).toPlain_eq
  change (headVerifier κ K β b (ϑ := ϑ) h_rate h_dim).toPlain.rbrKnowledgeSoundnessUsing
    _ _ _ _ _
  rw [hagrees]
  exact h

section Full

/-- The original scalar ring switch consists of the batching head followed by product sumcheck. -/
def protocol : OracleProtocolSpec :=
  (headProtocol κ K β).append (fun _ => ProductSumcheck.Interaction.protocol L ℓ')

omit [Fintype L] [DecidableEq L] [NeZero ℓ'] in
/-- Appending the native phases preserves the full original wire schedule. -/
theorem protocol_eq :
    protocol κ K β (ℓ' := ℓ') =
      Legacy.oracleProtocol (TensorPrefix.pSpec profile (ℓ' := ℓ')) := by
  unfold protocol
  rw [headProtocol_eq, ProductSumcheck.Interaction.protocol_eq]
  exact (Binius.Interaction.oracleProtocol_append (TensorPrefix.headPSpec profile)
    (ProductSumcheck.pSpec L ℓ')).symm

/-- The head and the sumcheck tail both pass through the same original commitment. -/
def nativeReduction :=
  let front := headReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let back := ProductSumcheck.Interaction.reduction (TensorPrefix.multiplier profile h_dim)
    commitment
  front.append (fun _ => back) (Binius.Interaction.forwardCompatibility
    front.verifier back.verifier (fun _ _ => rfl) (fun _ _ => rfl))

local notation "tailSpec" => ProductSumcheck.pSpec L ℓ'
local notation "tailNativeReduction" =>
  ProductSumcheck.Interaction.reduction (TensorPrefix.multiplier profile h_dim) commitment

omit [NeZero R] in
private theorem proveFrom_strict (data : (oracles).Data) (x : MultilinearPoly L ℓ') :
    ∀ (k i : ℕ) (h : i + k = ℓ')
      (stmt : ProductSumcheck.Statement context L (⟨i, by omega⟩ : Fin (ℓ' + 1))),
      ProductSumcheck.Interaction.proveFrom (TensorPrefix.multiplier profile h_dim)
          (TensorPrefix.commitment (interface).strictView) data x k i h stmt =
        ProductSumcheck.Interaction.proveFrom (TensorPrefix.multiplier profile h_dim)
          commitment data x k i h stmt
  | 0, _, _, _ => rfl
  | k + 1, i, h, stmt => by
    simp only [ProductSumcheck.Interaction.proveFrom]
    congr 3
    funext c
    exact proveFrom_strict data x k (i + 1) (by omega) _

omit [NeZero R] in
private theorem tailNativeReduction_strict :
    ProductSumcheck.Interaction.reduction (TensorPrefix.multiplier profile h_dim)
      (TensorPrefix.commitment (interface).strictView) = tailNativeReduction := by
  unfold ProductSumcheck.Interaction.reduction
  congr 1
  funext stmt data x
  exact proveFrom_strict κ K β b h_rate h_dim data x ℓ' 0 (Nat.zero_add ℓ') stmt

/-- The native scalar tail read at its original indexed schedule. -/
def tailReduction : Interactive.OracleReduction (Legacy.oracleProtocol tailSpec)
    headOut oracles (Sumcheck.Structured.MultilinearPoly L ℓ')
    (ProductSumcheck.Interaction.Evaluation context L ℓ') oracles
    (Sumcheck.Structured.MultilinearPoly L ℓ') :=
  ProductSumcheck.Interaction.protocol_eq L ℓ' ▸ tailNativeReduction

private theorem transportVerifier {p q : OracleProtocolSpec} {S T W W' : Type} {B C : OracleBundle}
    (e : p = q) (red : Interactive.OracleReduction p S B W T C W') :
    (e ▸ red : Interactive.OracleReduction q S B W T C W').verifier = red.verifier.cast e := by
  subst q
  rfl

private theorem transportCompleteness {p q : OracleProtocolSpec} {S T W W' : Type}
    {B C : OracleBundle} (e : p = q) (red : Interactive.OracleReduction p S B W T C W')
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles q))
    (input : Set ((S × B.Data) × W)) (output : Set ((T × C.Data) × W'))
    (h : red.completeness (e.symm ▸ oracle) input output 0) :
    (e ▸ red : Interactive.OracleReduction q S B W T C W').completeness
      oracle input output 0 := by
  subst q
  exact h

private theorem castOutputMap {p q : OracleProtocolSpec} {S T : Type} {B : OracleBundle}
    (e : p = q) (V : Interactive.OracleVerifier p S T B B)
    (h : ∀ stmt view, V.outputMap stmt view = OracleMap.fst _ _) :
    ∀ stmt view, (V.cast e).outputMap stmt view = OracleMap.fst _ _ := by
  subst q
  exact h

omit [NeZero R] in
private theorem tailVerifier_eq :
    (tailReduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier =
      (tailNativeReduction).verifier.cast (ProductSumcheck.Interaction.protocol_eq L ℓ') :=
  transportVerifier (ProductSumcheck.Interaction.protocol_eq L ℓ') tailNativeReduction

omit [NeZero R] in
/-- Reindexing the native tail does not change which oracles it forwards. -/
theorem tailOutputMap :
    ∀ stmt view, (tailReduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.outputMap stmt view =
      OracleMap.fst _ _ := by
  rw [tailVerifier_eq]
  exact castOutputMap _ _ (fun _ _ => rfl)

/-- The native reduction read on the original indexed schedule, for composing with the opening. -/
def reduction : Interactive.OracleReduction
    (Legacy.oracleProtocol (TensorPrefix.pSpec profile (ℓ' := ℓ')))
    headIn oracles (layout).Source (ProductSumcheck.Interaction.Evaluation context L ℓ')
    oracles (Sumcheck.Structured.MultilinearPoly L ℓ') :=
  let front := headReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let tail := tailReduction κ K β b (ϑ := ϑ) h_rate h_dim
  Binius.Interaction.appendConstCast
    (Binius.Interaction.oracleProtocol_append (TensorPrefix.headPSpec profile) tailSpec).symm
    front tail (Binius.Interaction.forwardCompatibility front.verifier tail.verifier
      (fun _ _ => rfl) (tailOutputMap κ K β b (ϑ := ϑ) h_rate h_dim))

omit [NeZero R] in
/-- Agreement of the scalar tail gives agreement of the full native ring switch. -/
theorem verifier_agrees_of_tail
    (hTail : ((tailNativeReduction).verifier.cast
      (ProductSumcheck.Interaction.protocol_eq L ℓ')).Agrees
        (Legacy.embedOracleVerifier
          (ProductSumcheck.verifier (TensorPrefix.multiplier profile h_dim) commitment))) :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.Agrees
      (Legacy.embedOracleVerifier (FRIBinius.RingSwitch.verifier κ K β b h_rate h_dim)) := by
  have htail : (tailReduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.Agrees
      (Legacy.embedOracleVerifier
        (ProductSumcheck.verifier (TensorPrefix.multiplier profile h_dim) commitment)) := by
    rw [tailVerifier_eq]
    exact hTail
  let front := headReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let tail := tailReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let compat := Binius.Interaction.forwardCompatibility front.verifier tail.verifier
    (fun _ _ => rfl) (tailOutputMap κ K β b (ϑ := ϑ) h_rate h_dim)
  have hv := Binius.Interaction.appendConstCast_verifier
    (Binius.Interaction.oracleProtocol_append (TensorPrefix.headPSpec profile) tailSpec).symm
    front tail compat
  have ha := Binius.Interaction.appendVerifier_agrees (TensorPrefix.headPSpec profile) tailSpec
    (TensorPrefix.headVerifier profile h_dim interface) _ front.verifier tail.verifier
    (headVerifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim) htail compat
  exact hv.symm ▸ ha

omit [NeZero R] in
/-- The native ring switch has the same accepting verdicts and output oracles as the old one. -/
theorem verifier_agrees :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.Agrees
      (Legacy.embedOracleVerifier (FRIBinius.RingSwitch.verifier κ K β b h_rate h_dim)) :=
  verifier_agrees_of_tail κ K β b (ϑ := ϑ) h_rate h_dim
    (ProductSumcheck.Interaction.verifier_agrees (TensorPrefix.multiplier profile h_dim) commitment)

omit [NeZero R] in
/-- The native head and a complete scalar tail give complete ring switching. -/
theorem perfectCompleteness_of_tail
    (hTail : ∀ oracle, (tailNativeReduction).completeness oracle
      (TensorPrefix.headRelOut profile h_dim (interface).strictView)
      ((TensorPrefix.commitment (interface).strictView).evalRelWithContext context) 0) :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).completeness
      (Binius.Interaction.challengeOracle
        (pSpec := TensorPrefix.pSpec profile (ℓ' := ℓ')))
      (TensorPrefix.relIn profile h_dim (interface).strictView)
      ((TensorPrefix.commitment (interface).strictView).evalRelWithContext context) 0 := by
  let front := headReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let tail := tailReduction κ K β b (ϑ := ϑ) h_rate h_dim
  let p := TensorPrefix.headPSpec profile
  have ht := transportCompleteness (ProductSumcheck.Interaction.protocol_eq L ℓ')
    tailNativeReduction (Binius.Interaction.challengeOracle (pSpec := tailSpec)) _ _ (hTail _)
  let compat := Binius.Interaction.forwardCompatibility front.verifier tail.verifier
    (fun _ _ => rfl) (tailOutputMap κ K β b (ϑ := ϑ) h_rate h_dim)
  have h := Binius.Interaction.appendConstCast_perfectCompleteness
    (Binius.Interaction.oracleProtocol_append p tailSpec).symm front tail compat
    (Binius.Interaction.draw (pSpec := p)) (Binius.Interaction.draw (pSpec := tailSpec))
    (headPerfectCompleteness κ K β b (ϑ := ϑ) h_rate h_dim) ht
  rw [Binius.Interaction.appendDrawCast_eq p tailSpec] at h
  exact h

end Full
end Head

omit [NeZero R] in
/-- Exact input encodings give exact output encodings for the packed evaluation claim. -/
theorem perfectCompleteness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).completeness
      Binius.Interaction.challengeOracle
      (TensorPrefix.relIn profile h_dim (interface).strictView)
      ((TensorPrefix.commitment (interface).strictView).evalRelWithContext context) 0 := by
  apply perfectCompleteness_of_tail κ K β b (ϑ := ϑ) h_rate h_dim
  intro oracle
  have hc := ProductSumcheck.Interaction.perfectCompleteness
    (TensorPrefix.multiplier profile h_dim) (TensorPrefix.commitment (interface).strictView) oracle
  rw [tailNativeReduction_strict] at hc
  exact hc

omit [NeZero R] in
/-- The reduction preserves the existing round-by-round knowledge error on each challenge. -/
theorem rbrKnowledgeSoundness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.rbrKnowledgeSoundnessUsing
      (fun x w => (x, w) ∈ TensorPrefix.relIn profile h_dim interface)
      (fun _ _ out w => (out, w) ∈
        (TensorPrefix.commitment interface).evalRelWithContext context)
      Binius.Interaction.draw (Binius.Interaction.nodeError (TensorPrefix.rbrError profile)) := by
  have h := Binius.Interaction.rbrKnowledgeSoundness _
    (FRIBinius.RingSwitch.verifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)
  change (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.toPlain.rbrKnowledgeSoundnessUsing
    _ _ _ _ _
  rw [(verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim).toPlain_eq]
  exact h

omit [NeZero R] in
/-- The ordinary knowledge error is the batching error plus the relocation sumcheck error. -/
theorem knowledgeSoundness :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim).verifier.nonAdaptiveKnowledgeSoundness
      Binius.Interaction.challengeOracle
      (TensorPrefix.relIn profile h_dim interface)
      ((TensorPrefix.commitment interface).evalRelWithContext context)
      (Interactive.Legacy.knowledgeOutputDecoderOn _)
      (κ / Fintype.card L + ℓ' * (2 / Fintype.card L) : ℝ≥0) := by
  apply ((verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim).nonAdaptiveKnowledgeSoundness_iff _ _ _ _ _).mpr
  exact Binius.Interaction.knowledgeSoundness _
    (FRIBinius.RingSwitch.verifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

end Binius.FRIBinius.Interaction.RingSwitch
