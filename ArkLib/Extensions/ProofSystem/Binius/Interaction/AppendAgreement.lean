/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Schedule
public import ArkLib.Interactive.Oracle.Reassociation
public import ArkLib.Interactive.Legacy.OracleExecution
public import ArkLib.Interactive.Security.Agreement

/-!
# Agreement of appended Binius verifiers

The native append splits an oracle transcript at the phase boundary. Decoding its two parts
gives the same legacy transcript as decoding the appended path in one pass.
-/

@[expose] public section

namespace Binius.Interaction

open PFunctor FreeM Interactive Interactive.Legacy Interaction.TwoParty.Lens
open _root_.ProtocolSpec OracleComp OracleSpec

variable {a b : ℕ} (A : _root_.ProtocolSpec a) (B : _root_.ProtocolSpec b)
  [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)]

private abbrev encodeOracleFrom {n : ℕ} (p : _root_.ProtocolSpec n)
    [∀ i, OracleInterface (p.Message i)] (t : FullTranscript p)
    (k m : ℕ) (h : k + m = n) : OracleTranscript (oracleSuffix p k m h) :=
  encodeFrom oracleRoles (oracleRound p) (fun j => oracleMoveEquiv p j _ rfl) t k m h

private theorem encodeOracleFrom_congr_len {n : ℕ} (p : _root_.ProtocolSpec n)
    [∀ i, OracleInterface (p.Message i)] (t : FullTranscript p)
    (k : ℕ) {m m' : ℕ} (e : m = m') (h : k + m = n) (h' : k + m' = n) :
    HEq (encodeOracleFrom p t k m h) (encodeOracleFrom p t k m' h') := by
  subst m'
  rfl

private theorem heqConstSigma {X X' Y Y' : Type} (hX : X = X') (hY : Y = Y')
    {x : X} {x' : X'} {y : Y} {y' : Y'} (hx : HEq x x') (hy : HEq y y') :
    HEq (⟨x, y⟩ : (_ : X) × Y) (⟨x', y'⟩ : (_ : X') × Y') := by
  subst hX hY
  cases eq_of_heq hx
  cases eq_of_heq hy
  rfl

omit [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)] in
private theorem append_left_heq (t₁ : FullTranscript A) (t₂ : FullTranscript B) (i : Fin a) :
    HEq ((t₁ ++ₜ t₂) (Fin.castAdd b i)) (t₁ i) :=
  (FullTranscript.fst_apply_heq (t₁ ++ₜ t₂) i).symm.trans
    (heq_of_eq (congrFun (FullTranscript.append_fst t₁ t₂) i))

omit [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)] in
private theorem append_right_heq (t₁ : FullTranscript A) (t₂ : FullTranscript B) (i : Fin b) :
    HEq ((t₁ ++ₜ t₂) (Fin.natAdd a i)) (t₂ i) :=
  (FullTranscript.snd_apply_heq (t₁ ++ₜ t₂) i).symm.trans
    (heq_of_eq (congrFun (FullTranscript.append_snd t₁ t₂) i))

private theorem encodeOracle_natAdd (t₁ : FullTranscript A) (t₂ : FullTranscript B) :
    ∀ (k m : ℕ) (h : k + m = b),
      HEq (encodeOracleFrom (A ++ₚ B) (t₁ ++ₜ t₂) (a + k) m (by omega))
        (encodeOracleFrom B t₂ k m h)
  | _, 0, _ => HEq.rfl
  | k, m + 1, h => by
    have hround := oracleRound_append_natAdd A B (⟨k, by omega⟩ : Fin b)
    have htail := chain_natAdd (P := OraclePoly) (oracleRound (A ++ₚ B)) (oracleRound B)
      (oracleRound_append_natAdd A B) (k + 1) m (by omega) (by omega)
    apply heqConstSigma (congrArg (Move oracleRoles) hround) (congrArg OracleTranscript htail)
    · exact (oracleMoveEquiv_symm_heq _ _ _ _ _).trans
        ((append_right_heq A B t₁ t₂ ⟨k, by omega⟩).trans
          (oracleMoveEquiv_symm_heq _ _ _ _ _).symm)
    · exact encodeOracle_natAdd t₁ t₂ (k + 1) m (by omega)

private theorem encodeOracle_append (t₁ : FullTranscript A) (t₂ : FullTranscript B) :
    ∀ (k m : ℕ) (h : k + m = a),
      HEq (encodeOracleFrom (A ++ₚ B) (t₁ ++ₜ t₂) k (m + b) (by omega))
        (Generic.Transcript.append (oracleSuffix A k m h) (fun _ => oracleProtocol B)
          (encodeOracleFrom A t₁ k m h) (encodeOracleFrom B t₂ 0 b (Nat.zero_add b)))
  | k, 0, h => by
    have hk : k = a := by omega
    subst k
    refine (encodeOracleFrom_congr_len (A ++ₚ B) (t₁ ++ₜ t₂) a
      (Nat.zero_add b) (by omega) (by omega)).trans ?_
    exact encodeOracle_natAdd A B t₁ t₂ 0 b (Nat.zero_add b)
  | k, m + 1, h => by
    have hlen := encodeOracleFrom_congr_len (A ++ₚ B) (t₁ ++ₜ t₂) k
      (show m + 1 + b = m + b + 1 by omega) (by omega) (by omega)
    refine HEq.trans hlen ?_
    have hround := oracleRound_append_castAdd A B (⟨k, by omega⟩ : Fin a)
    have htail := oracleSuffix_append A B (k + 1) m (by omega)
    simp only [Fin.castAdd_mk] at hround
    apply heqConstSigma (congrArg (Move oracleRoles) hround) (congrArg OracleTranscript htail)
    · exact (oracleMoveEquiv_symm_heq _ _ _ _ _).trans
        ((append_left_heq A B t₁ t₂ ⟨k, by omega⟩).trans
          (oracleMoveEquiv_symm_heq _ _ _ _ _).symm)
    · exact encodeOracle_append t₁ t₂ (k + 1) m (by omega)

/-- Read the phase transcripts separately or read their concatenation: the rounds agree. -/
theorem oracleDecode_append
    (t₁ : OracleTranscript (oracleProtocol A)) (t₂ : OracleTranscript (oracleProtocol B))
    (tr : OracleTranscript (oracleProtocol (A ++ₚ B)))
    (h : HEq tr (Generic.Transcript.append (oracleProtocol A) (fun _ => oracleProtocol B)
      t₁ t₂)) :
    oracleDecode (A ++ₚ B) tr = oracleDecode A t₁ ++ₜ oracleDecode B t₂ := by
  apply (oracleTranscriptEquiv (A ++ₚ B)).symm.injective
  rw [Equiv.symm_apply_apply]
  have hjoin := encodeOracle_append A B (oracleDecode A t₁) (oracleDecode B t₂)
    0 a (Nat.zero_add a)
  change HEq ((oracleTranscriptEquiv (A ++ₚ B)).symm
      (oracleDecode A t₁ ++ₜ oracleDecode B t₂))
    (Generic.Transcript.append (oracleProtocol A) (fun _ => oracleProtocol B)
      ((oracleTranscriptEquiv A).symm (oracleDecode A t₁))
      ((oracleTranscriptEquiv B).symm (oracleDecode B t₂))) at hjoin
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hjoin
  exact eq_of_heq (h.trans hjoin.symm)

private theorem decisionOn_cast {p q : OracleProtocolSpec} {S T : Type} {I O : OracleBundle}
    (e : p = q) (V : Interactive.OracleVerifier p S T I O)
    (s : S × I.Data) (t : OracleTranscript p) (t' : OracleTranscript q) (h : HEq t t') :
    (V.cast e).decisionOn s t' = V.decisionOn s t := by
  subst e
  cases eq_of_heq h
  rfl

private theorem decisionOn_append_const
    {p q : OracleProtocolSpec} {S T U : Type} {I M O : OracleBundle}
    (V₁ : Interactive.OracleVerifier p S T I M)
    (V₂ : Interactive.OracleVerifier q T U M O)
    (compatible : V₁.OutputCompatibility (protocol₂ := fun _ => q) (fun _ => V₂))
    (s : S) (data : I.Data) (t₁ : OracleTranscript p) (t₂ : OracleTranscript q) :
    (V₁.append (fun _ => V₂) compatible).decisionOn (s, data)
        (Generic.Transcript.append p (fun _ => q) t₁ t₂) =
      (V₁.decisionOn (s, data) t₁).bind fun mid => V₂.decisionOn mid t₂ := by
  change ((V₁.append (fun _ => V₂) compatible).verifyOn s data
          (Generic.Transcript.append p (fun _ => q) t₁ t₂)).map
        (fun out => (out, (V₁.append (fun _ => V₂) compatible).outputOn s data
          (Generic.Transcript.append p (fun _ => q) t₁ t₂))) =
    ((V₁.verifyOn s data t₁).map (fun mid => (mid, V₁.outputOn s data t₁))).bind
      fun mid => V₂.decisionOn mid t₂
  rw [OracleVerifier.append_verifyOn]
  cases h : V₁.verifyOn s data t₁ with
  | none => rfl
  | some mid =>
    rw [OracleVerifier.append_outputOn V₁ (fun _ => V₂) compatible s data t₁ t₂ mid h]
    rfl

private theorem decisionOn_embed {n : ℕ} {p : _root_.ProtocolSpec n}
    [∀ i, OracleInterface (p.Message i)]
    {S T : Type} {i j : Type} {I : i → Type} {O : j → Type}
    [∀ k, OracleInterface (I k)] [∀ k, OracleInterface (O k)]
    (V : _root_.OracleVerifier emptySpec0 S I T O p)
    (s : S × ∀ i, I i) (t : OracleTranscript (oracleProtocol p)) :
    (embedOracleVerifier V).decisionOn s t =
      emptyValue (V.toVerifier.verify s (oracleDecode p t)).run := by
  rw [OracleVerifier.decisionOn, embedOracleVerifier_verifyWith, embedOracleVerifier_outputMap_f]
  simp only [_root_.OracleVerifier.toVerifier, OptionT.run_mk, emptyValue_map]

private theorem emptyValue_option_bind {S T : Type} (x : OptionT (OracleComp emptySpec0) S)
    (f : S → OptionT (OracleComp emptySpec0) T) :
    emptyValue (x >>= f).run = (emptyValue x.run).bind fun s => emptyValue (f s).run := by
  rw [OptionT.run_bind]
  conv_lhs => rw [eq_pure_emptyValue x.run, Option.elimM_pure]
  cases emptyValue x.run <;> rfl

/-- Native append and the embedded legacy append make the same decision and return the same
output data, if their components agree. -/
theorem appendVerifier_agrees
    {S T U : Type} {i j k : Type} {I : i → Type} {M : j → Type} {O : k → Type}
    [inputInterface : ∀ l, OracleInterface (I l)]
    [middleInterface : ∀ l, OracleInterface (M l)]
    [outputInterface : ∀ l, OracleInterface (O l)]
    (L₁ : _root_.OracleVerifier emptySpec0 S I T M A)
    (L₂ : _root_.OracleVerifier emptySpec0 T M U O B)
    (V₁ : Interactive.OracleVerifier (oracleProtocol A) S T (family I) (family M))
    (V₂ : Interactive.OracleVerifier (oracleProtocol B) T U (family M) (family O))
    (h₁ : V₁.Agrees (embedOracleVerifier L₁)) (h₂ : V₂.Agrees (embedOracleVerifier L₂))
    (compatible : V₁.OutputCompatibility (protocol₂ := fun _ => oracleProtocol B) (fun _ => V₂)) :
    ((V₁.append (fun _ => V₂) compatible).cast (oracleProtocol_append A B).symm).Agrees
      (embedOracleVerifier (_root_.OracleVerifier.append L₁ L₂)) := by
  intro s data tr
  let tr' := _root_.cast (congrArg OracleTranscript (oracleProtocol_append A B)) tr
  let parts := Generic.Transcript.split (oracleProtocol A) (fun _ => oracleProtocol B) tr'
  have hj := Generic.Transcript.append_split (oracleProtocol A) (fun _ => oracleProtocol B) tr'
  have htr : HEq tr (Generic.Transcript.append (oracleProtocol A) (fun _ => oracleProtocol B)
      parts.1 parts.2) := (cast_heq _ tr).symm.trans (heq_of_eq hj.symm)
  have hd := oracleDecode_append A B parts.1 parts.2 tr htr
  rw [decisionOn_cast _ _ _ _ _ htr.symm, decisionOn_append_const]
  rw [h₁ s data parts.1]
  simp_rw [show ∀ mid : T × (family M).Data,
    V₂.decisionOn mid parts.2 = (embedOracleVerifier L₂).decisionOn mid parts.2 from
    fun mid => h₂ mid.1 mid.2 parts.2]
  rw [decisionOn_embed]
  simp_rw [decisionOn_embed L₂]
  rw [decisionOn_embed, _root_.OracleVerifier.append_toVerifier, hd]
  simp only [_root_.Verifier.append, FullTranscript.append_fst, FullTranscript.append_snd]
  exact (emptyValue_option_bind _ _).symm

end Binius.Interaction
