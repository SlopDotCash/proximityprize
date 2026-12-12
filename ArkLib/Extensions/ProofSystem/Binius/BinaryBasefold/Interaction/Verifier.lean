/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Legacy.OracleReduction
public import ArkLib.ProofSystem.Binius.BinaryBasefold.General

/-!
# Binary Basefold's interaction-layer verifier

The verifier runs the sumcheck guards on the queried round polynomials, checks the final scalar,
then checks the sampled codeword fibers. Relay steps preserve the committed oracles, while
commit steps extend the family. The final query test routes each query to the original input
or the commitment that supplies its codeword. The agreement theorem compares the resulting
verifier with the reference on the same schedule.
-/

@[expose] public section

noncomputable section

namespace Binius.BinaryBasefold.Interaction

open OracleSpec OracleComp ProtocolSpec Interactive.Legacy AdditiveNTT
  MvPolynomial Polynomial Binius.BinaryBasefold.CoreInteraction
open Interaction.TwoParty.Lens

private abbrev Check {ι : Type} (S : Type) (O : ι → Type)
    [∀ i, OracleInterface (O i)] (T : Type) {n : ℕ} (P : ProtocolSpec n)
    [∀ i, OracleInterface (P.Message i)] :=
  S → P.Challenges → OptionT (OracleComp (emptySpec0 + ([O]ₒ + [P.Message]ₒ))) T

private abbrev Route {I J : Type} (A : I → Type) (B : J → Type)
    [∀ i, OracleInterface (A i)] [∀ j, OracleInterface (B j)]
    {n : ℕ} (P : ProtocolSpec n) [∀ i, OracleInterface (P.Message i)] :=
  P.Challenges → QueryImpl [B]ₒ (OracleComp (emptySpec0 + ([A]ₒ + [P.Message]ₒ)))

section Composition

variable {S M T I J : Type} {A : I → Type} {B : J → Type}
  [∀ i, OracleInterface (A i)] [∀ j, OracleInterface (B j)]
  {m n : ℕ} {P : ProtocolSpec m} {Q : ProtocolSpec n}
  [∀ i, OracleInterface (P.Message i)] [∀ j, OracleInterface (Q.Message j)]

private def suffixQueries (route : Route A B P) (c : P.Challenges) :
    QueryImpl (emptySpec0 + ([B]ₒ + [Q.Message]ₒ))
      (OracleComp (emptySpec0 + ([A]ₒ + [(P ++ₚ Q).Message]ₒ))) :=
  QueryImpl.add ((QueryImpl.id' emptySpec0).liftTarget _)
    (QueryImpl.add ⟨fun q => simulateQ
      (firstQueryImpl (oSpec := emptySpec0) (OStmt₁ := A) (pSpec₁ := P) (pSpec₂ := Q))
      (route c q)⟩
      (messageQueryInr (oSpec := emptySpec0) (OStmt₁ := A) (pSpec₁ := P) (pSpec₂ := Q)))

/-- Run the prefix checks before the suffix checks, using the supplied routing for input
oracles of the suffix. -/
private def appendCheck (route : Route A B P)
    (f : Check S A M P) (g : Check M B T Q) : Check S A T (P ++ₚ Q) :=
  fun stmt c => do
    let mid ← simulateQ (firstQueryImpl (OStmt₁ := A) (pSpec₁ := P) (pSpec₂ := Q))
      (f stmt c.fst)
    simulateQ (suffixQueries (Q := Q) route c.fst) (g mid c.snd)

private theorem appendCheck_eq {K : Type} {C : K → Type} [∀ k, OracleInterface (C k)]
    (V : _root_.OracleVerifier emptySpec0 S A M B P)
    (W : _root_.OracleVerifier emptySpec0 M B T C Q) :
    appendCheck V.simulateOutputQuery V.verify W.verify = (V.append W).verify := rfl

private def passRoute : Route A A P :=
  fun _ => (QueryImpl.id' [A]ₒ).liftTarget _

private def appendOracleRoute {K : Type} {C : K → Type} [∀ k, OracleInterface (C k)]
    (route₁ : Route A B P) (route₂ : Route B C Q) : Route A C (P ++ₚ Q) :=
  fun c => ⟨fun q => simulateQ (suffixQueries (Q := Q) route₁ c.fst) (route₂ c.snd q)⟩

private theorem appendOracleRoute_eq {K : Type} {C : K → Type} [∀ k, OracleInterface (C k)]
    (V : _root_.OracleVerifier emptySpec0 S A M B P)
    (W : _root_.OracleVerifier emptySpec0 M B T C Q) :
    appendOracleRoute V.simulateOutputQuery W.simulateOutputQuery =
      (V.append W).simulateOutputQuery := rfl

private def seqRoute {m : ℕ}
    {I : Fin (m + 1) → Type} (O : (i : Fin (m + 1)) → I i → Type)
    (Oₛ : ∀ i j, OracleInterface (O i j))
    {n : Fin m → ℕ} {P : (i : Fin m) → ProtocolSpec (n i)}
    (Oₘ : ∀ i j, OracleInterface ((P i).Message j))
    (route : (i : Fin m) → @Route (I i.castSucc) (I i.succ) (O i.castSucc) (O i.succ)
      (Oₛ i.castSucc) (Oₛ i.succ) _ (P i) (Oₘ i)) :
    @Route (I 0) (I (Fin.last m)) (O 0) (O (Fin.last m)) (Oₛ 0) (Oₛ (Fin.last m)) _
      (ProtocolSpec.seqCompose P) (instOracleInterfaceMessageSeqCompose (Oₘ := Oₘ)) :=
  match m with
  | 0 => passRoute
  | _ + 1 => by
    letI : ∀ j, OracleInterface (O 0 j) := Oₛ 0
    letI : ∀ j, OracleInterface (O (Fin.succ 0) j) := Oₛ (Fin.succ 0)
    letI : ∀ j, OracleInterface (O (Fin.last _) j) := Oₛ (Fin.last _)
    letI : ∀ j, OracleInterface ((P 0).Message j) := Oₘ 0
    letI : ∀ i j, OracleInterface ((P (Fin.succ i)).Message j) := fun i => Oₘ (Fin.succ i)
    exact appendOracleRoute (route 0)
      (seqRoute (fun i => O i.succ) (fun i => Oₛ i.succ) (fun i => Oₘ i.succ)
        (fun i => route i.succ))

private theorem seqRoute_eq {m : ℕ} (S : Fin (m + 1) → Type)
    {I : Fin (m + 1) → Type} (O : (i : Fin (m + 1)) → I i → Type)
    [Oₛ : ∀ i j, OracleInterface (O i j)]
    {n : Fin m → ℕ} {P : (i : Fin m) → ProtocolSpec (n i)}
    [Oₘ : ∀ i j, OracleInterface ((P i).Message j)]
    (V : (i : Fin m) → _root_.OracleVerifier emptySpec0 (S i.castSucc) (O i.castSucc)
      (S i.succ) (O i.succ) (P i)) :
    seqRoute O Oₛ Oₘ (fun i => (V i).simulateOutputQuery) =
      (_root_.OracleVerifier.seqCompose S O V).simulateOutputQuery := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [_root_.OracleVerifier.seqCompose_succ]
    change appendOracleRoute (V 0).simulateOutputQuery
      (seqRoute (fun i => O i.succ) (fun i => Oₛ i.succ)
        (fun i => Oₘ i.succ) (fun i => (V i.succ).simulateOutputQuery)) = _
    rw [ih (S ∘ Fin.succ) (fun i => O i.succ) (V := fun i => V i.succ)]
    exact appendOracleRoute_eq _ _

private def seqCheck {m : ℕ} (S : Fin (m + 1) → Type)
    {I : Fin (m + 1) → Type} (O : (i : Fin (m + 1)) → I i → Type)
    (Oₛ : ∀ i j, OracleInterface (O i j))
    {n : Fin m → ℕ} {P : (i : Fin m) → ProtocolSpec (n i)}
    (Oₘ : ∀ i j, OracleInterface ((P i).Message j))
    (route : (i : Fin m) → @Route (I i.castSucc) (I i.succ) (O i.castSucc) (O i.succ)
      (Oₛ i.castSucc) (Oₛ i.succ) _ (P i) (Oₘ i))
    (check : (i : Fin m) → @Check (I i.castSucc) (S i.castSucc) (O i.castSucc)
      (Oₛ i.castSucc) (S i.succ) _ (P i) (Oₘ i)) :
    @Check (I 0) (S 0) (O 0) (Oₛ 0) (S (Fin.last m)) _
      (ProtocolSpec.seqCompose P) (instOracleInterfaceMessageSeqCompose (Oₘ := Oₘ)) :=
  match m with
  | 0 => fun s _ => pure s
  | _ + 1 => by
    letI : ∀ j, OracleInterface (O 0 j) := Oₛ 0
    letI : ∀ j, OracleInterface (O (Fin.succ 0) j) := Oₛ (Fin.succ 0)
    letI : ∀ j, OracleInterface ((P 0).Message j) := Oₘ 0
    letI : ∀ i j, OracleInterface ((P (Fin.succ i)).Message j) :=
      fun i => Oₘ (Fin.succ i)
    exact appendCheck (route 0) (check 0)
      (seqCheck (S ∘ Fin.succ) (fun i => O i.succ) (fun i => Oₛ i.succ)
        (fun i => Oₘ i.succ) (fun i => route i.succ) (fun i => check i.succ))

private theorem seqCheck_eq {m : ℕ} (S : Fin (m + 1) → Type)
    {I : Fin (m + 1) → Type} (O : (i : Fin (m + 1)) → I i → Type)
    [Oₛ : ∀ i j, OracleInterface (O i j)]
    {n : Fin m → ℕ} {P : (i : Fin m) → ProtocolSpec (n i)}
    [Oₘ : ∀ i j, OracleInterface ((P i).Message j)]
    (V : (i : Fin m) → _root_.OracleVerifier emptySpec0 (S i.castSucc) (O i.castSucc)
      (S i.succ) (O i.succ) (P i)) :
    seqCheck S O Oₛ Oₘ (fun i => (V i).simulateOutputQuery) (fun i => (V i).verify) =
      (_root_.OracleVerifier.seqCompose S O V).verify := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [_root_.OracleVerifier.seqCompose_succ]
    change appendCheck (V 0).simulateOutputQuery (V 0).verify
      (seqCheck (S ∘ Fin.succ) (fun i => O i.succ) (fun i => Oₛ i.succ)
        (fun i => Oₘ i.succ) (fun i => (V i.succ).simulateOutputQuery)
        (fun i => (V i.succ).verify)) = _
    rw [ih (S ∘ Fin.succ) (fun i => O i.succ) (V := fun i => V i.succ)]
    exact appendCheck_eq _ _

private def castCheck {I J : Type} {S : I → Type} {T : J → Type}
    {U : I → Type} {O : (i : I) → U i → Type} [∀ i j, OracleInterface (O i j)]
    {i i' : I} {j j' : J} (hi : i = i') (hj : j = j')
    (check : Check (S i) (O i) (T j) P) : Check (S i') (O i') (T j') P :=
  hi ▸ hj ▸ check

private theorem castCheck_eq {I J : Type} {S : I → Type} {T : J → Type}
    {U : I → Type} {O : (i : I) → U i → Type} [∀ i j, OracleInterface (O i j)]
    {W : J → Type} {B : (j : J) → W j → Type} [∀ j k, OracleInterface (B j k)]
    {i i' : I} {j j' : J} (hi : i = i') (hj : j = j')
    (V : _root_.OracleVerifier emptySpec0 (S i) (O i) (T j) (B j) P) :
    castCheck hi hj V.verify = (V.castIdx hi hj).verify := by
  subst i' j'
  rfl

private def castRoute {I J : Type}
    {U : I → Type} {O : (i : I) → U i → Type} [∀ i k, OracleInterface (O i k)]
    {W : J → Type} {B : (j : J) → W j → Type} [∀ j k, OracleInterface (B j k)]
    {i i' : I} {j j' : J} (hi : i = i') (hj : j = j')
    (route : Route (O i) (B j) P) : Route (O i') (B j') P :=
  hi ▸ hj ▸ route

private theorem castRoute_eq {I J : Type} {S : I → Type} {T : J → Type}
    {U : I → Type} {O : (i : I) → U i → Type} [∀ i k, OracleInterface (O i k)]
    {W : J → Type} {B : (j : J) → W j → Type} [∀ j k, OracleInterface (B j k)]
    {i i' : I} {j j' : J} (hi : i = i') (hj : j = j')
    (V : _root_.OracleVerifier emptySpec0 (S i) (O i) (T j) (B j) P) :
    castRoute hi hj V.simulateOutputQuery = (V.castIdx hi hj).simulateOutputQuery := by
  subst i' j'
  rfl

end Composition

variable {r : ℕ} [NeZero r] {L : Type} [Field L] [Fintype L] [DecidableEq L]
  [SampleableType L]
variable (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (Fintype.card K = 2)]
  [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)] [Fact (β 0 = 1)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable {Ctx : Type} (multiplier : Multiplier Ctx L ℓ) {𝓑 : Fin 2 ↪ L}

local notation "st" => (Statement (L := L) (ℓ := ℓ) Ctx)
local notation "os" => (OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))

private def foldCheck (i : Fin ℓ) :
    Check (st i.castSucc) (os i.castSucc) (st i.succ) (pSpecFold (L := L)) :=
  fun stmt c => do
    let h ← query (spec := [(pSpecFold (L := L)).Message]ₒ) ⟨⟨0, rfl⟩, (by exact ())⟩
    let : Decidable (foldVerifierCheck i stmt (𝓑 := 𝓑) h) := by
      unfold foldVerifierCheck
      infer_instance
    guard (foldVerifierCheck i stmt (𝓑 := 𝓑) h)
    pure (foldVerifierStmtOut i stmt h (c ⟨1, rfl⟩))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldCheck_eq (i : Fin ℓ) :
    foldCheck K β (h_rate := h_rate) (ϑ := ϑ) (Ctx := Ctx) (𝓑 := 𝓑) i =
      (foldOracleVerifier K β (h_ℓ_add_R_rate := h_rate) (ϑ := ϑ) (𝓑 := 𝓑)
        (multpoly := multiplier.polynomial) i).verify :=
  rfl

private abbrev foldRoute (i : Fin ℓ) :
    Route (os i.castSucc) (os i.castSucc) (pSpecFold (L := L)) :=
  passRoute

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldRoute_eq (i : Fin ℓ) :
    foldRoute K β (h_rate := h_rate) (ϑ := ϑ) i =
      (foldOracleVerifier K β (h_ℓ_add_R_rate := h_rate) (ϑ := ϑ) (𝓑 := 𝓑)
        (multpoly := multiplier.polynomial) i).simulateOutputQuery :=
  rfl

private abbrev referenceRelay (i : Fin ℓ) (h : ¬ IsCommitmentRound ℓ ϑ i) :=
  foldRelayOracleVerifier K β (h_ℓ_add_R_rate := h_rate) (ϑ := ϑ) (𝓑 := 𝓑)
    (multpoly := multiplier.polynomial) i h

private abbrev referenceCommit (i : Fin ℓ) (h : IsCommitmentRound ℓ ϑ i) :=
  foldCommitOracleVerifier K β (h_ℓ_add_R_rate := h_rate) (ϑ := ϑ) (𝓑 := 𝓑)
    (multpoly := multiplier.polynomial) i h

private def foldRelayCheck (i : Fin ℓ) :
    Check (st i.castSucc) (os i.castSucc) (st i.succ) (pSpecFoldRelay (L := L)) :=
  appendCheck (B := os i.castSucc) (P := pSpecFold (L := L)) (Q := pSpecRelay)
    (foldRoute K β i) (foldCheck K β (𝓑 := 𝓑) i) (fun s _ => pure s)

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldRelayCheck_eq (i : Fin ℓ) (h : ¬ IsCommitmentRound ℓ ϑ i) :
    foldRelayCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) i =
      (referenceRelay K β multiplier (𝓑 := 𝓑) i h).verify := by
  unfold foldRelayCheck
  rw [foldRoute_eq K β multiplier (𝓑 := 𝓑) i, foldCheck_eq K β multiplier (𝓑 := 𝓑) i]
  rfl

private def relayRoute (i : Fin ℓ) (h : ¬ IsCommitmentRound ℓ ϑ i) :
    Route (os i.castSucc) (os i.succ) pSpecRelay :=
  fun _ => ⟨fun q => (QueryImpl.id' [os i.castSucc]ₒ).liftTarget _ ⟨⟨q.1.val, by
    rw [toOutCodewordsCount_castSucc_eq_succ_of_not_isCommitmentRound i h]
    exact q.1.isLt⟩, q.2⟩⟩

private def foldRelayRoute (i : Fin ℓ) (h : ¬ IsCommitmentRound ℓ ϑ i) :
    Route (os i.castSucc) (os i.succ) (pSpecFoldRelay (L := L)) :=
  appendOracleRoute (P := pSpecFold (L := L)) (Q := pSpecRelay)
    (foldRoute K β i) (relayRoute K β i h)

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldRelayRoute_eq (i : Fin ℓ) (h : ¬ IsCommitmentRound ℓ ϑ i) :
    foldRelayRoute K β (ϑ := ϑ) (h_rate := h_rate) i h =
      (referenceRelay K β multiplier (𝓑 := 𝓑) i h).simulateOutputQuery := by
  unfold foldRelayRoute relayRoute
  rw [foldRoute_eq K β multiplier (𝓑 := 𝓑) i]
  rfl

private def foldCommitCheck (i : Fin ℓ) :
    Check (st i.castSucc) (os i.castSucc) (st i.succ)
      (pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) i) :=
  appendCheck (B := os i.castSucc) (P := pSpecFold (L := L))
    (Q := pSpecCommit K β (h_ℓ_add_R_rate := h_rate) i)
    (foldRoute K β i) (foldCheck K β (𝓑 := 𝓑) i) (fun s _ => pure s)

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldCommitCheck_eq (i : Fin ℓ) (h : IsCommitmentRound ℓ ϑ i) :
    foldCommitCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) i =
      (referenceCommit K β multiplier (𝓑 := 𝓑) i h).verify := by
  unfold foldCommitCheck
  rw [foldRoute_eq K β multiplier (𝓑 := 𝓑) i, foldCheck_eq K β multiplier (𝓑 := 𝓑) i]
  rfl

private def foldCommitRoute (i : Fin ℓ) (h : IsCommitmentRound ℓ ϑ i) :
    Route (os i.castSucc) (os i.succ) (pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) i) :=
  appendOracleRoute (P := pSpecFold (L := L))
    (Q := pSpecCommit K β (h_ℓ_add_R_rate := h_rate) i) (foldRoute K β i)
    (commitOutputSimulation K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) i h).simulateOutputQuery

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldCommitRoute_eq (i : Fin ℓ) (h : IsCommitmentRound ℓ ϑ i) :
    foldCommitRoute K β (ϑ := ϑ) (h_rate := h_rate) i h =
      (referenceCommit K β multiplier (𝓑 := 𝓑) i h).simulateOutputQuery := by
  unfold foldCommitRoute
  rw [foldRoute_eq K β multiplier (𝓑 := 𝓑) i]
  rfl

private abbrev referenceBlockPrefix (b : Fin (ℓ / ϑ - 1)) :=
  nonLastSingleBlockFoldRelayOracleVerifier K β (h_ℓ_add_R_rate := h_rate)
    (ϑ := ϑ) (𝓑 := 𝓑) (multpoly := multiplier.polynomial) b

private abbrev prefixRound (b : Fin (ℓ / ϑ - 1)) (i : Fin (ϑ - 1)) : Fin ℓ :=
  ⟨b * ϑ + i, bIdx_mul_ϑ_add_i_fin_ℓ_pred_lt_ℓ b i⟩

private def blockPrefixCheck (b : Fin (ℓ / ϑ - 1)) :=
  seqCheck
    (fun i : Fin (ϑ - 1 + 1) => st (nonLastBlockRoundIndex b i))
    (fun i : Fin (ϑ - 1 + 1) => os (nonLastBlockRoundIndex b i))
    (fun _ _ => inferInstance)
    (P := fun _ => pSpecFoldRelay (L := L)) (fun _ _ => inferInstance)
    (fun i => foldRelayRoute K β (prefixRound b i)
      (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt)))
    (fun i => foldRelayCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate)
      (𝓑 := 𝓑) (prefixRound b i))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem blockPrefixCheck_eq (b : Fin (ℓ / ϑ - 1)) :
    blockPrefixCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b =
      (referenceBlockPrefix K β multiplier (𝓑 := 𝓑) b).verify := by
  unfold blockPrefixCheck
  have h (i : Fin (ϑ - 1)) := foldRelayCheck_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (prefixRound b i)
    (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt))
  have hr (i : Fin (ϑ - 1)) := foldRelayRoute_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (prefixRound b i)
    (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt))
  simp_rw [h, hr]
  exact seqCheck_eq _ _ _

private def blockPrefixRoute (b : Fin (ℓ / ϑ - 1)) :=
  seqRoute
    (fun i : Fin (ϑ - 1 + 1) => os (nonLastBlockRoundIndex b i))
    (fun _ _ => inferInstance)
    (P := fun _ => pSpecFoldRelay (L := L)) (fun _ _ => inferInstance)
    (fun i => foldRelayRoute K β (prefixRound b i)
      (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem blockPrefixRoute_eq (b : Fin (ℓ / ϑ - 1)) :
    blockPrefixRoute K β (ϑ := ϑ) (h_rate := h_rate) b =
      (referenceBlockPrefix K β multiplier (𝓑 := 𝓑) b).simulateOutputQuery := by
  unfold blockPrefixRoute
  have h (i : Fin (ϑ - 1)) := foldRelayRoute_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (prefixRound b i)
    (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt))
  simp_rw [h]
  exact seqRoute_eq (fun i : Fin (ϑ - 1 + 1) => st (nonLastBlockRoundIndex b i))
    (fun i : Fin (ϑ - 1 + 1) => os (nonLastBlockRoundIndex b i))
    (fun i => referenceRelay K β multiplier (𝓑 := 𝓑) (prefixRound b i)
      (not_isCommitmentRound_of_offset_lt (r := r) (𝓡 := R) b i (hx := i.isLt)))

private abbrev blockBoundary (b : Fin (ℓ / ϑ - 1 + 1)) : Fin (ℓ + 1) :=
  ⟨b * ϑ, blockIdx_mul_ϑ_lt_ℓ_succ b⟩

private abbrev referenceBlock (b : Fin (ℓ / ϑ - 1)) :=
  nonLastSingleBlockOracleVerifier K β (h_ℓ_add_R_rate := h_rate)
    (ϑ := ϑ) (𝓑 := 𝓑) (multpoly := multiplier.polynomial) b

private def blockCheck (b : Fin (ℓ / ϑ - 1)) :
    Check (st (blockBoundary b.castSucc)) (os (blockBoundary b.castSucc))
      (st (blockBoundary b.succ)) (pSpecFullNonLastBlock K β (h_ℓ_add_R_rate := h_rate) b) :=
  appendCheck (P := pSpecFoldRelaySequence (L := L) (ϑ - 1))
    (Q := pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) (nonLastSingleBlockCommitIdx b))
    (blockPrefixRoute K β (ϑ := ϑ) (h_rate := h_rate) b)
    (blockPrefixCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b)
    (castCheck (S := st) (O := os) (T := st) rfl (nonLastSingleBlockCommitIdx_succ b)
      (foldCommitCheck K β (Ctx := Ctx) (𝓑 := 𝓑) (nonLastSingleBlockCommitIdx b)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem blockCheck_eq (b : Fin (ℓ / ϑ - 1)) :
    blockCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b =
      (referenceBlock K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b).verify := by
  unfold blockCheck
  rw [blockPrefixRoute_eq K β multiplier (𝓑 := 𝓑) b,
    blockPrefixCheck_eq K β multiplier (𝓑 := 𝓑) b,
    foldCommitCheck_eq K β multiplier (𝓑 := 𝓑) (nonLastSingleBlockCommitIdx b)
      (isCommitmentRound_nonlastBlock (r := r) (𝓡 := R) b)]
  erw [castCheck_eq (S := st) (O := os) (T := st) (B := os)]
  rfl

private def blockRoute (b : Fin (ℓ / ϑ - 1)) :
    Route (os (blockBoundary b.castSucc)) (os (blockBoundary b.succ))
      (pSpecFullNonLastBlock K β (h_ℓ_add_R_rate := h_rate) b) :=
  appendOracleRoute (P := pSpecFoldRelaySequence (L := L) (ϑ - 1))
    (Q := pSpecFoldCommit K β (h_ℓ_add_R_rate := h_rate) (nonLastSingleBlockCommitIdx b))
    (blockPrefixRoute K β (ϑ := ϑ) (h_rate := h_rate) b)
    (castRoute (O := os) (B := os) rfl (nonLastSingleBlockCommitIdx_succ b)
      (foldCommitRoute K β (nonLastSingleBlockCommitIdx b)
        (isCommitmentRound_nonlastBlock (r := r) (𝓡 := R) b)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem blockRoute_eq (b : Fin (ℓ / ϑ - 1)) :
    blockRoute K β (ϑ := ϑ) (h_rate := h_rate) b =
      (referenceBlock K β multiplier (ϑ := ϑ) (h_rate := h_rate)
        (𝓑 := 𝓑) b).simulateOutputQuery := by
  unfold blockRoute
  rw [blockPrefixRoute_eq K β multiplier (𝓑 := 𝓑) b,
    foldCommitRoute_eq K β multiplier (𝓑 := 𝓑) (nonLastSingleBlockCommitIdx b)
      (isCommitmentRound_nonlastBlock (r := r) (𝓡 := R) b)]
  erw [castRoute_eq (S := st) (O := os) (T := st) (B := os)]
  rfl

private abbrev referenceNonLast :=
  nonLastBlocksOracleVerifier K β (h_ℓ_add_R_rate := h_rate)
    (ϑ := ϑ) (𝓑 := 𝓑) (multpoly := multiplier.polynomial)

private def nonLastChecks :=
  seqCheck
    (fun i : Fin (ℓ / ϑ - 1 + 1) => st (blockBoundary i))
    (fun i : Fin (ℓ / ϑ - 1 + 1) => os (blockBoundary i))
    (fun _ _ => inferInstance)
    (P := fun b => pSpecFullNonLastBlock K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) b)
    (fun _ _ => inferInstance)
    (fun b => blockRoute K β (ϑ := ϑ) (h_rate := h_rate) b)
    (fun b => blockCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b)

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem nonLastChecks_eq :
    nonLastChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      (referenceNonLast K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).verify := by
  unfold nonLastChecks
  simp_rw [blockRoute_eq K β multiplier (𝓑 := 𝓑),
    blockCheck_eq K β multiplier (𝓑 := 𝓑)]
  exact seqCheck_eq _ _ _

private def nonLastRoute :=
  seqRoute
    (fun i : Fin (ℓ / ϑ - 1 + 1) => os (blockBoundary i))
    (fun _ _ => inferInstance)
    (P := fun b => pSpecFullNonLastBlock K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) b)
    (fun _ _ => inferInstance)
    (fun b => blockRoute K β (ϑ := ϑ) (h_rate := h_rate) b)

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem nonLastRoute_eq :
    nonLastRoute K β (ϑ := ϑ) (h_rate := h_rate) =
      (referenceNonLast K β multiplier (ϑ := ϑ) (h_rate := h_rate)
        (𝓑 := 𝓑)).simulateOutputQuery := by
  unfold nonLastRoute
  simp_rw [blockRoute_eq K β multiplier (𝓑 := 𝓑)]
  exact seqRoute_eq (fun i : Fin (ℓ / ϑ - 1 + 1) => st (blockBoundary i))
    (fun i : Fin (ℓ / ϑ - 1 + 1) => os (blockBoundary i))
    (fun b => referenceBlock K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) b)

private abbrev lastBlockBoundary (i : Fin (ϑ + 1)) : Fin (ℓ + 1) :=
  ⟨(ℓ / ϑ - 1) * ϑ + i, lastBlockIdx_mul_ϑ_add_x_lt_ℓ_succ _ (hx := Fin.is_le i)⟩

private abbrev lastBlockRound (i : Fin ϑ) : Fin ℓ :=
  ⟨(ℓ / ϑ - 1) * ϑ + i, lastBlockIdx_mul_ϑ_add_fin_lt_ℓ i⟩

private def lastBlockChecks :=
  castCheck (S := st) (O := os) (T := st) lastBlockStartIdx_eq lastBlockEndIdx_eq
    (seqCheck
      (fun i : Fin (ϑ + 1) => st (lastBlockBoundary i))
      (fun i : Fin (ϑ + 1) => os (lastBlockBoundary i))
      (fun _ _ => inferInstance)
      (P := fun _ => pSpecFoldRelay (L := L)) (fun _ _ => inferInstance)
      (fun i => foldRelayRoute K β (lastBlockRound i) (not_isCommitmentRound_lastBlock i))
      (fun i => foldRelayCheck K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate)
        (𝓑 := 𝓑) (lastBlockRound i)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem lastBlockChecks_eq :
    lastBlockChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      (lastBlockOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)
        (multpoly := multiplier.polynomial)).verify := by
  unfold lastBlockChecks
  have h (i : Fin ϑ) := foldRelayCheck_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (lastBlockRound i) (not_isCommitmentRound_lastBlock i)
  have hr (i : Fin ϑ) := foldRelayRoute_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (lastBlockRound i) (not_isCommitmentRound_lastBlock i)
  simp_rw [h, hr]
  rw [seqCheck_eq, castCheck_eq]
  rfl

private def lastBlockRoute :=
  castRoute (O := os) (B := os) lastBlockStartIdx_eq lastBlockEndIdx_eq
    (seqRoute
      (fun i : Fin (ϑ + 1) => os (lastBlockBoundary i))
      (fun _ _ => inferInstance)
      (P := fun _ => pSpecFoldRelay (L := L)) (fun _ _ => inferInstance)
      (fun i => foldRelayRoute K β (lastBlockRound i) (not_isCommitmentRound_lastBlock i)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem lastBlockRoute_eq :
    lastBlockRoute K β (ϑ := ϑ) (h_rate := h_rate) =
      (lastBlockOracleVerifier K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)
        (multpoly := multiplier.polynomial)).simulateOutputQuery := by
  unfold lastBlockRoute
  have h (i : Fin ϑ) := foldRelayRoute_eq K β multiplier (𝓑 := 𝓑)
    (h_rate := h_rate) (ϑ := ϑ) (lastBlockRound i) (not_isCommitmentRound_lastBlock i)
  simp_rw [h]
  rw [seqRoute_eq (fun i : Fin (ϑ + 1) => st (lastBlockBoundary i))
      (fun i : Fin (ϑ + 1) => os (lastBlockBoundary i))
      (fun i => referenceRelay K β multiplier (𝓑 := 𝓑) (lastBlockRound i)
        (not_isCommitmentRound_lastBlock i))]
  erw [castRoute_eq (S := st) (T := st) (O := os) (B := os)]
  rfl

private abbrev referenceFolds := sumcheckFoldOracleVerifier K β (ϑ := ϑ)
  (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (multpoly := multiplier.polynomial)

private def foldChecks :
    Check (st 0) (os 0) (st (Fin.last ℓ)) (pSpecSumcheckFold K β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate)) :=
  castCheck (S := st) (O := os) (T := st) (fin_zero_mul_eq (ϑ := ϑ) _) rfl
    (appendCheck (P := pSpecNonLastBlocks K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
      (Q := pSpecLastBlock (L := L) (ϑ := ϑ))
      (nonLastRoute K β (ϑ := ϑ) (h_rate := h_rate))
      (nonLastChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      (lastBlockChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldChecks_eq :
    foldChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      (referenceFolds K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).verify := by
  unfold foldChecks
  rw [nonLastRoute_eq K β multiplier (𝓑 := 𝓑),
    nonLastChecks_eq K β multiplier (𝓑 := 𝓑),
    lastBlockChecks_eq K β multiplier (𝓑 := 𝓑),
    appendCheck_eq, castCheck_eq]
  rfl

private def foldRoutes :
    Route (os 0) (os (Fin.last ℓ))
      (pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)) :=
  castRoute (O := os) (B := os) (fin_zero_mul_eq (ϑ := ϑ) _) rfl
    (appendOracleRoute (P := pSpecNonLastBlocks K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
      (Q := pSpecLastBlock (L := L) (ϑ := ϑ))
      (nonLastRoute K β (ϑ := ϑ) (h_rate := h_rate))
      (lastBlockRoute K β (ϑ := ϑ) (h_rate := h_rate)))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem foldRoutes_eq :
    foldRoutes K β (ϑ := ϑ) (h_rate := h_rate) =
      (referenceFolds K β multiplier (ϑ := ϑ) (h_rate := h_rate)
        (𝓑 := 𝓑)).simulateOutputQuery := by
  unfold foldRoutes
  rw [nonLastRoute_eq K β multiplier (𝓑 := 𝓑),
    lastBlockRoute_eq K β multiplier (𝓑 := 𝓑),
    appendOracleRoute_eq, castRoute_eq]
  rfl

private def scalarCheck :
    Check (st (Fin.last ℓ)) (os (Fin.last ℓ)) (FinalSumcheckStatementOut (L := L) (ℓ := ℓ))
      (pSpecFinalSumcheckStep (L := L)) :=
  fun stmt _ => do
    let c : L ← query (spec := [(pSpecFinalSumcheckStep (L := L)).Message]ₒ)
      ⟨⟨0, rfl⟩, (by exact ())⟩
    guard (stmt.sumcheck_target = multiplier.evaluate stmt.ctx stmt.challenges * c)
    pure ⟨stmt.sumcheck_target, stmt.challenges, c⟩

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem scalarCheck_eq :
    scalarCheck K β multiplier (ϑ := ϑ) (h_rate := h_rate) =
      (finalSumcheckVerifier K β multiplier (h_ℓ_add_R_rate := h_rate) (ϑ := ϑ)
        (𝓑 := 𝓑)).verify :=
  rfl

private abbrev referenceCore := coreInteractionOracleVerifier K β multiplier
  (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)

private def coreChecks :
    Check (st 0) (os 0) (FinalSumcheckStatementOut (L := L) (ℓ := ℓ))
      (pSpecCoreInteraction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)) :=
  appendCheck (P := pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (Q := pSpecFinalSumcheckStep (L := L))
    (foldRoutes K β (ϑ := ϑ) (h_rate := h_rate))
    (foldChecks K β (Ctx := Ctx) (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (scalarCheck K β multiplier (ϑ := ϑ) (h_rate := h_rate))

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem coreChecks_eq :
    coreChecks K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      (referenceCore K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).verify := by
  unfold coreChecks
  rw [foldRoutes_eq K β multiplier (𝓑 := 𝓑), foldChecks_eq K β multiplier (𝓑 := 𝓑),
    scalarCheck_eq K β multiplier (𝓑 := 𝓑)]
  rfl

private def coreRoute :
    Route (os 0) (os (Fin.last ℓ)) (pSpecCoreInteraction K β (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate)) :=
  appendOracleRoute (P := pSpecSumcheckFold K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (Q := pSpecFinalSumcheckStep (L := L))
    (foldRoutes K β (ϑ := ϑ) (h_rate := h_rate)) passRoute

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] in
private theorem coreRoute_eq :
    coreRoute K β (ϑ := ϑ) (h_rate := h_rate) =
      (referenceCore K β multiplier (ϑ := ϑ) (h_rate := h_rate)
        (𝓑 := 𝓑)).simulateOutputQuery := by
  unfold coreRoute
  rw [foldRoutes_eq K β multiplier (𝓑 := 𝓑)]
  rfl

variable (γ : ℕ)

private def fiberChecks :
    Check (FinalSumcheckStatementOut (L := L) (ℓ := ℓ)) (os (Fin.last ℓ)) Bool
      (pSpecQuery K β γ (h_ℓ_add_R_rate := h_rate)) :=
  fun stmt c => do
    let transcript := FullTranscript.mk1 (pSpec := pSpecQuery K β γ
      (h_ℓ_add_R_rate := h_rate)) (c ⟨0, rfl⟩)
    let logic := QueryPhase.queryPhaseLogicStep K β (ϑ := ϑ) γ (h_ℓ_add_R_rate := h_rate)
    let _ ← logic.verifierCheck stmt transcript
    pure (logic.verifierOut stmt transcript)

omit [SampleableType L] in
private theorem fiberChecks_eq :
    fiberChecks K β γ (ϑ := ϑ) (h_rate := h_rate) =
      _root_.OracleVerifier.verify (Oₛₒ := fun i : Empty => nomatch i)
        (QueryPhase.queryOracleVerifier K β (ϑ := ϑ) γ (h_ℓ_add_R_rate := h_rate)) :=
  rfl

local notation "fullSpec" => fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)

private def fullChecks : Check (st 0) (os 0) Bool fullSpec :=
  appendCheck (P := pSpecCoreInteraction K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
    (Q := pSpecQuery K β γ (h_ℓ_add_R_rate := h_rate))
    (coreRoute K β (ϑ := ϑ) (h_rate := h_rate))
    (coreChecks K β multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (fiberChecks K β γ (ϑ := ϑ) (h_rate := h_rate))

omit [SampleableType L] in
private theorem fullChecks_eq :
    fullChecks K β multiplier γ (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      _root_.OracleVerifier.verify (Oₛₒ := fun i : Empty => nomatch i)
        (FullBinaryBasefold.fullOracleVerifier K β multiplier γ (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)) := by
  unfold fullChecks
  rw [coreRoute_eq K β multiplier (𝓑 := 𝓑), coreChecks_eq K β multiplier (𝓑 := 𝓑),
    fiberChecks_eq K β γ]
  rfl

/-- The oracle verifier checks the sumcheck messages and the sampled fibers on the
interaction's path. It returns a verdict and no output oracles. -/
@[no_expose]
def nativeFullVerifier (γ : ℕ) (multiplier : Multiplier Ctx L ℓ) :
    Interactive.OracleVerifier
      (oracleProtocol (fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)))
      (st 0) Bool (family (os 0))
      (family (fun _ : Empty => Unit) (O := fun i => nomatch i)) where
  verify stmt view := OptionT.mk (simulateQ (decisionImpl view.path)
    ((fullChecks K β multiplier γ (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      stmt (viewChallenges view)).run)
  outputMap _ _ := Interactive.OracleMap.tuple (fun i : Empty => nomatch i)

private theorem emptyOutputMap_eq {A : Interactive.OracleBundle}
    (f g : Interactive.OracleMap A
      (family (fun _ : Empty => Unit) (O := fun i => nomatch i))) : f = g := by
  obtain ⟨f, fi, fl⟩ := f
  obtain ⟨g, gi, gl⟩ := g
  have hd : f = g := by
    funext _ i
    exact i.elim
  have hq : fi = gi := QueryImpl.ext (fun q => q.1.elim)
  subst g gi
  rfl

omit [SampleableType L] in
/-- On the common schedule, the new decision program and output routing agree with the
embedded reference verifier. -/
theorem nativeFullVerifier_eq :
    nativeFullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑) =
      embedOracleVerifier (pSpec := fullSpec) (Oₛₒ := fun i : Empty => nomatch i)
        (FullBinaryBasefold.fullOracleVerifier K β multiplier γ (ϑ := ϑ)
          (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)) := by
  unfold nativeFullVerifier embedOracleVerifier
  rw [fullChecks_eq K β multiplier γ (𝓑 := 𝓑)]
  congr 1
  funext _ _
  exact emptyOutputMap_eq _ _

end Binius.BinaryBasefold.Interaction
