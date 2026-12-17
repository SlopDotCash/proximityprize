/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
public import ArkLib.OracleReduction.Composition.Sequential.GuardedNary
public import ArkLib.OracleReduction.LiftContext.Purity
public import ArkLib.OracleReduction.Security.Implications

/-!
# Composition of WHIR verifier soundness

The canonical guarded composition results apply to ordinary round soundness by
using unit witnesses. When lifting sumcheck, its language can depend on the
original WHIR input, including the received word.
-/

@[expose]
public section

namespace Whir.Spec.Soundness

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  {init : ProbComp σ} {impl : QueryImpl oSpec (StateT σ ProbComp)}

/-- Compose two verifiers, allowing the first to reject deterministically. -/
theorem append_guarded {A B C : Type} {m n : ℕ}
    {P : ProtocolSpec m} {Q : ProtocolSpec n}
    [∀ i, SampleableType (P.Challenge i)] [∀ i, SampleableType (Q.Challenge i)]
    {X : Set A} {Y : Set B} {Z : Set C}
    {ε : P.ChallengeIdx → ℝ≥0} {η : Q.ChallengeIdx → ℝ≥0}
    {V : Verifier oSpec A B P} {W : Verifier oSpec B C Q}
    (G : V.GuardedForm)
    (hV : V.rbrSoundness init impl X Y ε)
    (hW : W.rbrSoundness init impl Y Z η) :
    (V.append W).rbrSoundness init impl X Z (Sum.elim ε η ∘ ChallengeIdx.sumEquiv.symm) :=
  (Verifier.rbrSoundness_iff_rbrKnowledgeSoundness_unit init impl).mpr
    (Verifier.append_rbrKnowledgeSoundness_of_guarded_first V W G
      ((Verifier.rbrSoundness_iff_rbrKnowledgeSoundness_unit init impl).mp hV)
      ((Verifier.rbrSoundness_iff_rbrKnowledgeSoundness_unit init impl).mp hW))

/-- Iterate ordinary guarded round soundness, retaining the error of each challenge. -/
theorem chain_guarded {m : ℕ} (A : Fin (m + 1) → Type)
    {n : Fin m → ℕ} {P : ∀ i, ProtocolSpec (n i)}
    [∀ i j, SampleableType ((P i).Challenge j)]
    (X : ∀ i, Set (A i))
    (V : ∀ i, Verifier oSpec (A i.castSucc) (A i.succ) (P i))
    (G : ∀ i, (V i).GuardedForm)
    (ε : ∀ i, (P i).ChallengeIdx → ℝ≥0)
    (h : ∀ i, (V i).rbrSoundness init impl (X i.castSucc) (X i.succ) (ε i)) :
    (Verifier.seqCompose A V).rbrSoundness init impl (X 0) (X (Fin.last m))
      (fun c => let ij := seqComposeChallengeIdxToSigma c; ε ij.1 ij.2) :=
  (Verifier.rbrSoundness_iff_rbrKnowledgeSoundness_unit init impl).mpr
    (Verifier.seqCompose_rbrKnowledgeSoundness_of_guarded A (fun _ => Unit)
      (fun i => X i ×ˢ Set.univ) V G ε
      (fun i => (Verifier.rbrSoundness_iff_rbrKnowledgeSoundness_unit init impl).mp (h i)))

/-- Lift a verifier using a separate pair of inner languages for each outer input.
The outer verifier receives the same statement throughout the transcript. -/
theorem lift_indexed {A B C D : Type} {n : ℕ} {P : ProtocolSpec n}
    [∀ i, SampleableType (P.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0}
    {X : Set A} {Y : Set B}
    (L : Statement.Lens A B C D) (V : Verifier oSpec C D P)
    (U : A → Set C) (W : A → Set D)
    (hp : ∀ x, L.proj x ∈ U x → x ∈ X)
    (hl : ∀ x y, L.lift x y ∈ Y → y ∈ W x)
    (h : ∀ x, V.rbrSoundness init impl (U x) (W x) ε) :
    (V.liftContext L).rbrSoundness init impl X Y ε := by
  choose S hS using h
  let T : (V.liftContext L).StateFunction init impl X Y := {
    toFun := fun m x tr => S x m (L.proj x) tr
    toFun_empty := fun x hx => hp x ((S x).toFun_empty _ hx)
    toFun_next := fun i hd x => (S x).toFun_next i hd _
    toFun_full := by
      intro x tr hn
      have hh := (S x).toFun_full (L.proj x) tr hn
      have hmap : ((V.liftContext L).run x tr : OracleComp oSpec (Option B)) =
          Option.map (L.lift x) <$>
            (V.run (L.proj x) tr : OracleComp oSpec (Option D)) := OptionT.run_map ..
      rw [OptionT.prEvent_mk_eq_zero_iff] at hh ⊢
      rw [hmap]
      simp only [Fin.val_last, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
        MonadAttach.support_bind, MonadAttach.mem_support, MonadAttach.support_map,
        Set.mem_iUnion, Set.mem_image, Option.map_eq_some_iff, Prod.exists,
        exists_and_right, existsAndEq, true_and, exists_prop, forall_exists_index, and_imp] at hh ⊢
      intro oy s0 hs0 y s hy heq
      subst oy
      exact fun hout => hh y s0 hs0 s hy True.intro (hl x y hout)
  }
  exact ⟨T, fun x hx => hS x _ (mt (hp x) hx)⟩

end Whir.Spec.Soundness

end
