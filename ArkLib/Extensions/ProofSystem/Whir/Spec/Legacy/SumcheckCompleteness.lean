/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

The theorem statements are adapted from NethermindEth/ArkLibFri,
branch Ferinko/newWhir, revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
The proofs are downstream contributions.
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.HonestStates
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Completeness
public import ArkLib.OracleReduction.LiftContext.Purity
public import ArkLib.OracleReduction.Composition.Sequential.OracleCompleteness
public import ArkLib.OracleReduction.LogicStep

/-! # Perfect completeness of the WHIR sumcheck prefix -/

@[expose] public section

namespace Whir.Spec.Completeness

open OracleComp OracleSpec ProtocolSpec MvPolynomial LinearMvExtension ReedSolomon

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

open Sumcheck.Spec
open Sumcheck.Spec.SingleRound

omit [SampleableType F] in
private theorem decode_encode (domain : Domain.SmoothCosetFftDomain log_order F)
    (hd : num_vars ≤ log_order) (g : F⦃≤ 1⦄[X Fin num_vars]) :
    Whir.Spec.OracleStatement.decodeMle domain num_vars (encode domain g) = g := by
  classical
  let D : Fin (2 ^ log_order) ↪ F := domain
  have hmem : encode domain g ∈ ReedSolomon.code D (2 ^ num_vars) :=
    (mem_rs_code_iff_exists_mle D).mpr ⟨g, encode_eq_evalOnPoints _ _⟩
  rw [Whir.Spec.OracleStatement.decodeMle, dite_eq_left hmem]
  have uniq (u : F⦃≤ 1⦄[X Fin num_vars])
      (hu : encode domain g = evalOnPoints D (powAlgHom u.val)) :
      toPolynomial (domain := D) ⟨encode domain g, hmem⟩ = powAlgHom u.val := by
    have hh : (powAlgHom u.val).degree < ↑(2 ^ num_vars : ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((natDegree_powAlgHom_le u.property).trans_lt
          (Nat.sub_one_lt (Nat.two_pow_pos _).ne')))
    have hsize : 2 ^ num_vars ≤ Fintype.card (Fin (2 ^ log_order)) := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hd
    rw [(Subtype.ext hu : (⟨encode domain g, hmem⟩ : ReedSolomon.code D (2 ^ num_vars)) =
      ⟨_, hu ▸ hmem⟩)]
    exact toPolynomial_evalWord_of_degree_lt hh hsize
  apply Subtype.ext
  apply powAlgHom_injOn _ g.property
  · exact (uniq _ (Classical.choose_spec ((mem_rs_code_iff_exists_mle D).mp hmem))).symm.trans
      (uniq g (encode_eq_evalOnPoints _ _))
  · exact Subtype.property _

omit [SampleableType F] in
private noncomputable def roundGuard (oSpec : OracleSpec ι) (m d : ℕ) (i : Fin m) :
    (SingleRound.oracleReduction F m d (booleanDomain F) oSpec i).verifier.toVerifier.GuardedForm :=
  Verifier.GuardedForm.ofEq
    (congrArg Reduction.verifier (SingleRound.oracleReduction_toReduction
      F m d (booleanDomain F) oSpec i)).symm
    (SingleRound.verifierGuardedForm F m d (booleanDomain F) oSpec i)

private theorem scComplete (m d : ℕ) (k : Fin (m + 1)) :
    (sumcheckRounds oSpec F (booleanDomain F) m d k).perfectCompleteness init impl
      (relationRound F m d (booleanDomain F) 0) (relationRound F m d (booleanDomain F) k) :=
  OracleReduction.seqCompose_perfectCompleteness_of_guarded_verifiers
    (fun i : Fin (k.val + 1) ↦ Sumcheck.Spec.StatementRound F m (i.castLE (by omega)))
    (fun _ ↦ Sumcheck.Spec.OracleStatement F m d)
    (fun _ ↦ Unit) init impl
    (fun i ↦ relationRound F m d (booleanDomain F) (i.castLE (by omega)))
    (fun i ↦ SingleRound.oracleReduction F m d (booleanDomain F) oSpec (i.castLE (by omega)))
    (fun i ↦ SingleRound.instOutputIsPureReduction F m d (booleanDomain F) oSpec
      (i.castLE (by omega)))
    (fun i ↦ roundGuard oSpec m d (i.castLE (by omega)))
    (fun i s ↦ SingleRound.oracleReduction_perfectCompleteness
      (D := booleanDomain F) (deg := d) (impl := impl) (init := pure s)
      (i.castLE (by omega) : Fin m))

omit [SampleableType F] [DecidableEq F] in
private def pinned {m d : ℕ} (P : F⦃≤ d⦄[X Fin m]) (k : Fin (m + 1)) :=
  relationRound F m d (booleanDomain F) k ∩ {x | x.1.2 = fun _ ↦ P}

-- Preserve the original polynomial using the verifier's materialized output.
-- The support decomposition follows Sumcheck.Spec.PinnedCompleteness.
private theorem scPinned {m d : ℕ} (P : F⦃≤ d⦄[X Fin m]) (k : Fin (m + 1)) :
    (sumcheckRounds oSpec F (booleanDomain F) m d k).perfectCompleteness init impl
      (pinned P 0) (pinned P k) := by
  intro stmt wit h
  refine le_trans (scComplete (F := F) init impl m d k stmt wit h.1)
    (prEvent_mono_of_support _ _ _ ?_)
  rintro ⟨⟨tr, prv⟩, v⟩ hs ⟨hrel, he⟩
  refine ⟨⟨hrel, ?_⟩, he⟩
  rw [OptionT.mem_support_iff] at hs
  simp only [OptionT.run_mk, support_bind, Set.mem_iUnion, exists_prop] at hs
  obtain ⟨s, _, hs⟩ := hs
  have hy := support_simulateQ_run'_subset _ _ s hs
  rw [Reduction.run_run_eq_bind, mem_support_bind_iff] at hy
  obtain ⟨pr, _, hrest⟩ := hy
  rw [mem_support_bind_iff] at hrest
  obtain ⟨vOpt, hv, hout⟩ := hrest
  cases vOpt with
  | none => simp at hout
  | some v' =>
    simp only [Option.map_some, support_pure, Set.mem_singleton_iff,
      Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    let R := sumcheckRounds oSpec F (booleanDomain F) m d k
    have hverify : some v ∈ support (R.verifier.toVerifier.run stmt tr).run := by
      simp only [OracleComp.support_liftComp] at hv
      exact hv
    simp only [Verifier.run, OracleVerifier.toVerifier, OptionT.run_mk, support_map,
      Set.mem_image] at hverify
    obtain ⟨(_ | y), _, hy⟩ := hverify
    · simp at hy
    simp only [Option.map_some, Option.some.injEq] at hy
    have hv' := congrArg Prod.snd hy
    have hpass : R.verifier.materializeOutput tr.challenges stmt.2 tr.messages = stmt.2 :=
      OracleVerifier.seqCompose_materializeOutput
        (fun i : Fin (k.val + 1) ↦ Sumcheck.Spec.StatementRound F m (i.castLE (by omega)))
        (Sumcheck.Spec.OracleStatement F m d)
        (fun i ↦ (SingleRound.oracleReduction F m d (booleanDomain F) oSpec
          (i.castLE (by omega))).verifier)
        (fun i c o msgs ↦ by rw [SingleRound.oracleReduction_verifier_eq_verifier]; rfl)
        tr.challenges stmt.2 tr.messages
    exact hv'.symm.trans (hpass.trans h.2)

/-- Perfect completeness of the sumcheck step. -/
theorem sumcheckReduction_perfectCompleteness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order) :
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).perfectCompleteness
      init impl (relationPre domain num_vars) (relationMid domain num_vars k) := by
  rintro ⟨stmt, os⟩ w hi
  let P := Witness.composePolynomials w.f_hat stmt.weightPolynomial
  let outer := {x | x = ((stmt, os), w)}
  suffices hg : (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX)
      k).perfectCompleteness init impl outer (relationMid domain num_vars k) from
    hg _ _ rfl
  have he : Whir.Spec.OracleStatement.codewordWord domain (os .CodeWord) =
      encode domain w.f_hat := hi.1
  refine OracleReduction.liftContext_perfectCompleteness
    (R := sumcheckRounds oSpec F (booleanDomain F) num_vars (degZ + degX) k)
    (lens := OracleContext.sumcheckLens (degZ := degZ) (degX := degX) domain num_vars k)
    (output := output oSpec domain num_vars k)
    (lensComplete := ?_) (scPinned init impl P k)
  constructor
  · rintro ⟨s, o⟩ u huv
    obtain ⟨hs, rfl⟩ := Prod.mk.inj (show ((s, o), u) = ((stmt, os), w) from huv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    change (((⟨s.target, !v[]⟩ : Sumcheck.Spec.StatementRound F num_vars 0),
      fun _ ↦ Whir.Spec.OracleStatement.sumcheckPolynomial domain s
        (Whir.Spec.OracleStatement.codewordWord domain (o .CodeWord))), ()) ∈ pinned P 0
    rw [Whir.Spec.OracleStatement.sumcheckPolynomial, he, decode_encode domain h_domain]
    have h0 := ((isHonest_iff_sumcheck domain 0 s Fin.elim0 _ u).mp hi).2
    have hnil : (!v[] : Fin 0 → F) = Fin.elim0 := Subsingleton.elim _ _
    rw [hnil]
    exact ⟨h0, rfl⟩
  · rintro ⟨s, o⟩ u ⟨q, os'⟩ ⟨⟩ _ huv ⟨hrel, hpin⟩
    obtain ⟨hs, rfl⟩ := Prod.mk.inj (show ((s, o), u) = ((stmt, os), w) from huv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    change os' = fun _ ↦ P at hpin
    subst os'
    have ht := (isHonest_iff_sumcheck domain k {s with target := q.target} q.challenges
      (Whir.Spec.OracleStatement.codewordWord domain (o .CodeWord)) u).mpr ⟨he, hrel⟩
    exact ht

end Whir.Spec.Completeness
