/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.InterleavedCode
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import ArkLib.Data.CodingTheory.ListDecodability
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # List overflow via errors of common syndrome

An interleaved list around a common centre gives a tuple of sparse errors whose
rows agree modulo the code. Conversely one error can serve as the centre.
-/

namespace ProximityGap.SyndromeDepth

open Code Finset

variable {K I : Type} [Field K] [Finite K] [Fintype I]

/-- An oversized list is equivalent to distinct errors with common row syndromes.
The supports can be padded to exactly the prescribed radius. -/
theorem lambda_exceeds_iff_errors (C : Submodule K (I → K)) (m B e : ℕ)
    (hn : 0 < Fintype.card I) (he : e ≤ Fintype.card I) :
    (B : ℕ∞) < Lambda (interleavedCodeSet (κ := Fin m) (C : Set (I → K)))
      (1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I) ↔
    ∃ (S : Fin (B + 1) → Finset I) (x : Fin (B + 1) → Fin m → I → K),
      (∀ i, (S i).card = e) ∧ (∀ i j a, a ∉ S i → x i j a = 0) ∧
      (∀ i i' j, C.mkQ (x i j) = C.mkQ (x i' j)) ∧ Function.Injective x := by
  classical
  let _ := Fintype.ofFinite K
  let D : Set (I → Fin m → K) := interleavedCodeSet (κ := Fin m) (C : Set (I → K))
  let r := 1 - ((Fintype.card I - e : ℕ) : ℝ) / Fintype.card I
  have crowded : (B : ℕ∞) < Lambda D r ↔
      ∃ y, Nonempty (Fin (B + 1) ↪ closeCodewordsRel D y r) := by
    rw [← not_le, Lambda_le_iff_forall_ncard_le]
    simp only [Set.toFinite, true_and, not_forall, not_le,
      Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
      Set.fintypeCard_eq_ncard, Nat.succ_le_iff]
  rw [crowded]
  constructor
  · rintro ⟨y, ⟨l⟩⟩
    let w := fun i => (l i).val
    have hw (i) := mem_closeCodewordsRel_iff.mp (l i).property
    have hsize (i) : Fintype.card I - e ≤ (univ.filter fun a => w i a = y a).card := by
      have h := (relHammingDist_le_one_sub_div_iff hn).mp (hw i).2
      exact_mod_cast h
    choose T hsub hcard using fun i => Finset.exists_subset_card_eq (hsize i)
    let x (i : Fin (B + 1)) (j : Fin m) := (fun a => y a j) - (fun a => w i a j)
    refine ⟨fun i => (T i)ᶜ, x, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [card_compl, hcard, Nat.sub_sub_self he]
    · intro i j a ha
      have ha' : a ∈ T i := by simpa using ha
      exact sub_eq_zero.mpr (congrFun (mem_filter.mp (hsub i ha')).2.symm j)
    · intro i i' j
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      dsimp [x]
      rw [sub_sub_sub_cancel_left]
      exact C.sub_mem ((hw i').1 j) ((hw i).1 j)
    · intro i i' h
      apply l.injective
      apply Subtype.ext
      funext a j
      exact congrFun (sub_right_injective (congrFun h j)) a
  · rintro ⟨S, x, hcard, hzero, hsyn, hinj⟩
    let y (a : I) (j : Fin m) := x 0 j a
    let w (i : Fin (B + 1)) (a : I) (j : Fin m) := y a j - x i j a
    have hmem (i) : w i ∈ closeCodewordsRel D y r := by
      apply mem_closeCodewordsRel_iff.mpr
      refine ⟨fun j => ?_, (relHammingDist_le_one_sub_div_iff hn).mpr ?_⟩
      · exact (Submodule.Quotient.eq C).mp (hsyn 0 i j)
      · have hle : Fintype.card I - e ≤ (univ.filter fun a => w i a = y a).card := by
          rw [← hcard i, ← card_compl]
          refine Finset.card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _, ?_⟩
          funext j
          exact sub_eq_self.mpr (hzero i j a (mem_compl.mp ha))
        exact_mod_cast hle
    refine ⟨y, ⟨⟨fun i => ⟨w i, hmem i⟩, fun {i i'} h => hinj ?_⟩⟩⟩
    funext j a
    exact sub_right_injective (congrFun (congrFun (congrArg Subtype.val h) a) j)

#print axioms lambda_exceeds_iff_errors

end ProximityGap.SyndromeDepth
