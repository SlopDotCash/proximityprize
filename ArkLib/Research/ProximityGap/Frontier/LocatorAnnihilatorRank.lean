/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorAnnihilator
import ArkLib.Research.ProximityGap.RankReview

/-!
# Compatibility with the simultaneous-support operational test

The support predicate used in the annihilator proof works with any generating
basis of the Reed–Solomon submodule. A common pair of words is essential.
-/
noncomputable section
open Code Finset Module ProximityPrize.RankReview
open ProximityGap.ProjectiveQuotientSupport ProximityGap.SimultaneousSupportRank
namespace ProximityGap.LocatorAnnihilator

variable {K I D : Type} [Field K] [Finite K] [Nonempty I] [Fintype D]

/-- Evaluation of a generating basis in an arbitrary coordinate system. -/
def generator {C : Submodule K (I → K)} (b : Basis D K C) (i : I) (d : D) : K :=
  (b d : I → K) i

private theorem fits_iff [Finite I] {C : Submodule K (I → K)} (b : Basis D K C)
    (s : Finset I) (w : I → K) :
    fits (generator b) s w ↔ w ∈ restrictedCode C s := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite K
  rw [show w ∈ restrictedCode C s ↔ ∃ c ∈ C, ∀ i ∈ s, c i = w i from
    quotient_mk_mem_quotientSupportSubmodule_iff C s w]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(b.equivFun.symm t).val, (b.equivFun.symm t).property, fun i hi => ?_⟩
    rw [← ht i hi, b.equivFun_symm_apply]
    simp [generator, mul_comm]
  · rintro ⟨c, hc, he⟩
    refine ⟨b.equivFun ⟨c,hc⟩, fun i hi => ?_⟩
    have h := congrArg (fun y : C => (y : I → K) i) (b.sum_equivFun ⟨c,hc⟩)
    rw [← he i hi]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, generator, mul_comm] using h

/-- There is a simultaneous rank failure iff one pair has enough nonjoint
labels. This identifies the set used by the squarefree annihilator theorem. -/
theorem rank_iff [Fintype I] (x : I ↪ K) (k B : ℕ) (e : Fin (Fintype.card I + 1))
    (b : Basis D K (ReedSolomon.code x k)) :
    mcaFails x k B e ↔ ∃ (u v : I → K) (T : Finset K), T.card = B + 1 ∧
      ∀ a ∈ T, bad (generator b) u v (Fintype.card I - e.val) a := by
  classical
  let _ := Fintype.ofFinite K
  let C := ReedSolomon.code x k
  constructor
  · rintro ⟨T,hT,S,hsize,hlt⟩
    let W := space C T S
    let J (a : T) := (jointSpace C (S a)).comap W.subtype
    have hne (a : T) : J a ≠ ⊤ := by
      intro ha
      have h := hlt a
      have he : space C T S ≤ jointSpace C (S a) := Submodule.comap_subtype_eq_top.mp ha
      rw [inf_eq_left.mpr he] at h
      exact lt_irrefl _ h
    have hcard : (univ : Finset T).card ≤ Nat.card K := by
      simpa only [card_univ, Fintype.card_coe, Nat.card_eq_fintype_card] using T.card_le_univ
    obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_card_le
      (univ : Finset T) J (fun a _ => hne a) hcard
    refine ⟨w.val.1, w.val.2, T, hT, ?_⟩
    intro a ha
    let g : T := ⟨a, ha⟩
    have hf : w.val.1 + a • w.val.2 ∈ restrictedCode C (S g) :=
      (Submodule.mem_iInf _).mp w.property g
    refine ⟨S g, hsize g, (fits_iff b _ _).mpr ?_, ?_⟩
    · simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, mul_comm a] using hf
    · intro hv
      have hv' := (fits_iff b _ _).mp hv
      have hu := (restrictedCode C (S g)).sub_mem hf
        ((restrictedCode C (S g)).smul_mem a hv')
      rw [add_sub_cancel_right] at hu
      exact hw g (mem_univ g) ⟨hu, hv'⟩
  · rintro ⟨u,v,T,hT,hbad⟩
    choose S hsize hf hn using fun a : T => hbad a.val a.property
    refine ⟨T,hT,S,hsize,?_⟩
    have hw : (u,v) ∈ space C T S := by
      apply (Submodule.mem_iInf _).mpr
      intro a
      change u + a.val • v ∈ restrictedCode C (S a)
      simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, mul_comm a.val] using
        (fits_iff b _ _).mp (hf a)
    intro a
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hj := inf_eq_left.mp he hw
    exact hn a ((fits_iff b _ _).mpr hj.2)

#print axioms ProximityGap.LocatorAnnihilator.rank_iff
end ProximityGap.LocatorAnnihilator
