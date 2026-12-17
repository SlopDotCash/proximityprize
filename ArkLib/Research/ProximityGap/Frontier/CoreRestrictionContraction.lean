/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Averaging missing basis coordinates after conditioning on a core

The finite counting and basis-completion theorems give an average rank-defect
contraction. The coordinate-dual application to MDS receiver spaces and the
probabilistic production assembly are written in `core-restriction-contraction.md`.
-/
set_option autoImplicit false
namespace ProximityGap.CoreRestrictionContraction
open Finset
variable {α : Type*} [DecidableEq α]

/-- Count all omitted basis coordinates among fixed-size extensions of a core. -/
theorem sum_missing (U K B : Finset α) (t : ℕ)
    (hKU : K ⊆ U) (hBU : B ⊆ U) (hBK : Disjoint B K) (hkt : K.card ≤ t) :
    (∑ T ∈ (U.powersetCard t).filter (K ⊆ ·), (B \ T).card) =
      B.card * (U.card - K.card - 1).choose (t-K.card) := by
  have hpoint (b : α) (hb : b ∈ B) :
      ((U.powersetCard t).filter fun T => K ⊆ T ∧ b ∉ T).card =
        (U.card-K.card-1).choose (t-K.card) := by
    have hbU := hBU hb
    have hbK : b ∉ K := fun h => (disjoint_left.mp hBK) hb h
    have hKe : K ⊆ U.erase b := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => hbK (h ▸ hx), hKU hx⟩
    have he : (U.powersetCard t).filter (fun T => K ⊆ T ∧ b ∉ T) =
        ((U.erase b).powersetCard t).filter (K ⊆ ·) := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨hTU, hT⟩, hKT, hbT⟩
        exact ⟨⟨fun x hx => mem_erase.mpr ⟨fun h => hbT (h ▸ hx), hTU hx⟩, hT⟩, hKT⟩
      · rintro ⟨⟨hTe, hT⟩, hKT⟩
        exact ⟨⟨hTe.trans (erase_subset _ _), hT⟩, hKT,
          fun hbT => (mem_erase.mp (hTe hbT)).1 rfl⟩
    rw [he, card_filter_powersetCard_subset K (U.erase b) t hKe hkt,
      card_erase_of_mem hbU]
    congr 1
    omega
  calc
    _ = ∑ T ∈ (U.powersetCard t).filter (K ⊆ ·),
        ∑ b ∈ B, if b ∉ T then 1 else 0 := by
      apply sum_congr rfl
      intro T _
      rw [sum_boole]
      congr 1
      ext b
      simp
    _ = ∑ b ∈ B, ∑ T ∈ (U.powersetCard t).filter (K ⊆ ·),
        if b ∉ T then 1 else 0 := sum_comm
    _ = ∑ _b ∈ B, (U.card-K.card-1).choose (t-K.card) := by
      apply sum_congr rfl
      intro b hb
      rw [sum_boole, filter_filter]
      exact hpoint b hb
    _ = _ := by simp

/-- Double-count core/extension pairs for an arbitrary natural-valued statistic. -/
theorem sum_over_cores (U : Finset α) (k t : ℕ) (f : Finset α → ℕ) :
    (∑ K ∈ U.powersetCard k,
      ∑ T ∈ (U.powersetCard t).filter (K ⊆ ·), f T) =
        t.choose k * ∑ T ∈ U.powersetCard t, f T := by
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ T ∈ U.powersetCard t, t.choose k * f T := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hTU, hTc⟩ := mem_powersetCard.mp hT
      have he : (U.powersetCard k).filter (· ⊆ T) = T.powersetCard k := by
        ext K
        simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hK⟩, hKT⟩
          exact ⟨hKT, hK⟩
        · rintro ⟨hKT, hK⟩
          exact ⟨⟨hKT.trans hTU, hK⟩, hKT⟩
      rw [← sum_filter, sum_const, he, card_powersetCard, hTc]
      simp
    _ = _ := (mul_sum _ _ _).symm

/-- The core-completion bound, before clearing the binomial normalization. -/
theorem core_completion_sum (U : Finset α) (k t d : ℕ)
    (defect : Finset α → ℕ) (hkt : k ≤ t)
    (hcomplete : ∀ K ∈ U.powersetCard k, ∃ B : Finset α,
      B ⊆ U ∧ Disjoint B K ∧ B.card = d ∧
      ∀ T ∈ U.powersetCard t, K ⊆ T → defect T ≤ (B \ T).card) :
    t.choose k * (∑ T ∈ U.powersetCard t, defect T) ≤
      U.card.choose k * (d * (U.card-k-1).choose (t-k)) := by
  rw [← sum_over_cores]
  calc
    _ ≤ ∑ _K ∈ U.powersetCard k, d * (U.card-k-1).choose (t-k) := by
      apply sum_le_sum
      intro K hK
      obtain ⟨hKU,hKc⟩ := mem_powersetCard.mp hK
      obtain ⟨B,hBU,hBK,hBc,hbound⟩ := hcomplete K hK
      calc
        _ ≤ ∑ T ∈ (U.powersetCard t).filter (K ⊆ ·), (B \ T).card := by
          apply sum_le_sum
          intro T hT
          exact hbound T (mem_filter.mp hT).1 (mem_filter.mp hT).2
        _ = _ := by rw [sum_missing U K B t hKU hBU hBK (hKc ▸ hkt), hBc, hKc]
    _ = _ := by simp

/-- Exact contraction after averaging uniformly over all t-site supports. -/
theorem core_completion_contraction (U : Finset α) (k t d : ℕ)
    (defect : Finset α → ℕ) (hkt : k ≤ t) (htn : t ≤ U.card) (hkn : k < U.card)
    (hcomplete : ∀ K ∈ U.powersetCard k, ∃ B : Finset α,
      B ⊆ U ∧ Disjoint B K ∧ B.card = d ∧
      ∀ T ∈ U.powersetCard t, K ⊆ T → defect T ≤ (B \ T).card) :
    (U.card-k) * (∑ T ∈ U.powersetCard t, defect T) ≤
      U.card.choose t * ((U.card-t)*d) := by
  have h := Nat.mul_le_mul_left (U.card-k)
    (core_completion_sum U k t d defect hkt hcomplete)
  have hc : (U.card-k-1).choose (t-k) * (U.card-k) =
      (U.card-k).choose (t-k) * (U.card-t) := by
    have hx := Nat.choose_mul_succ_eq (U.card-k-1) (t-k)
    simpa only [show U.card-k-1+1 = U.card-k by omega,
      show U.card-k-(t-k) = U.card-t by omega] using hx
  have hh : U.card.choose t * t.choose k =
      U.card.choose k * (U.card-k).choose (t-k) := Nat.choose_mul hkt
  have hr : (U.card-k) * (U.card.choose k *
      (d * (U.card-k-1).choose (t-k))) =
      t.choose k * (U.card.choose t * ((U.card-t)*d)) := by
    calc
      _ = (U.card.choose k * ((U.card-k-1).choose (t-k) * (U.card-k))) * d := by ring
      _ = _ := by rw [hc, ← mul_assoc, ← hh]; ring
  rw [hr] at h
  have hp := Nat.choose_pos hkt
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_left_comm] using h) hp

/-- Iterated conditional-average bounds yield exponential defect decay. -/
theorem defect_decay (E : ℕ → ℚ) (c d : ℚ) (hc : 0 ≤ c)
    (h₀ : E 0 ≤ d) (hstep : ∀ m, E (m + 1) ≤ c * E m) (m : ℕ) :
    E m ≤ c^m*d := by
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    calc
      E (m+1) ≤ c*E m := hstep m
      _ ≤ c*(c^m*d) := mul_le_mul_of_nonneg_left ih hc
      _ = c^(m+1)*d := by rw [pow_succ]; ring

section LinearAlgebra
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype α]

omit [DecidableEq α] [FiniteDimensional F V] [Fintype α] in
/-- The rank of an independently indexed finite family is its index count. -/
theorem finrank_span_image (v : α → V) (J : Finset α)
    (hj : LinearIndepOn F v (J : Set α)) :
    Module.finrank F (Submodule.span F (v '' (J : Set α))) = J.card := by
  rw [Set.image_eq_range]
  simpa using finrank_span_eq_card hj

/-- Independent core coordinates extend to a basis selected from the same
finite coordinate family. Every observation extending the core misses at most
the omitted added basis coordinates. -/
theorem linear_core_completion (v : α → V) (U K : Finset α) (d : ℕ)
    (hKU : K ⊆ U) (hK : LinearIndepOn F v (K : Set α))
    (hspan : Submodule.span F (v '' (U : Set α)) = ⊤)
    (hdim : Module.finrank F V = K.card + d) :
    ∃ B : Finset α, B ⊆ U ∧ Disjoint B K ∧ B.card = d ∧
      ∀ T : Finset α, K ⊆ T →
        Module.finrank F V - Module.finrank F (Submodule.span F (v '' (T : Set α)))
          ≤ (B \ T).card := by
  classical
  let S := hK.extend (show (K : Set α) ⊆ U from hKU)
  let J := S.toFinset
  have hJS : (J : Set α) = S := by simp [J]
  have hKJ : K ⊆ J := by
    intro x hx
    have hxS : x ∈ S := hK.subset_extend (show (K : Set α) ⊆ U from hKU) hx
    simpa only [← hJS, Finset.mem_coe] using hxS
  have hJU : J ⊆ U := by
    intro x hx
    have hxS : x ∈ S := by simpa only [← hJS, Finset.mem_coe] using hx
    exact hK.extend_subset (show (K : Set α) ⊆ U from hKU) hxS
  have hJi : LinearIndepOn F v (J : Set α) := by
    rw [hJS]
    exact hK.linearIndepOn_extend _
  have hJspan : Submodule.span F (v '' (J : Set α)) = ⊤ := by
    rw [hJS, hK.span_image_extend_eq_span_image, hspan]
  have hJcard : J.card = Module.finrank F V := by
    have h := finrank_span_image v J hJi
    rw [hJspan, finrank_top] at h
    exact h.symm
  refine ⟨J \ K, (sdiff_subset).trans hJU,
    disjoint_left.mpr (fun _ hx hk => (mem_sdiff.mp hx).2 hk), ?_, ?_⟩
  · rw [card_sdiff_of_subset hKJ, hJcard, hdim]
    omega
  · intro T hKT
    have hi : LinearIndepOn F v ((J ∩ T : Finset α) : Set α) :=
      hJi.mono (by intro x hx; exact (mem_inter.mp hx).1)
    have hr : (J ∩ T).card ≤
        Module.finrank F (Submodule.span F (v '' (T : Set α))) := by
      rw [← finrank_span_image v (J ∩ T) hi]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      exact Set.image_mono (by intro x hx; exact (mem_inter.mp hx).2)
    have he : (J \ K) \ T = J \ T := by
      ext x
      simp only [mem_sdiff]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, fun hx => h.2 (hKT hx)⟩, h.2⟩
    rw [he, card_sdiff, inter_comm T J, ← hJcard]
    exact Nat.sub_le_sub_left hr _

/-- A spanning finite vector family with every k-core independent has the
claimed average rank-defect contraction, with no completion witness assumed. -/
theorem spanning_family_contraction (v : α → V) (U : Finset α) (k t d : ℕ)
    (hkt : k ≤ t) (htn : t ≤ U.card) (hkn : k < U.card)
    (hspan : Submodule.span F (v '' (U : Set α)) = ⊤)
    (hdim : Module.finrank F V = k + d)
    (hcores : ∀ K ∈ U.powersetCard k, LinearIndepOn F v (K : Set α)) :
    (U.card-k) * (∑ T ∈ U.powersetCard t,
      (Module.finrank F V - Module.finrank F (Submodule.span F (v '' (T : Set α)))))
      ≤ U.card.choose t * ((U.card-t)*d) := by
  apply core_completion_contraction U k t d _ hkt htn hkn
  intro K hK
  obtain ⟨hKU,hKc⟩ := mem_powersetCard.mp hK
  obtain ⟨B,hBU,hBK,hBc,hbound⟩ := linear_core_completion v U K d hKU
    (hcores K hK) hspan (hKc.symm ▸ hdim)
  exact ⟨B,hBU,hBK,hBc,fun T _ hKT => hbound T hKT⟩
end LinearAlgebra

/-- The four lowest crop sizes all have contraction at most 83/96. -/
theorem production_contractions :
    (1073741824-706740225 : ℚ)/(1073741824-536870912) ≤ 83/96 ∧
    (1073741824-471859201 : ℚ)/(1073741824-268435456) ≤ 83/96 ∧
    (1073741824-304087041 : ℚ)/(1073741824-134217728) ≤ 83/96 ∧
    (1073741824-203423745 : ℚ)/(1073741824-67108864) ≤ 83/96 ∧
    (83/96 : ℚ)^5 < 1/2 ∧ (30+256+30+2+30+61 : ℕ) = 409 ∧
    (2048 : ℕ) = 5*409+3 := by norm_num

#print axioms sum_missing
#print axioms sum_over_cores
#print axioms core_completion_sum
#print axioms core_completion_contraction
#print axioms defect_decay
#print axioms finrank_span_image
#print axioms linear_core_completion
#print axioms spanning_family_contraction
#print axioms production_contractions
end ProximityGap.CoreRestrictionContraction
