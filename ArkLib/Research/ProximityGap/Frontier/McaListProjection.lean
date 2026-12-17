/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Extensions.Data.CodingTheory.ProximityGap.Errors
import ArkLib.Data.CodingTheory.ListDecodability.SymbolMap
import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# Projecting an entire interleaved list using mutual correlated agreement

For a linear code of distance at least `D`, suppose the MCA error at `L` errors
is strictly less than one. Whenever `E < D` and `2 * E ≤ D + L`, each interleaved
ball of radius `E` admits a single row projection that separates its entire list.
In particular the maximum list sizes coincide, with no condition on the size
of the list or the number of rows.

If a fold identified two different codeword pairs, their agreement sets would
give a folded match on the union. The intersection misses at least `D` sites,
so the union misses at most `L`. A joint explanation there would agree with
each pair outside at most `E` sites, forcing both pairs to equal it.
-/

namespace ProximityGap.McaListProjection

open Code Finset
open scoped NNReal ENNReal

variable {ι F κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Field F] [Fintype F] [DecidableEq F] [Fintype κ]
  {C : Submodule F (ι → F)} {D E L : ℕ}

omit [Nonempty ι] [Field F] [Fintype F] in
private theorem missed_bound {x y : ι → F} {s : Finset ι}
    (h : ∀ i ∈ s, x i = y i) :
    hammingDist x y + s.card ≤ Fintype.card ι := by
  have hu : hammingDist x y ≤ (univ \ s).card := by
    apply card_le_card
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun his => (mem_filter.mp hi).2 (h i his)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hu
  have := card_le_univ s
  omega

omit [Fintype F] in
/-- Every scalar outside the MCA bad set separates all pairs admitting
at most `E` joint errors at this centre. -/
theorem fold_separates
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y)
    (hE : E < D) (hL : 2 * E ≤ D + L)
    {u v : ι → F} {γ : F}
    (hgood : ¬ mcaEvent (C : Set (ι → F)) (L / (Fintype.card ι : ℝ≥0)) u v γ)
    {a b c d : ι → F} (ha : a ∈ C) (hb : b ∈ C) (hd : d ∈ C)
    {s t : Finset ι}
    (hs : Fintype.card ι ≤ s.card + E) (ht : Fintype.card ι ≤ t.card + E)
    (hx : ∀ i ∈ s, a i = u i ∧ b i = v i)
    (hy : ∀ i ∈ t, c i = u i ∧ d i = v i)
    (heq : a + γ • b = c + γ • d) : a = c ∧ b = d := by
  suffices h : b = d by
    subst d
    exact ⟨add_right_cancel heq, rfl⟩
  by_contra hne
  have hi := missed_bound (s := s ∩ t) (x := b) (y := d) (fun i im =>
    (hx i (mem_inter.mp im).1).2.trans (hy i (mem_inter.mp im).2).2.symm)
  have hdif := hD b hb d hd hne
  have hu : Fintype.card ι ≤ (s ∪ t).card + L := by
    have := card_union_add_card_inter s t
    omega
  apply hgood
  refine ⟨s ∪ t, ?_, ⟨a + γ • b, C.add_mem ha (C.smul_mem γ hb), ?_⟩, ?_⟩
  · have hn : (Fintype.card ι : ℝ≥0) ≠ 0 := by positivity
    rw [tsub_mul, one_mul, div_mul_cancel₀ _ hn, ge_iff_le, tsub_le_iff_right]
    exact_mod_cast hu
  · intro i him
    rcases mem_union.mp him with his | hit
    · rw [Pi.add_apply, Pi.smul_apply, (hx i his).1, (hx i his).2]
    · rw [heq, Pi.add_apply, Pi.smul_apply, (hy i hit).1, (hy i hit).2]
  · rintro ⟨_, _, z, hz, h⟩
    have hbz : b = z := by
      by_contra hn
      have := hD b hb z hz hn
      have := missed_bound (s := s) (x := b) (y := z) (fun i im =>
        (hx i im).2.trans (h i (mem_union_left _ im)).2.symm)
      omega
    have hdz : d = z := by
      by_contra hn
      have := hD d hd z hz hn
      have := missed_bound (s := t) (x := d) (y := z) (fun i im =>
        (hy i im).2.trans (h i (mem_union_right _ im)).2.symm)
      omega
    exact hne (hbz.trans hdz.symm)

private theorem partial_projection
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y)
    (hE : E < D) (hL : 2 * E ≤ D + L)
    (hmca : epsMCA (F := F) (C : Set (ι → F)) (L / (Fintype.card ι : ℝ≥0)) < 1)
    (f : ι → κ → F) (R : Finset κ) :
    ∃ P : (κ → F) →ₗ[F] F,
      (∀ w ∈ interleavedCodeSet (κ := κ) (C : Set (ι → F)), P ∘ w ∈ C) ∧
      ∀ x ∈ interleavedCodeSet (κ := κ) (C : Set (ι → F)),
        ∀ y ∈ interleavedCodeSet (κ := κ) (C : Set (ι → F)),
          hammingDist f x ≤ E → hammingDist f y ≤ E → P ∘ x = P ∘ y →
          ∀ j ∈ R, (fun i => x i j) = (fun i => y i j) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ _ => C.zero_mem, fun _ _ _ _ _ _ _ _ hj => False.elim (notMem_empty _ hj)⟩
  | @insert j R _ ih =>
    obtain ⟨P, hP, hsep⟩ := ih
    let u := P ∘ f
    let v := fun i => f i j
    obtain ⟨γ, hgood⟩ : ∃ γ : F,
        ¬ mcaEvent (C : Set (ι → F)) (L / (Fintype.card ι : ℝ≥0)) u v γ := by
      by_contra! hall
      exact hmca.not_ge (one_le_epsMCA_of_mcaEvent_forall _ _
        (![u,v] : WordStack F (Fin 2) ι) hall)
    let Q : (κ → F) →ₗ[F] F := P + γ • LinearMap.proj j
    have hQ (w : ι → κ → F) : Q ∘ w = P ∘ w + γ • (fun i => w i j) := by
      funext i
      simp [Q]
    refine ⟨Q, fun w hw => (hQ w).symm ▸ C.add_mem (hP w hw) (C.smul_mem γ (hw j)), ?_⟩
    intro x hx y hy hxf hyf heq l hl
    have hfold := (hQ x).symm.trans (heq.trans (hQ y))
    let hits (w : ι → κ → F) := univ.filter fun i => f i = w i
    have hsize (w : ι → κ → F) (hw : hammingDist f w ≤ E) :
        Fintype.card ι ≤ (hits w).card + E := by
      have hn : (hits w).card + hammingDist f w = Fintype.card ι :=
        (card_filter_add_card_filter_not (s := univ) (fun i => f i = w i)).trans card_univ
      omega
    have hfit (w : ι → κ → F) (i : ι) (hi : i ∈ hits w) :
        (P ∘ w) i = u i ∧ w i j = v i := by
      have h := (mem_filter.mp hi).2
      exact ⟨congrArg P h.symm, congrFun h.symm j⟩
    obtain ⟨hxy, hj⟩ := fold_separates hD hE hL hgood (hP x hx) (hx j) (hy j)
      (hsize x hxf) (hsize y hyf) (hfit x) (hfit y) hfold
    rcases mem_insert.mp hl with rfl | hl
    · exact hj
    · exact hsep x hx y hy hxf hyf hxy l hl

/-- A single linear functional separates the whole ball at the given centre. -/
theorem exists_list_projection
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y)
    (hE : E < D) (hL : 2 * E ≤ D + L)
    (hmca : epsMCA (F := F) (C : Set (ι → F)) (L / (Fintype.card ι : ℝ≥0)) < 1)
    (f : ι → κ → F) {δ : ℝ} (hδ : δ * Fintype.card ι < E + 1) :
    ∃ P : (κ → F) →ₗ[F] F,
      Set.InjOn (fun w => P ∘ w)
        (closeCodewordsRel (interleavedCodeSet (C : Set (ι → F))) f δ) ∧
      (fun w => P ∘ w) '' closeCodewordsRel (interleavedCodeSet (C : Set (ι → F))) f δ ⊆
        closeCodewordsRel (C : Set (ι → F)) (P ∘ f) δ := by
  classical
  obtain ⟨P, hP, hsep⟩ := partial_projection hD hE hL hmca f univ
  let T := closeCodewordsRel (interleavedCodeSet (C : Set (ι → F))) f δ
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he (w : ι → κ → F) (hw : w ∈ T) : hammingDist f w ≤ E := by
    have hdist := (mem_closeCodewordsRel_iff.mp hw).2
    rw [relHammingDist_coe, div_le_iff₀ hn] at hdist
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hdist.trans_lt hδ)
  refine ⟨P, ?_, ?_⟩
  · intro x hx y hy heq
    have h := hsep x (mem_closeCodewordsRel_iff.mp hx).1 y (mem_closeCodewordsRel_iff.mp hy).1
      (he x hx) (he y hy) heq
    exact funext fun i => funext fun j => congrFun (h j (mem_univ _)) i
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hc,hd⟩ := mem_closeCodewordsRel_iff.mp hw
    refine mem_closeCodewordsRel_iff.mpr ⟨hP w hc, ?_⟩
    rw [relHammingDist_coe] at hd ⊢
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (hammingDist_comp_le_hammingDist (fun _ => P) (x := f) (y := w))) hn.le).trans hd

/-- The maximum list size equals the scalar maximum at every positive width. -/
theorem lambda_eq [Nonempty κ]
    (hD : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D ≤ hammingDist x y)
    (hE : E < D) (hL : 2 * E ≤ D + L)
    (hmca : epsMCA (F := F) (C : Set (ι → F)) (L / (Fintype.card ι : ℝ≥0)) < 1)
    {δ : ℝ} (hδ : δ * Fintype.card ι < E + 1) :
    Lambda (interleavedCodeSet (κ := κ) (C : Set (ι → F))) δ =
      Lambda (C : Set (ι → F)) δ := by
  classical
  refine le_antisymm (Lambda_le_iff_forall_encard_le.mpr fun f => ?_) ?_
  · obtain ⟨_, hi, hs⟩ := exists_list_projection hD hE hL hmca f hδ
    rw [← hi.encard_image]
    exact encard_le_Lambda_of_subset_closeCodewordsRel hs
  · exact Lambda_le_of_injective_comp (e := fun (x : F) (_ : κ) => x)
      (fun _ _ he => congrFun he (Classical.arbitrary κ)) (fun _ hw _ => hw) δ

/-- For Reed–Solomon codes the relevant distance is exactly `n - k + 1`. -/
theorem rs_lambda_eq [Nonempty κ] (grid : ι ↪ F) {k : ℕ} [NeZero k]
    (hk : k ≤ Fintype.card ι) (hE : E < Fintype.card ι - k + 1)
    (hL : 2 * E ≤ Fintype.card ι - k + 1 + L)
    (hmca : epsMCA (F := F) (ReedSolomon.code grid k : Set (ι → F))
      (L / (Fintype.card ι : ℝ≥0)) < 1)
    {δ : ℝ} (hδ : δ * Fintype.card ι < E + 1) :
    Lambda (interleavedCodeSet (κ := κ) (ReedSolomon.code grid k : Set (ι → F))) δ =
      Lambda (ReedSolomon.code grid k : Set (ι → F)) δ := by
  refine lambda_eq ?_ hE hL hmca hδ
  intro x hx y hy hne
  rw [← ReedSolomon.minDist_of_le (α := grid) hk]
  exact Code.minDist_le_dist hx hy hne

end ProximityGap.McaListProjection

#print axioms ProximityGap.McaListProjection.fold_separates
#print axioms ProximityGap.McaListProjection.exists_list_projection
#print axioms ProximityGap.McaListProjection.lambda_eq
#print axioms ProximityGap.McaListProjection.rs_lambda_eq
