/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Research.ProximityGap.Frontier.OperationalSubspaceEscape

/-!
# Lossless generator interleaving below line saturation

If no scalar affine pair has every shift projection-bad at an agreement threshold,
row projection preserves all bad seeds of every generator, without a seed-count
restriction. The alphabet need not be finite.
-/

set_option linter.unusedFintypeInType false

namespace ProximityGap.OperationalGeneratorLossless

open Code LinearCode CoreDefinitions
open scoped BigOperators ProbabilityTheory

variable {ι F A κ ℓ : Type} [Field F] [Fintype F]
  [AddCommMonoid A] [Module F A] [Fintype ℓ]

/-- A nonsaturated scalar line remains nonsaturated at every interleaving width. -/
theorem exists_not_projectionBad_line_interleaved
    (C : ModuleCode ι F A) (a : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (W : Fin 2 → ι → κ → A) :
    ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) (C^⋈κ) a z W := by
  classical
  by_contra! hall
  obtain ⟨V, hV⟩ := exists_forall_isProjectionBad_of_interleaved
    (AffineLineGenerator F) C a W Finset.univ
    (by simp [ENat.card_eq_coe_fintype_card]) (fun z _ => hall z)
  obtain ⟨z, hz⟩ := hline V
  exact hz (hV z (Finset.mem_univ _))

omit [Fintype ℓ] in
/-- One row functional preserves simultaneous decoder existence on every sufficiently
large support. This is stronger than preserving the bad seeds of a fixed generator. -/
theorem exists_rowFunctional_preserves_projection [Fintype κ]
    (C : ModuleCode ι F A) (a : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (U : ℓ → ι → κ → A) :
    ∃ l : κ → F, ∀ T : Finset ι, a ≤ T.card →
      ((∀ j, projectedWord (fun i => ∑ r, l r • U j i r) T ∈ projectedCodeSubmod C T) ↔
       ∀ j, projectedWord (U j) T ∈ projectedCodeSubmod (C^⋈κ) T) := by
  classical
  let J := {T : Finset ι // a ≤ T.card ∧
    ∃ j, projectedWord (U j) T ∉ projectedCodeSubmod (C^⋈κ) T}
  let K : J → Submodule F (κ → F) := fun T => goodRowFunctionals C U T.val
  have hproper : ∀ T, K T ≠ ⊤ := by
    intro T htop
    obtain ⟨j, hj⟩ := T.property.2
    exact hj ((goodRowFunctionals_eq_top_iff C U T.val).mp htop j)
  have hpair : ∀ b c : κ → F, ∃ z : F, ∀ T : J,
      b + z • c ∈ K T → b ∈ K T ∧ c ∈ K T := by
    intro b c
    let W : Fin 2 → ι → ℓ → A :=
      ![fun i j => ∑ r, b r • U j i r, fun i j => ∑ r, c r • U j i r]
    obtain ⟨z, hz⟩ := exists_not_projectionBad_line_interleaved C a hline W
    refine ⟨z, fun T hmem => ?_⟩
    have hcomb : projectedWord (fun i => ∑ d, AffineLineGenerator F z d • W d i) T.val ∈
        projectedCodeSubmod (C^⋈ℓ) T.val := by
      apply (projectedCodeSubmod_moduleInterleavedCode_iff F A ℓ ι C _ T.val).mpr
      intro j
      have hm := (mem_goodRowFunctionals_iff C U T.val (b + z • c)).mp hmem j
      convert hm using 1
      ext i
      simp [W, AffineLineGenerator, Fin.sum_univ_two, projectedWord,
        InterleavedWord.getRowWord, Matrix.transpose, add_smul, Finset.sum_add_distrib,
        Finset.smul_sum,
        smul_smul]
    have hw : ∀ d, projectedWord (W d) T.val ∈ projectedCodeSubmod (C^⋈ℓ) T.val := by
      intro d
      by_contra hd
      exact hz ⟨T.val, T.property.1, hcomb, d, hd⟩
    constructor
    · apply (mem_goodRowFunctionals_iff C U T.val b).mpr
      intro j
      exact (projectedCodeSubmod_moduleInterleavedCode_iff F A ℓ ι C _ T.val).mp (hw 0) j
    · apply (mem_goodRowFunctionals_iff C U T.val c).mpr
      intro j
      exact (projectedCodeSubmod_moduleInterleavedCode_iff F A ℓ ι C _ T.val).mp (hw 1) j
  obtain ⟨l, hl⟩ := OperationalLosslessLift.exists_escape_of_pair_escape K hproper hpair
  refine ⟨l, fun T hT => ⟨?_, ?_⟩⟩
  · intro h j
    by_contra hj
    exact hl ⟨T, hT, j, hj⟩ ((mem_goodRowFunctionals_iff C U T l).mpr h)
  · intro h j
    exact projectedWord_rowCombination_mem C (U j) T l (h j)

/-- The same row functional preserves every bad event, simultaneously for every
coefficient vector (and therefore for every generator and any number of seeds). -/
theorem exists_rowFunctional_forall_projectionBad [Fintype κ]
    (C : ModuleCode ι F A) (a : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (U : ℓ → ι → κ → A) :
    ∃ l : κ → F, ∀ {S : Type} (G : Generator S ℓ F) (x : S),
      IsProjectionBad G (C^⋈κ) a x U →
      IsProjectionBad G C a x (fun j i => ∑ r, l r • U j i r) := by
  classical
  obtain ⟨l, hl⟩ := exists_rowFunctional_preserves_projection C a hline U
  refine ⟨l, fun G x hx => ?_⟩
  obtain ⟨T, hT, hcomb, j, hj⟩ := hx
  refine ⟨T, hT, ?_, ?_⟩
  · have hm := projectedWord_rowCombination_mem C _ T l hcomb
    rwa [rowCombination_sum_smul] at hm
  · exact not_forall.mp fun h => hj ((hl T hT).mp h j)

/-- Transfer any finite collection of bad seeds, with arbitrary row type and no
bound on the size of the collection. Restrict to one failing row per seed first. -/
theorem exists_forall_projectionBad_of_line_nonsaturated {S : Type}
    (G : Generator S ℓ F) (C : ModuleCode ι F A) (a : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (U : ℓ → ι → κ → A) (s : Finset S)
    (hbad : ∀ x ∈ s, IsProjectionBad G (C^⋈κ) a x U) :
    ∃ V : ℓ → ι → A, ∀ x ∈ s, IsProjectionBad G C a x V := by
  classical
  choose! T hT using hbad
  have hrow (x : s) : ∃ j r, projectedWord (fun i => U j i r) (T x) ∉
      projectedCodeSubmod C (T x) := by
    obtain ⟨j, hj⟩ := (hT x x.property).2.2
    exact ⟨j, not_forall.mp (fun h => hj
      ((projectedCodeSubmod_moduleInterleavedCode_iff F A κ ι C _ _).mpr h))⟩
  choose j r hr using hrow
  let R := s.attach.image r
  let U' : ℓ → ι → R → A := fun j i r => U j i r
  have hbad' : ∀ x ∈ s, IsProjectionBad G (C^⋈R) a x U' := by
    intro x hx
    refine ⟨T x, (hT x hx).1, ?_, j ⟨x, hx⟩, ?_⟩
    · apply (projectedCodeSubmod_moduleInterleavedCode_iff F A R ι C _ _).mpr
      intro r
      have hm := (projectedCodeSubmod_moduleInterleavedCode_iff F A κ ι C _ _).mp
        (hT x hx).2.1 r
      change projectedWord (fun i => (∑ j, G x j • U j i) r.val) _ ∈ _ at hm
      change projectedWord (fun i => (∑ j, G x j • U' j i) r) _ ∈ _
      simpa only [Finset.sum_apply, Pi.smul_apply] using hm
    · intro hm
      exact hr ⟨x, hx⟩
        ((projectedCodeSubmod_moduleInterleavedCode_iff F A R ι C _ _).mp hm
          ⟨r ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩)
  obtain ⟨l, hl⟩ := exists_rowFunctional_forall_projectionBad C a hline U'
  exact ⟨fun j i => ∑ r, l r • U' j i r, fun x hx => hl G x (hbad' x hx)⟩

/-- Under line nonsaturation, every scalar exceptional-count bound transfers to
arbitrary interleaving, even for an infinite seed type and counts at least q. -/
theorem encard_projectionBad_interleaved_le_of_line_nonsaturated {S : Type}
    (G : Generator S ℓ F) (C : ModuleCode ι F A) (a e : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (hscalar : ∀ V : ℓ → ι → A, {x | IsProjectionBad G C a x V}.encard ≤ e)
    (U : ℓ → ι → κ → A) :
    {x | IsProjectionBad G (C^⋈κ) a x U}.encard ≤ e := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨t, htbad, htcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  obtain ⟨V, hV⟩ := exists_forall_projectionBad_of_line_nonsaturated G C a hline U
    htfin.toFinset (fun x hx => htbad (htfin.mem_toFinset.mp hx))
  have hle : t.encard ≤ {x | IsProjectionBad G C a x V}.encard :=
    Set.encard_le_encard fun x hx => hV x (htfin.mem_toFinset.mpr hx)
  have hcontra := hle.trans (hscalar V)
  rw [htcard] at hcontra
  exact Nat.not_succ_le_self e (by exact_mod_cast hcontra)

/-- Exact agreement transfers with no field-size restriction on the exceptional
count, whenever the scalar line has no saturated pair at the same threshold. -/
theorem uniformExactAgreement_interleaved_of_line_nonsaturated {S : Type}
    (G : Generator S ℓ F) (C : ModuleCode ι F A) (a e : ℕ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C a z V)
    (hC : DeterminedByAgreement C a)
    (hscalar : ∀ V : ℓ → ι → A, UniformExactAgreement G C a e V)
    (U : ℓ → ι → κ → A) :
    UniformExactAgreement G (C^⋈κ) a e U :=
  uniformExactAgreement_of_encard_le hC.moduleInterleavedCode
    (encard_projectionBad_interleaved_le_of_line_nonsaturated G C a e hline
      (fun V => encard_setOf_isProjectionBad_le_of_uniformExactAgreement (hscalar V)) U)

section Error

variable [Fintype ι] [SampleableType F]

omit [Fintype F] [SampleableType F] in
/-- Finite uniform sampling gives a uniform gap below one whenever every family
has a good seed. The alphabet need not be finite and the supremum need not be
assumed attained. -/
theorem mcaError_le_pred_card_of_nonsaturated
    {S : Type} [Fintype S] [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ)
    (h : ∀ V : ℓ → ι → A, ∃ x : S, ¬ IsMCA G C x V δ) :
    mcaError G C δ ≤ (Fintype.card S - 1 : ℕ) / (Fintype.card S : ENNReal) := by
  classical
  refine iSup_le fun V => (SampleableType.prEvent_uniformSample_le_div_iff _).mpr ?_
  obtain ⟨x, hx⟩ := h V
  have hlt : (Finset.univ.filter fun x => IsMCA G C x V δ).card < Fintype.card S := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hxmem : x ∈ Finset.univ.filter (fun x => IsMCA G C x V δ) := by
      rw [heq]
      exact Finset.mem_univ _
    exact hx (Finset.mem_filter.mp hxmem).2
  omega

omit [Fintype F] [SampleableType F] in
/-- Exact nonsaturation criterion for canonical MCA, with arbitrary alphabets. -/
theorem mcaError_lt_one_iff_nonsaturated
    {S : Type} [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ) :
    mcaError G C δ < 1 ↔ ∀ V : ℓ → ι → A, ∃ x : S, ¬ IsMCA G C x V δ := by
  classical
  constructor
  · intro h V
    by_contra! hall
    have hp := (SampleableType.prEvent_uniformSample_eq_one_iff
      (fun x => IsMCA G C x V δ)).mpr hall
    have hle := le_iSup (fun W => Pr{let x ← $ᵗ S}[IsMCA G C x W δ]) V
    rw [hp] at hle
    exact h.not_ge hle
  · intro h
    let _ : Fintype S := Fintype.ofFinite S
    apply (mcaError_le_pred_card_of_nonsaturated G C δ h).trans_lt
    rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
    exact_mod_cast Nat.sub_lt Fintype.card_pos (by decide : 0 < 1)

omit [Fintype F] in
/-- An operational line error below one supplies the exact no-saturated-pair
hypothesis at the canonical integer agreement threshold. No finite alphabet is used. -/
theorem exists_not_projectionBad_line_of_mcaError_lt_one
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : mcaError (AffineLineGenerator F) C δ < 1)
    (V : Fin 2 → ι → A) :
    ∃ z : F, ¬ IsProjectionBad (AffineLineGenerator F) C
      ⌈(Fintype.card ι : ℝ) * (1 - δ)⌉₊ z V := by
  simpa only [isMCA_iff_isProjectionBad] using
    (mcaError_lt_one_iff_nonsaturated (AffineLineGenerator F) C δ).mp hline V

/-- Below scalar line saturation, a single row projection preserves all bad seeds
of all generators at the same real radius. -/
theorem exists_rowFunctional_forall_isMCA [Fintype κ]
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : mcaError (AffineLineGenerator F) C δ < 1)
    (U : ℓ → ι → κ → A) :
    ∃ l : κ → F, ∀ {S : Type} (G : Generator S ℓ F) (x : S),
      IsMCA G (C^⋈κ) x U δ →
      IsMCA G C x (fun j i => ∑ r, l r • U j i r) δ := by
  simpa only [isMCA_iff_isProjectionBad] using
    exists_rowFunctional_forall_projectionBad C _
      (exists_not_projectionBad_line_of_mcaError_lt_one C δ hline) U

omit [SampleableType F] in
/-- Operational nonsaturation alone suffices: no scalar pair may have all q bad
shifts. The conclusion needs no sampler on the field, only on the generator seeds. -/
theorem mcaError_interleaved_le_of_line_nonsaturated
    {S : Type} [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsMCA (AffineLineGenerator F) C z V δ) :
    mcaError G (C^⋈κ) δ ≤ mcaError G C δ := by
  classical
  simp only [isMCA_iff_isProjectionBad] at hline
  refine iSup_le fun U => ?_
  let _ : Fintype S := Fintype.ofFinite S
  let s := Finset.univ.filter fun x => IsMCA G (C^⋈κ) x U δ
  obtain ⟨V, hV⟩ := exists_forall_projectionBad_of_line_nonsaturated G C _ hline U s
    (fun x hx => (isMCA_iff_isProjectionBad _ _ _ _ _).mp (Finset.mem_filter.mp hx).2)
  exact (prEvent_mono _ _ _ (fun x hx => (isMCA_iff_isProjectionBad _ _ _ _ _).mpr
    (hV x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)))).trans
    (le_iSup (fun V => Pr{let x ← $ᵗ S}[IsMCA G C x V δ]) V)

omit [SampleableType F] in
/-- Exact error equality under the no-saturated-pair condition. -/
theorem mcaError_interleaved_eq_of_line_nonsaturated [Nonempty κ]
    {S : Type} [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : ∀ V : Fin 2 → ι → A,
      ∃ z : F, ¬ IsMCA (AffineLineGenerator F) C z V δ) :
    mcaError G (C^⋈κ) δ = mcaError G C δ :=
  le_antisymm (mcaError_interleaved_le_of_line_nonsaturated G C δ hline)
    (mcaError_le_mcaError_moduleInterleavedCode G C δ)

/-- Arbitrary generators incur no interleaving loss below scalar line saturation.
The seed space can be larger than the field and the row type can be infinite. -/
theorem mcaError_interleaved_le_of_line_lt_one
    {S : Type} [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : mcaError (AffineLineGenerator F) C δ < 1) :
    mcaError G (C^⋈κ) δ ≤ mcaError G C δ := by
  apply mcaError_interleaved_le_of_line_nonsaturated G C δ
  simpa only [isMCA_iff_isProjectionBad] using
    exists_not_projectionBad_line_of_mcaError_lt_one C δ hline

/-- **Lossless interleaving for every generator.** At every radius where the scalar
line MCA error is below one, every generator has exactly the same MCA error after
any nonempty interleaving, with no restriction on the number of seeds. -/
theorem mcaError_interleaved_eq_of_line_lt_one [Nonempty κ]
    {S : Type} [SampleableType S] (G : Generator S ℓ F)
    (C : ModuleCode ι F A) (δ : ℝ)
    (hline : mcaError (AffineLineGenerator F) C δ < 1) :
    mcaError G (C^⋈κ) δ = mcaError G C δ :=
  le_antisymm (mcaError_interleaved_le_of_line_lt_one G C δ hline)
    (mcaError_le_mcaError_moduleInterleavedCode G C δ)

end Error


#print axioms exists_not_projectionBad_line_interleaved
#print axioms exists_rowFunctional_preserves_projection

#print axioms exists_rowFunctional_forall_projectionBad
#print axioms exists_not_projectionBad_line_of_mcaError_lt_one
#print axioms exists_rowFunctional_forall_isMCA
#print axioms mcaError_interleaved_le_of_line_lt_one
#print axioms mcaError_interleaved_eq_of_line_lt_one

#print axioms exists_forall_projectionBad_of_line_nonsaturated
#print axioms encard_projectionBad_interleaved_le_of_line_nonsaturated
#print axioms uniformExactAgreement_interleaved_of_line_nonsaturated

#print axioms mcaError_le_pred_card_of_nonsaturated
#print axioms mcaError_lt_one_iff_nonsaturated
#print axioms mcaError_interleaved_eq_of_line_nonsaturated

end ProximityGap.OperationalGeneratorLossless
