/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nam Ngo

Adapted from Verified-zkEVM/ArkLib #1838 at c08ef702f94b883bbf7dadce3909a07280b08290.
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.CurveDecoding

/-!
# Refined curve and line MCA bounds for every finite field

The pinned curve-decoding theorem requires more field elements than coordinates.
For a nonzero code, [Jo26] Lemma 5.4 suggests choosing a far codeword off the bad set.
The degree bound on the number of roots then controls the decoded challenges directly.
The zero-code argument uses a curve with prescribed zero sets.

We use the canonical definition and both canonical root bounds. Its private witness
and zero-code lemmas are reproduced here so the extension only needs public imports.

[Jo26] S. Jo, *Interleaving Stability for Mutual Correlated Agreement and Curve
Decodability*, Lemma 5.4. The original file acknowledges Claude and ChatGPT.
-/

@[expose] public section

namespace CodingTheory

open scoped NNReal ProbabilityTheory
open CoreDefinitions ProximityGap

section

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]
variable {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Module F A]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] [DecidableEq A] in
private theorem curve_apply (ℓ : ℕ) (f : Fin (ℓ + 1) → ι → A) (γ : F) (i : ι) :
    (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j) i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j i := by
  simp only [Finset.sum_apply, Pi.smul_apply]

/-! ### Bad challenges of the powers generator -/

open scoped NNReal in
private structure CurveMCABadWitness (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ)
    (γ : F) (u : Fin (ℓ + 1) → ι → A) where
  cols : Finset ι
  card_bound : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ cols.card
  codeword : C
  fold_agree : ∀ i ∈ cols, ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = codeword.1 i
  row_not_projected : ∃ j : Fin (ℓ + 1),
    LinearCode.projectedWord (u j) cols ∉ LinearCode.projectedCodeSubmod C cols

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype A]
  [DecidableEq A] in
open scoped NNReal in
private theorem is_mca_curve_bad_witness_nonempty
    (C : ModuleCode ι F A) (δ : ℝ≥0) (hδ : δ ≤ 1) (ℓ : ℕ)
    (γ : F) (u : Fin (ℓ + 1) → ι → A)
    (hmca : IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)) :
    Nonempty (CurveMCABadWitness C δ ℓ γ u) := by
  classical
  obtain ⟨T, hT, hcomb, hfail⟩ := hmca
  rw [LinearCode.mem_projectedCodeSubmod_iff] at hcomb
  obtain ⟨c, hc, hproj⟩ := hcomb
  have hTnat : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ T.card := by
    apply (Code.relDist_floor_bound_iff_complement_bound _ _ _).mpr
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hδ]
    push_cast
    nlinarith
  refine ⟨{
    cols := T
    card_bound := hTnat
    codeword := ⟨c, hc⟩
    fold_agree := ?_
    row_not_projected := hfail }⟩
  intro i hi
  have hiProj := congrFun hproj ⟨i, hi⟩
  simpa [univariatePowersGenerator, LinearCode.projectedWord] using hiProj

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A]
  [DecidableEq A] in
open scoped NNReal in
omit [SampleableType F] in
private theorem curve_bad_witness_exists_collision_mismatch
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (γ : F) (u : Fin (ℓ + 1) → ι → A)
    (w : CurveMCABadWitness C δ ℓ γ u) (c : Fin (ℓ + 1) → C)
    (halign : w.codeword = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j) :
    ∃ i ∈ w.cols,
      ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).1 i ∧
      ∃ j, u j i ≠ (c j).1 i := by
  classical
  have hmismatch : ∃ i ∈ w.cols, ∃ j, u j i ≠ (c j).1 i := by
    by_contra hnone
    push Not at hnone
    obtain ⟨j, hj⟩ := w.row_not_projected
    apply hj
    rw [LinearCode.mem_projectedCodeSubmod_iff]
    refine ⟨(c j).1, (c j).2, ?_⟩
    funext i
    simp only [LinearCode.projectedWord, Set.domRestrict_apply]
    exact hnone i i.property j
  obtain ⟨i, hi, hm⟩ := hmismatch
  refine ⟨i, hi, ?_, hm⟩
  calc
    ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = w.codeword.1 i := w.fold_agree i hi
    _ = (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j : C).1 i := congrArg (fun c : C => c.1 i) halign
    _ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).1 i := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]

/-! ### Curve decodability in cardinality form -/

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
private theorem curve_decodable_cardinality_form
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ a b : ℕ)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (f : Fin (ℓ + 1) → ι → A) (U : F → C)
    (B : Finset F)
    (hBclose : ∀ γ ∈ B, δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).1) ≤ δ)
    (haB : a ≤ B.card) :
    ∃ c : Fin (ℓ + 1) → C, ∃ E : Finset F,
      b ≤ E.card ∧
      ∀ γ ∈ E,
        δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).1) ≤ δ ∧
          (U γ).1 = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).1 := by
  classical
  have hprem : (a : ENNReal) / (Fintype.card F : ENNReal) ≤
      Pr{let γ ← $ᵗ F}[δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).1) ≤ δ] := by
    rw [SampleableType.prEvent_uniformSample]
    apply ENNReal.div_le_div_right
    exact_mod_cast (haB.trans (Finset.card_le_card (fun γ hγ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBclose γ hγ⟩)))
  obtain ⟨c, hc, hout⟩ :=
    hcd f (fun γ => (U γ).1) (fun γ => (U γ).2) hprem
  let E := Finset.univ.filter fun γ : F =>
    δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).1) ≤ δ ∧
      (U γ).1 = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j
  have hout' : (b : ENNReal) / (Fintype.card F : ENNReal) ≤
      (E.card : ENNReal) / (Fintype.card F : ENNReal) := by
    rw [SampleableType.prEvent_uniformSample] at hout
    exact hout
  have hq0 : (Fintype.card F : ENNReal) ≠ 0 := by simp
  have hqtop : (Fintype.card F : ENNReal) ≠ ⊤ := by simp
  have hEcard : b ≤ E.card := by
    by_contra hnot
    have hltNat : E.card < b := Nat.lt_of_not_ge hnot
    have hltCast : (E.card : ENNReal) < (b : ENNReal) := by exact_mod_cast hltNat
    have hlt := ENNReal.div_lt_div_right hq0 hqtop hltCast
    exact (not_lt_of_ge hout') hlt
  refine ⟨fun j => ⟨c j, hc j⟩, E, hEcard, ?_⟩
  intro γ hγ
  exact (Finset.mem_filter.mp hγ).2

/-! ### Nonzero codes -/

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Curve decodability gives a non-covering condition: if a nonzero code is
`(ℓ, δ, a, b)`-curve-decodable with `a ≤ |F|` and `b > ℓ + 1`, then every word has a codeword at
relative distance more than `δ`. Otherwise every challenge is close to the constant curve `y` along
`γ ↦ γ ^ (ℓ + 1) • v`, which meets a curve of degree `ℓ` in at most `ℓ + 1` challenges. -/
theorem exists_relHammingDist_gt_of_isCurveDecodable (C : ModuleCode ι F A) (hC : C ≠ ⊥)
    {ℓ : ℕ} {δ : ℝ≥0} {a b : ℕ}
    (h : IsCurveDecodable (F := F) ℓ (C : Set (ι → A)) δ a b)
    (haq : a ≤ Fintype.card F) (hb : ℓ + 1 < b) (y : ι → A) :
    ∃ c ∈ C, δ < δᵣ(y, c) := by
  classical
  by_contra hfar
  have hall : ∀ c ∈ C, (δᵣ(y, c) : ℝ≥0) ≤ δ :=
    fun c hc => not_lt.mp fun hlt => hfar ⟨c, hc, hlt⟩
  obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff C).mp hC
  let f : Fin (ℓ + 1) → ι → A := fun j => if (j : ℕ) = 0 then y else 0
  have hf : ∀ γ : F, ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j = y := by
    intro γ
    rw [Finset.sum_eq_single (0 : Fin (ℓ + 1))]
    · simp [f]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := by
        intro h0
        exact hj (Fin.ext (by simp [h0]))
      simp only [f, hj0, ↓reduceIte, smul_zero]
    · simp
  obtain ⟨c, E, hE, hEc⟩ := curve_decodable_cardinality_form C δ ℓ a b h f
    (fun γ => ⟨γ ^ (ℓ + 1) • v, C.smul_mem _ hvC⟩) Finset.univ
    (fun γ _ => by
      rw [hf γ]
      exact hall _ (C.smul_mem _ hvC))
    (by simpa using haq)
  have hroot : ∀ γ ∈ E, ∑ j : Fin (ℓ + 1 + 1), γ ^ (j : ℕ) •
      (Fin.snoc (α := fun _ => ι → A) (fun j : Fin (ℓ + 1) => -(c j).1) v j) = 0 := by
    intro γ hγ
    obtain ⟨-, hγeq⟩ := hEc γ hγ
    have hγeq' : γ ^ (ℓ + 1) • v = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).1 := hγeq
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, smul_neg,
      Finset.sum_neg_distrib]
    rw [hγeq', neg_add_cancel]
  have hroots := card_le_of_curve_roots (A := ι → A) E (ℓ + 1)
    (Fin.snoc (α := fun _ => ι → A) (fun j : Fin (ℓ + 1) => -(c j).1) v)
    ⟨Fin.last _, by rw [Fin.snoc_last]; exact hv0⟩ hroot
  omega

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal in
/-- For a nonzero code, every word has a codeword farther than `δ`. With `⌊δ n⌋ = 0`, closeness
is equality and the code has two codewords. Otherwise `b ≥ 2 ℓ + 1 > ℓ + 1`, and
`exists_relHammingDist_gt_of_isCurveDecodable` applies. -/
private theorem exists_far_codeword
    (C : ModuleCode ι F A) [Nontrivial C] (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (haq : a ≤ Fintype.card F) (y : ι → A) :
    ∃ d : C, ¬ δᵣ(y, d.1) ≤ δ := by
  by_cases he0 : Nat.floor (δ * Fintype.card ι) = 0
  · obtain ⟨d₀, hd₀⟩ := exists_ne (0 : C)
    by_contra hall
    push Not at hall
    have heq : ∀ d : C, y = d.1 := by
      intro d
      have h := hall d
      rw [Code.pairRelDist_le_iff_pairDist_le, he0, Nat.le_zero, hammingDist_eq_zero] at h
      exact h
    exact hd₀ (Subtype.ext ((heq d₀).symm.trans (heq 0)))
  · have hb : ℓ + 1 < b := by
      have h2 : ℓ * 2 ≤ ℓ * (Nat.floor (δ * Fintype.card ι) + 1) :=
        Nat.mul_le_mul_left ℓ (by omega)
      omega
    obtain ⟨c, hc, hfar⟩ := exists_relHammingDist_gt_of_isCurveDecodable C
      (Submodule.nontrivial_iff_ne_bot.mp inferInstance) hcd haq hb y
    exact ⟨⟨c, hc⟩, not_le.mpr hfar⟩

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
/-- At most `a` bad challenges for a nonzero code. On the bad set `B` the curve is close to the
witness codewords; off `B` it is replaced by a far codeword, so every decoded challenge lies in
`B` and carries a mismatch. -/
private theorem curve_nontrivial_bad_set_card_le_a
    (C : ModuleCode ι F A) [Nontrivial C] (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.1 u) :
    B.card ≤ a := by
  classical
  by_contra hle
  have haB : a < B.card := Nat.lt_of_not_ge hle
  have haq : a ≤ Fintype.card F := haB.le.trans (Finset.card_le_univ B)
  have hfar : ∀ y : ι → A, ∃ d : C, ¬ δᵣ(y, d.1) ≤ δ :=
    exists_far_codeword C δ ℓ hℓ a b hbe hcd haq
  let U : F → C := fun γ =>
    if hγ : γ ∈ B then (w ⟨γ, hγ⟩).codeword
    else Classical.choose (hfar (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j))
  have hUbad : ∀ γ (hγ : γ ∈ B), U γ = (w ⟨γ, hγ⟩).codeword := by
    intro γ hγ
    simp only [U, hγ, ↓reduceDIte]
  have hUclose : ∀ γ ∈ B, δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).1) ≤ δ := by
    intro γ hγ
    rw [hUbad γ hγ, Code.relCloseToWord_iff_exists_agreementCols]
    refine ⟨(w ⟨γ, hγ⟩).cols, (w ⟨γ, hγ⟩).card_bound, ?_⟩
    intro i
    constructor
    · intro hi
      rw [curve_apply]
      exact (w ⟨γ, hγ⟩).fold_agree i hi
    · intro hne hi
      rw [curve_apply] at hne
      exact hne ((w ⟨γ, hγ⟩).fold_agree i hi)
  have hUfar : ∀ γ, γ ∉ B → ¬ δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).1) ≤ δ := by
    intro γ hγ
    have hU : U γ = Classical.choose (hfar (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j)) := by
      simp only [U, hγ, ↓reduceDIte]
    rw [hU]
    exact Classical.choose_spec (hfar _)
  obtain ⟨c, E, hEcard, hE⟩ :=
    curve_decodable_cardinality_form C δ ℓ a b hcd u U B hUclose haB.le
  let G : F → Finset ι := fun γ ↦ Finset.univ.filter fun i : ι ↦
    ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).1 i
  have hG : ∀ γ ∈ E, Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ (G γ).card := by
    intro γ hγ
    have hdata := hE γ hγ
    have hclose := hdata.1
    rw [Code.relCloseToWord_iff_exists_agreementCols] at hclose
    obtain ⟨S, hScard, hSagree⟩ := hclose
    refine hScard.trans (Finset.card_le_card fun i hiS ↦ ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hi := (hSagree i).1 hiS
    rw [hdata.2, curve_apply, curve_apply] at hi
    exact hi
  have hmis : ∀ γ ∈ E, ∃ i ∈ G γ, ∃ j, u j i ≠ (c j).1 i := by
    intro γ hγ
    have hdata := hE γ hγ
    have hγB : γ ∈ B := by
      by_contra hγB
      exact hUfar γ hγB hdata.1
    have halign : U γ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j := by
      apply Subtype.ext
      rw [hdata.2]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    obtain ⟨i, _hi, hroot, hm⟩ := curve_bad_witness_exists_collision_mismatch C δ ℓ γ u
      (w ⟨γ, hγB⟩) c ((hUbad γ hγB).symm.trans halign)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩, hm⟩
  have hcount := card_le_mul_add_one_of_curve_mismatch ℓ E u (fun j => (c j).1)
    (Nat.floor (δ * Fintype.card ι)) G hG
    (fun γ _ i hi ↦ (Finset.mem_filter.mp hi).2) hmis
  omega

/-! ### The zero code -/

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] in
/-- A degree-`ℓ` curve whose zero sets have at least `n - e` coordinates exactly at the `s`
prescribed challenges `emb t`, when `s ≤ ℓ (e + 1)` and `e < n`.

It vanishes on `n - e - 1` fixed coordinates. Each of the other `e + 1` coordinates is
`∏ (γ - emb t) • x` over a block of at most `ℓ` indices `t`, so every prescribed challenge is a root
at exactly one further coordinate and every other challenge at none. -/
private theorem exists_curve_zero_set_eq (ℓ : ℕ) (hℓ : 0 < ℓ) (e : ℕ)
    (he : e < Fintype.card ι) (s : ℕ) (hs : s ≤ ℓ * (e + 1)) (emb : Fin s ↪ F)
    (x : A) (hx : x ≠ 0) :
    ∃ v : Fin (ℓ + 1) → ι → A, ∀ β : F,
      Fintype.card ι - e ≤
          (Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0).card ↔
        β ∈ Finset.univ.map emb := by
  classical
  obtain ⟨P, -, hPcard⟩ := Finset.exists_subset_card_eq
    (show Fintype.card ι - e - 1 ≤ (Finset.univ : Finset ι).card by
      simp only [Finset.card_univ]; omega)
  let Q : Finset ι := Pᶜ
  have hQcard : Q.card = e + 1 := by
    simp only [Q, Finset.card_compl, hPcard]
    omega
  let τ : {i // i ∈ Q} ≃ Fin Q.card := Q.equivFin
  -- the block of indices assigned to the `m`-th coordinate of `Q`
  let R : ℕ → Finset (Fin s) := fun m => Finset.univ.filter fun t => (t : ℕ) / ℓ = m
  let p : ℕ → Polynomial F := fun m => ∏ t ∈ R m, (Polynomial.X - Polynomial.C (emb t))
  have hRcard : ∀ m, (R m).card ≤ ℓ := by
    intro m
    have hmaps : Set.MapsTo (fun t : Fin s => (t : ℕ)) (R m) (Finset.Ico (m * ℓ) (m * ℓ + ℓ)) := by
      intro t ht
      rw [Finset.mem_coe] at ht
      have htm : (t : ℕ) / ℓ = m := (Finset.mem_filter.mp ht).2
      simp only [Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rw [← htm]
        exact Nat.div_mul_le_self _ _
      · rw [← htm]
        exact Nat.lt_div_mul_add hℓ
    have h := Finset.card_le_card_of_injOn (fun t : Fin s => (t : ℕ)) hmaps
      (fun a _ b _ hab => Fin.ext hab)
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using h
  have hpdeg : ∀ m, (p m).natDegree < ℓ + 1 := by
    intro m
    have h := Polynomial.natDegree_prod_le (s := R m)
      (f := fun t => Polynomial.X - Polynomial.C (emb t))
    beta_reduce at h
    have h1 : ∀ t ∈ R m, (Polynomial.X - Polynomial.C (emb t)).natDegree ≤ 1 :=
      fun t _ => Polynomial.natDegree_X_sub_C_le _
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    have h3 := hRcard m
    simp only [p]
    omega
  have hpeval : ∀ m β, (p m).eval β = 0 ↔ ∃ t ∈ R m, β = emb t := by
    intro m β
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  let v : Fin (ℓ + 1) → ι → A := fun j i =>
    if h : i ∈ Q then ((p (τ ⟨i, h⟩ : ℕ)).coeff j) • x else 0
  have hvQ : ∀ (β : F) (i : ι) (h : i ∈ Q),
      ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = ((p (τ ⟨i, h⟩ : ℕ)).eval β) • x := by
    intro β i h
    simp only [v, h, ↓reduceDIte, smul_smul]
    rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range' (hpdeg _),
      ← Fin.sum_univ_eq_sum_range (fun j => (p (τ ⟨i, h⟩ : ℕ)).coeff j * β ^ j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hvP : ∀ (β : F) (i : ι), i ∉ Q → ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0 := by
    intro β i h
    simp only [v, h, ↓reduceDIte, smul_zero, Finset.sum_const_zero]
  refine ⟨v, fun β => ?_⟩
  let Zero := Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0
  change Fintype.card ι - e ≤ Zero.card ↔ β ∈ Finset.univ.map emb
  have hPZero : P ⊆ Zero := by
    intro i hiP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP β i ?_⟩
    simp only [Q, Finset.mem_compl, not_not]
    exact hiP
  have hQzero : ∀ (i : ι) (h : i ∈ Q), i ∈ Zero →
      ∃ t ∈ R (τ ⟨i, h⟩ : ℕ), β = emb t := by
    intro i h hiZero
    have hz := (Finset.mem_filter.mp hiZero).2
    rw [hvQ β i h] at hz
    exact (hpeval _ β).mp ((smul_eq_zero.mp hz).resolve_right hx)
  constructor
  · intro hk
    by_contra hβ
    have hsub : Zero ⊆ P := by
      intro i hiZero
      by_contra hiP
      have hiQ : i ∈ Q := Finset.mem_compl.mpr hiP
      obtain ⟨t, _, hβt⟩ := hQzero i hiQ hiZero
      exact hβ (hβt ▸ Finset.mem_map_of_mem emb (Finset.mem_univ t))
    have hcard := Finset.card_le_card hsub
    omega
  · intro hβ
    obtain ⟨t, -, hβt⟩ := Finset.mem_map.mp hβ
    have htlt : (t : ℕ) / ℓ < Q.card := by
      rw [hQcard, Nat.div_lt_iff_lt_mul hℓ]
      calc (t : ℕ) < ℓ * (e + 1) := lt_of_lt_of_le t.2 hs
        _ = (e + 1) * ℓ := Nat.mul_comm _ _
    let q : {i // i ∈ Q} := τ.symm ⟨(t : ℕ) / ℓ, htlt⟩
    have hqZero : q.1 ∈ Zero := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hvQ β q.1 q.2]
      have hτ : τ ⟨q.1, q.2⟩ = ⟨(t : ℕ) / ℓ, htlt⟩ := by
        simp only [q, Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hτ]
      have hroot : (p ((t : ℕ) / ℓ)).eval β = 0 :=
        (hpeval _ _).mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hβt.symm⟩
      simp only [hroot, zero_smul]
    have hqP : q.1 ∉ P := Finset.mem_compl.mp q.2
    have hins : insert q.1 P ⊆ Zero := by
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hiP
      · exact hqZero
      · exact hPZero hiP
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hqP, hPcard] at hcard
    omega

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
/-- At most `a` bad challenges for the zero code: they number at most `ℓ (⌊δ n⌋ + 1)`, and a
synthetic curve close to `0` at exactly `a` challenges rules out `a < ℓ (⌊δ n⌋ + 1)`. -/
private theorem curve_subsingleton_bad_set_card_le_a
    (C : ModuleCode ι F A) [Subsingleton C] (δ : ℝ≥0) (hδlt : δ < 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (a b : ℕ) (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.1 u) :
    B.card ≤ a := by
  classical
  set e := Nat.floor (δ * Fintype.card ι) with he
  let G : F → Finset ι := fun γ ↦ if hγ : γ ∈ B then (w ⟨γ, hγ⟩).cols else ∅
  have hzeroAlign : ∀ γ (hγ : γ ∈ B),
      (w ⟨γ, hγ⟩).codeword = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (fun _ : Fin (ℓ + 1) => (0 : C)) j :=
    fun _ _ => Subsingleton.elim _ _
  have hBcard : B.card ≤ ℓ * (e + 1) := by
    refine card_le_mul_add_one_of_curve_mismatch ℓ B u (fun _ => (0 : ι → A)) e G ?_ ?_ ?_
    · intro γ hγ
      simp only [G, hγ, ↓reduceDIte]
      exact (w ⟨γ, hγ⟩).card_bound
    · intro γ hγ i hi
      simp only [G, hγ, ↓reduceDIte] at hi
      have hfold := (w ⟨γ, hγ⟩).fold_agree i hi
      have hzero : (w ⟨γ, hγ⟩).codeword = 0 := Subsingleton.elim _ _
      rw [hzero] at hfold
      simpa using hfold
    · intro γ hγ
      obtain ⟨i, hi, _hroot, hm⟩ :=
        curve_bad_witness_exists_collision_mismatch C δ ℓ γ u (w ⟨γ, hγ⟩) (fun _ => 0)
          (hzeroAlign γ hγ)
      refine ⟨i, ?_, by simpa using hm⟩
      simpa only [G, hγ, ↓reduceDIte] using hi
  by_contra hle
  have haB : a < B.card := Nat.lt_of_not_ge hle
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le a) haB)
  obtain ⟨x, hx⟩ : ∃ x : A, x ≠ 0 := by
    obtain ⟨i, _hi, _hroot, j, hj⟩ :=
      curve_bad_witness_exists_collision_mismatch C δ ℓ γ₀ u (w ⟨γ₀, hγ₀⟩) (fun _ => 0)
        (hzeroAlign γ₀ hγ₀)
    exact ⟨u j i, by simpa using hj⟩
  have hn : e < Fintype.card ι := by
    have h := card_sub_floor_pos_of_lt_one (Fintype.card_pos (α := ι)) δ hδlt
    rw [← he] at h
    omega
  have haF : a ≤ Fintype.card F := haB.le.trans (Finset.card_le_univ B)
  let emb : Fin a ↪ F :=
    (Fin.castLEEmb haF).trans (Fintype.equivFin F).symm.toEmbedding
  obtain ⟨v, hv⟩ := exists_curve_zero_set_eq ℓ hℓ e hn a (by omega) emb x hx
  let S : Finset F := Finset.univ.map emb
  have hclose : ∀ β, δᵣ(∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j, (0 : ι → A)) ≤ δ ↔ β ∈ S := by
    intro β
    rw [Code.relCloseToWord_iff_exists_agreementCols]
    constructor
    · rintro ⟨T, hT, hTagree⟩
      apply (hv β).mp
      refine hT.trans (Finset.card_le_card fun i hiT => ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := (hTagree i).1 hiT
      rw [curve_apply] at h
      exact h
    · intro hβ
      refine ⟨Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0,
        (hv β).mpr hβ, ?_⟩
      intro i
      constructor
      · intro hi
        rw [curve_apply]
        exact (Finset.mem_filter.mp hi).2
      · intro hne hi
        rw [curve_apply] at hne
        exact hne (Finset.mem_filter.mp hi).2
  let z : C := 0
  obtain ⟨c, E, hEcard, hE⟩ :=
    curve_decodable_cardinality_form C δ ℓ a b hcd v (fun _ => z) S
      (fun γ hγ => by simpa only [z, Submodule.coe_zero] using (hclose γ).mpr hγ)
      (by simp [S])
  have hES : E ⊆ S := by
    intro γ hγ
    apply (hclose γ).mp
    simpa only [z, Submodule.coe_zero] using (hE γ hγ).1
  have hcardES : E.card ≤ S.card := Finset.card_le_card hES
  have hS : S.card = a := by simp [S]
  omega

/-! ### MCA from curve decodability -/

open scoped NNReal ProbabilityTheory in
omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open Classical in
private theorem curve_fixed_stack_bad_set_card_le_a
    (C : ModuleCode ι F A) (δ : ℝ≥0) (hδlt : δ < 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) :
    (Finset.univ.filter fun γ : F =>
      IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)).card ≤ a := by
  let B := Finset.univ.filter fun γ : F =>
    IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)
  let w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.1 u :=
    fun γ => Classical.choice
      (is_mca_curve_bad_witness_nonempty C δ hδlt.le ℓ γ.1 u
        (Finset.mem_filter.mp γ.2).2)
  change B.card ≤ a
  cases subsingleton_or_nontrivial C with
  | inl hsub =>
      let : Subsingleton C := hsub
      exact curve_subsingleton_bad_set_card_le_a C δ hδlt ℓ hℓ a b hbe hcd u B w
  | inr hnon =>
      let : Nontrivial C := hnon
      exact curve_nontrivial_bad_set_card_le_a C δ ℓ hℓ a b hbe hcd u B w

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- With at least `ℓ (⌊δ n⌋ + 1) + 1` aligned challenges, curve decodability bounds
MCA by `a / |F|` for any finite field, including when `n ≥ |F|`. -/
theorem IsCurveDecodable.mcaError_le_of_mul_floor_add_one_any_field
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hδ_lt : δ < 1)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b) :
    mcaError (univariatePowersGenerator F ℓ) C (δ : ℝ)
        ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  classical
  unfold mcaError
  refine iSup_le fun u => ?_
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_div_right
  exact_mod_cast (curve_fixed_stack_bad_set_card_le_a C δ hδ_lt ℓ hℓ a b hbe hcd u)

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Line decodability at `⌊δ n⌋ + 2` aligned challenges suffices over any finite field. -/
theorem IsLineDecodable.mcaError_le_of_floor_add_two_any_field
    (C : ModuleCode ι F A) (δ : ℝ≥0) (a b : ℕ) (hδ : δ < 1)
    (hbe : Nat.floor (δ * Fintype.card ι) + 2 ≤ b)
    (h : IsLineDecodable (F := F) (C : Set (ι → A)) δ a b) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  rw [← univariatePowersGenerator_one_eq_affineLineGenerator]
  exact IsCurveDecodable.mcaError_le_of_mul_floor_add_one_any_field C δ 1 le_rfl a b hδ (by omega)
    ((isCurveDecodable_one_iff _ δ a b).mpr h)

end

end CodingTheory
