/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.JohnsonListBound
import ArkLib.Extensions.Data.CodingTheory.ListDecodability
import ArkLib.Data.CodingTheory.ProximityGap.JohnsonSplitSupply
import ArkLib.Data.CodingTheory.InterleavedCode
import ArkLib.Compatibility.ListSize

/-!
# Grand List-Decoding box (ABF26 Challenge 2): the provable floor, machine-checked

Lane `grand-ld-box` (2026-09-06).  ABF26 (ePrint 2026/680, rev. 3) Challenge 2 asks, for a
smooth-domain Reed–Solomon code `C` and a constant `m`, for the largest `δ` with

  `|Λ(C^{≡m}, δ)| ≤ ε*·|F|`,   `ε* = 2^{-128}`,

where (Definition 2.8) `|Λ(C', δ)| = max_f |{g ∈ C' : Δ(f, g) ≤ δ}|` is the **maximum list
size** and (Definition 2.9) `C^{≡m}` is the `m`-interleaved code: words are `m × n` matrices
whose rows are codewords, the alphabet is `F^m`, and a column is an error as soon as one row
disagrees.  This file pins, axiom-clean, everything about that quantity that is provable by a
complete argument today:

* `interleave` — ABF26 Definition 2.9 as a set of words over the alphabet `κ → F`
  (`interleave_eq_interleavedCodeSet` identifies it with ArkLib's `Code.interleavedCodeSet`).
* `Lambda_le_Lambda_interleave` — the lower sandwich `|Λ(C, δ)| ≤ |Λ(C^{≡m}, δ)|` (`m ≥ 1`):
  every list-size **lower** bound for the base code (Elias, [KKH26] Cor. C.6/C.7) is a
  **ceiling** for Challenge 2.
* `Lambda_interleave_le_pow` — the upper sandwich `|Λ(C^{≡m}, δ)| ≤ |Λ(C, δ)|^m`.
* `Lambda_interleave_le` — **the `m`-independent Johnson bound**: if distinct codewords of `C`
  agree on at most `b` coordinates and `n·b < a²`, then for every `κ`
  `|Λ(C^{≡κ}, δ)| ≤ n² / (a² − n·b)` whenever `δ·n + a ≤ n`.  The point is that two distinct
  interleaved codewords differ in some row, so their **column** agreement is at most the
  row agreement `b` — the second-moment (Johnson) argument goes through verbatim on the
  alphabet `κ → F`, with the same constants as for the base code, for every interleaving
  parameter.  This is ABF26 Theorem 3.2 / Corollary 3.3 for `C^{≡m}` without any `m`-loss.
* `Lambda_rs_interleave_le` — the Reed–Solomon instantiation (`b = k − 1`, any injective
  evaluation domain — smoothness is not used).
* `prize_rate_half`, `prize_rate_quarter`, `prize_rate_eighth`, `prize_rate_sixteenth` —
  the four prize rates at `n = 2^30`: exact finite-Johnson radii with explicit list caps
  `≤ 2^31`, hence `2^128 · |Λ(C^{≡m}, δ_J)| ≤ |F|` as soon as `|F| ≥ 2^159`
  (`prize_rate_half_budget` states the end-to-end budget form).

  | rate | `k` | `a_J` | `δ_J = 1 − a_J/n` | cap `n²/(a_J² − n(k−1))` |
  |---|---|---|---|---|
  | 1/2  | 2^29 | 759250125 | 314491699/2^30 ≈ 0.2928932 | 1064726030 < 2^30 |
  | 1/4  | 2^28 | 2^29      | 1/2                        | 2^30 |
  | 1/8  | 2^27 | 379625062 | 694116762/2^30 ≈ 0.6464466 | 1655569210 < 2^31 |
  | 1/16 | 2^26 | 2^28      | 3/4                        | 2^30 |

**Honest scope.**  These are the Johnson-radius floors `δ*_LD ≥ 1 − √ρ − O(1/n)`, valid for
every constant `m` and every field with `|F| ≥ 2^159`.  Nothing here goes beyond the Johnson
radius; the entire window `(1 − √ρ, 1 − ρ)` of Challenge 2 is open (see the KB note
`docs/kb/deltastar-fable-grand-ld-box-2026-09-06.md` for the per-route analysis: the
hidden-derivative/Kopparty route yields lists `q^{O(d)} > ε*·q`, [Jo26] and PR #122 bound
bad parameters rather than lists, and the LD⇒MCA transfer T5.1 runs the wrong way).  Nothing
here is a closure.  Axiom-clean (`propext`, `Classical.choice`, `Quot.sound`).

**Which `Lambda` (port note, 2026-12-16).**  Sections 2–5 are stated, exactly as in the
2026-09-06 original, for `ListDecodable.Lambda` (`Set.ncard`-based, the list size used by
`GrandChallenges.lean`).  On the restructured `main` that API lives in
`ArkLib.Extensions.Data.CodingTheory.ListDecodability`; the canonical
`ArkLib.Data.CodingTheory.ListDecodability` now defines the `Set.encard`-based `Code.Lambda`.
The port changed only that import: no statement of sections 1–5 was altered.  Over a finite
alphabet the two list sizes are equal (`codeLambda_interleave_eq`, from
`ProximityPrize.Compatibility.legacyLambda_eq_canonical`), and section 6 restates the general
Johnson bound, its Reed–Solomon instance and the rate-1/2 budget for `Code.Lambda`; every
other bound transfers by the same one-line rewrite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset ListDecodable
open scoped NNReal

namespace ArkLib.ProximityGap.Frontier.GrandLDBox

/-! ## 1. ABF26 Definition 2.9: the interleaved code as a code over the alphabet `κ → F` -/

section Interleave

variable {ι : Type*} [Fintype ι]
variable {F : Type*}
variable {κ : Type*} [Fintype κ]

/-- **ABF26 Definition 2.9.**  The `κ`-interleaved code of `C ⊆ F^ι`: words `ι → (κ → F)`
(an `|ι|`-vector of columns in `F^κ`) all of whose rows `fun i => V i j` lie in `C`. -/
def interleave (C : Set (ι → F)) (κ : Type*) : Set (ι → κ → F) :=
  {V | ∀ j : κ, (fun i => V i j) ∈ C}

lemma mem_interleave {C : Set (ι → F)} {V : ι → κ → F} :
    V ∈ interleave C κ ↔ ∀ j : κ, (fun i => V i j) ∈ C := Iff.rfl

/-- `interleave` is ArkLib's `Code.interleavedCodeSet` (rows = transposed columns). -/
lemma interleave_eq_interleavedCodeSet (C : Set (ι → F)) :
    interleave C κ = Code.interleavedCodeSet (κ := κ) C := by
  ext V
  exact Iff.rfl

end Interleave

/-! ## 2. Distance ↔ column-agreement bridge for `closeCodewordsRel` -/

section Bridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [DecidableEq A]

/-- Membership in the relative Hamming ball, stated with the ambient `DecidableEq A` instance
(the definition of `relHammingBall` uses a classical instance; this lemma absorbs the
`Subsingleton` transport once, so downstream proofs never see it). -/
lemma mem_relHammingBall_iff {y x : ι → A} {r : ℝ} :
    x ∈ relHammingBall y r ↔ (hammingDist y x : ℝ) / (Fintype.card ι : ℝ) ≤ r := by
  rw [relHammingBall, Set.mem_setOf_eq]
  have heq : ((Code.relHammingDist y x : ℚ≥0) : ℝ)
      = (hammingDist y x : ℝ) / (Fintype.card ι : ℝ) := by
    simp only [Code.relHammingDist]
    push_cast
    ring
  constructor
  · intro h
    rw [← heq]
    convert h using 3
  · intro h
    rw [← heq] at h
    convert h using 3

/-- A word of `Λ(C, δ, f)` agrees with `f` on at least `a` coordinates whenever
`δ·n + a ≤ n`.  Generic in the alphabet `A` (used below with `A := κ → F`). -/
lemma agree_ge_of_mem_closeCodewordsRel {C : Set (ι → A)} {f c : ι → A} {δ : ℝ} {a : ℕ}
    (hn : 0 < Fintype.card ι)
    (hδ : δ * Fintype.card ι + a ≤ Fintype.card ι)
    (hc : c ∈ closeCodewordsRel C f δ) :
    a ≤ (univ.filter fun x => c x = f x).card := by
  obtain ⟨-, hball⟩ := hc
  rw [mem_relHammingBall_iff] at hball
  have hcf : (hammingDist f c : ℝ) / (Fintype.card ι : ℝ) ≤ δ := hball
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h1 : (hammingDist f c : ℝ) ≤ δ * Fintype.card ι := (div_le_iff₀ hnR).mp hcf
  have h2 : (hammingDist f c : ℝ) + a ≤ Fintype.card ι := by linarith
  have h3 : hammingDist f c + a ≤ Fintype.card ι := by exact_mod_cast h2
  have h4 := ArkLib.JohnsonList.agree_card_add_hammingDist c f
  rw [hammingDist_comm c f] at h4
  omega

end Bridge

/-! ## 3. The `m`-independent Johnson bound for `C^{≡κ}` -/

section Johnson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Row-to-column agreement.**  Two distinct interleaved codewords differ in some row `j`;
their column-agreement set is contained in the row-`j` agreement set. -/
lemma exists_row_ne_of_ne {V W : ι → κ → F} (hne : V ≠ W) :
    ∃ j : κ, (fun i => V i j) ≠ (fun i => W i j) := by
  by_contra hall
  apply hne
  funext i j
  by_contra hij
  exact hall ⟨j, fun h => hij (congrFun h i)⟩

/-- **Finset form of the interleaved Johnson bound.**  If distinct codewords of `C` agree on
at most `b` coordinates and `n·b < a²`, then any list `L` of interleaved codewords each
agreeing with the interleaved word `f` on at least `a` columns has `|L| ≤ n²/(a² − n·b)`.
The bound does not depend on `κ`. -/
theorem interleave_list_card_le (C : Set (ι → F)) (b : ℕ)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (univ.filter fun x => c x = c' x).card ≤ b)
    (f : ι → κ → F) (a : ℕ) (hgap : Fintype.card ι * b < a ^ 2)
    (L : Finset (ι → κ → F))
    (hL : ∀ V ∈ L, V ∈ interleave C κ ∧ a ≤ (univ.filter fun x => V x = f x).card) :
    L.card ≤ Fintype.card ι ^ 2 / (a ^ 2 - Fintype.card ι * b) := by
  refine ArkLib.JohnsonList.johnson_list_bound_div f L a b (fun V hV => (hL V hV).2) ?_ hgap
  intro V hV W hW hne
  obtain ⟨j, hj⟩ := exists_row_ne_of_ne hne
  calc (univ.filter fun x => V x = W x).card
      ≤ (univ.filter fun x => V x j = W x j).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hx]
    _ ≤ b := hpair _ ((hL V hV).1 j) _ ((hL W hW).1 j) hj

variable [Fintype F]

/-- **The `m`-independent Johnson bound on `|Λ(C^{≡κ}, δ)|` (ABF26 Thm 3.2 for interleaved
codes, no `m`-loss).**  If distinct codewords of `C` agree on at most `b` coordinates,
`n·b < a²`, and `δ·n + a ≤ n`, then for every finite interleaving index `κ`
`|Λ(C^{≡κ}, δ)| ≤ n² / (a² − n·b)`. -/
theorem Lambda_interleave_le (C : Set (ι → F)) (b : ℕ)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (univ.filter fun x => c x = c' x).card ≤ b)
    (a : ℕ) (hgap : Fintype.card ι * b < a ^ 2) (δ : ℝ)
    (hn : 0 < Fintype.card ι)
    (hδ : δ * Fintype.card ι + a ≤ Fintype.card ι) :
    Lambda (interleave C κ) δ
      ≤ ((Fintype.card ι ^ 2 / (a ^ 2 - Fintype.card ι * b) : ℕ) : ℕ∞) := by
  refine Lambda_le_of_forall_ncard_le fun f => ?_
  classical
  set L : Finset (ι → κ → F) := univ.filter
    (fun V => V ∈ interleave C κ ∧ a ≤ (univ.filter fun x => V x = f x).card) with hL
  have hsub : closeCodewordsRel (interleave C κ) f δ ⊆ (↑L : Set (ι → κ → F)) := by
    intro V hV
    rw [Finset.mem_coe, hL, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hV.1, agree_ge_of_mem_closeCodewordsRel hn hδ hV⟩
  have hfin : (closeCodewordsRel (interleave C κ) f δ).ncard ≤ L.card := by
    rw [← Set.ncard_coe_finset L]
    exact Set.ncard_le_ncard hsub L.finite_toSet
  have hLb : L.card ≤ Fintype.card ι ^ 2 / (a ^ 2 - Fintype.card ι * b) :=
    interleave_list_card_le C b hpair f a hgap L
      (fun V hV => (Finset.mem_filter.mp hV).2)
  exact_mod_cast hfin.trans hLb

end Johnson

/-! ## 4. The sandwich `|Λ(C, δ)| ≤ |Λ(C^{≡m}, δ)| ≤ |Λ(C, δ)|^m` (ABF26, after Def. 2.9) -/

section Sandwich

variable {ι : Type*} [Fintype ι]
variable {F : Type*} [Fintype F]
variable {κ : Type*} [Fintype κ]

/-- **Lower sandwich.**  Embedding `g ↦ (g, …, g)` (constant columns) shows
`|Λ(C, δ)| ≤ |Λ(C^{≡κ}, δ)|` for nonempty `κ`.  Consequently every list-size *lower* bound
for the base code is a *ceiling* for Challenge 2. -/
theorem Lambda_le_Lambda_interleave [Nonempty κ] (C : Set (ι → F)) (δ : ℝ) :
    Lambda C δ ≤ Lambda (interleave C κ) δ := by
  classical
  refine iSup_le fun f => ?_
  refine le_iSup_of_le (fun i (_ : κ) => f i) ?_
  refine ENat.coe_le_coe.mpr ?_
  refine Set.ncard_le_ncard_of_injOn (fun g : ι → F => fun i (_ : κ) => g i) ?_ ?_
    (Set.toFinite _)
  · intro g hg
    obtain ⟨hgC, hgd⟩ := hg
    refine ⟨fun _ => hgC, ?_⟩
    beta_reduce
    rw [mem_relHammingBall_iff] at hgd ⊢
    have hd : hammingDist (fun i (_ : κ) => f i) (fun i (_ : κ) => g i) = hammingDist f g := by
      unfold hammingDist
      congr 1
      apply Finset.filter_congr
      intro i _
      constructor
      · intro h hfg
        apply h
        funext _
        exact hfg
      · intro h hfg
        apply h
        exact congrFun hfg (Classical.arbitrary κ)
    rw [hd]
    exact hgd
  · intro g _ g' _ h
    funext i
    exact congrFun (congrFun h i) (Classical.arbitrary κ)

/-- **Upper sandwich.**  Projecting an interleaved list to its rows injects it into the
product of the row lists, so `|Λ(C^{≡κ}, δ)| ≤ ℓ^{|κ|}` whenever `|Λ(C, δ)| ≤ ℓ`. -/
theorem Lambda_interleave_le_pow (C : Set (ι → F)) (δ : ℝ) {ℓ : ℕ}
    (hℓ : Lambda C δ ≤ (ℓ : ℕ∞)) :
    Lambda (interleave C κ) δ ≤ ((ℓ ^ Fintype.card κ : ℕ) : ℕ∞) := by
  classical
  refine Lambda_le_of_forall_ncard_le fun f => ?_
  refine ENat.coe_le_coe.mpr ?_
  -- the product of the row lists
  set T : Finset (κ → ι → F) :=
    Fintype.piFinset (fun j => (closeCodewordsRel C (fun i => f i j) δ).toFinset) with hT
  have hrow : ∀ j, ((closeCodewordsRel C (fun i => f i j) δ).toFinset).card ≤ ℓ := by
    intro j
    have h1 : ((closeCodewordsRel C (fun i => f i j) δ).ncard : ℕ∞) ≤ Lambda C δ :=
      le_iSup (fun g : ι → F => ((closeCodewordsRel C g δ).ncard : ℕ∞)) (fun i => f i j)
    have h2 := ENat.coe_le_coe.mp (h1.trans hℓ)
    rw [Set.ncard_eq_toFinset_card'] at h2
    exact h2
  have hTcard : T.card ≤ ℓ ^ Fintype.card κ := by
    rw [hT, Fintype.card_piFinset]
    calc (∏ j, ((closeCodewordsRel C (fun i => f i j) δ).toFinset).card)
        ≤ ∏ _j : κ, ℓ := Finset.prod_le_prod' (fun j _ => hrow j)
      _ = ℓ ^ Fintype.card κ := by simp
  have hinj : (closeCodewordsRel (interleave C κ) f δ).ncard ≤ T.card := by
    rw [← Set.ncard_coe_finset T]
    refine Set.ncard_le_ncard_of_injOn (fun V : ι → κ → F => fun j i => V i j) ?_ ?_
      (Set.toFinite _)
    · intro V hV
      obtain ⟨hVC, hVd⟩ := hV
      rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
      intro j
      rw [Set.mem_toFinset]
      refine ⟨hVC j, ?_⟩
      rw [mem_relHammingBall_iff] at hVd ⊢
      have hd : hammingDist (fun i => f i j) (fun i => V i j) ≤ hammingDist f V := by
        unfold hammingDist
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h
        apply hi
        exact congrFun h j
      have hdR : (hammingDist (fun i => f i j) (fun i => V i j) : ℝ) ≤ (hammingDist f V : ℝ) := by
        exact_mod_cast hd
      have hnR : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      calc (hammingDist (fun i => f i j) (fun i => V i j) : ℝ) / (Fintype.card ι : ℝ)
          ≤ (hammingDist f V : ℝ) / (Fintype.card ι : ℝ) :=
            div_le_div_of_nonneg_right hdR hnR
        _ ≤ δ := hVd
    · intro V _ W _ h
      funext i j
      exact congrFun (congrFun h j) i
  exact hinj.trans hTcard

end Sandwich

/-! ## 5. Reed–Solomon instantiation and the four prize rates at `n = 2^30` -/

section RS

open ProximityGap.SpikeFloor ProximityGap.Ownership

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Interleaved Reed–Solomon Johnson bound** (any injective evaluation domain, any `κ`):
if `n·(k−1) < a²` and `δ·n + a ≤ n` then `|Λ(RS[F, dom, k]^{≡κ}, δ)| ≤ n²/(a² − n(k−1))`. -/
theorem Lambda_rs_interleave_le {n : ℕ} [NeZero n] (dom : Fin n ↪ F) {k a : ℕ}
    (hk : 1 ≤ k) (hgap : n * (k - 1) < a ^ 2) (δ : ℝ)
    (hδ : δ * n + a ≤ n) :
    Lambda (interleave ((rsCode dom k : Submodule F (Fin n → F)) : Set (Fin n → F)) κ) δ
      ≤ ((n ^ 2 / (a ^ 2 - n * (k - 1)) : ℕ) : ℕ∞) := by
  have hn : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hpair : ∀ c ∈ ((rsCode dom k : Submodule F (Fin n → F)) : Set (Fin n → F)),
      ∀ c' ∈ ((rsCode dom k : Submodule F (Fin n → F)) : Set (Fin n → F)),
      c ≠ c' → (univ.filter fun x => c x = c' x).card ≤ k - 1 := by
    intro c hc c' hc' hne
    have h := rsCode_pairwise_agreeSet_card_le dom hk hc hc' hne
    simpa [agreeSet] using h
  have h := Lambda_interleave_le (κ := κ)
    ((rsCode dom k : Submodule F (Fin n → F)) : Set (Fin n → F)) (k - 1) hpair a
    (by simpa [Fintype.card_fin] using hgap) δ hn (by simpa [Fintype.card_fin] using hδ)
  simpa [Fintype.card_fin] using h

/-- **Rate 1/2, `n = 2^30`, `k = 2^29`:** at `δ_J = 314491699/2^30 ≈ 0.29289322` (the exact
finite Johnson radius, agreement `a_J = 759250125`), for every `κ`,
`|Λ(C^{≡κ}, δ_J)| ≤ 1064726030 < 2^30`. -/
theorem prize_rate_half (dom : Fin (2 ^ 30) ↪ F) :
    Lambda (interleave ((rsCode dom (2 ^ 29) : Submodule F (Fin (2 ^ 30) → F)) :
      Set (Fin (2 ^ 30) → F)) κ) (314491699 / 2 ^ 30) ≤ (1064726030 : ℕ∞) := by
  refine le_trans (Lambda_rs_interleave_le (κ := κ) dom (k := 2 ^ 29) (a := 759250125)
    (by norm_num) (by norm_num) (314491699 / 2 ^ 30) (by norm_num)) ?_
  norm_num

/-- **Rate 1/4, `n = 2^30`, `k = 2^28`:** at `δ = 1/2` exactly (`a = 2^29`),
`|Λ(C^{≡κ}, 1/2)| ≤ 2^30`. -/
theorem prize_rate_quarter (dom : Fin (2 ^ 30) ↪ F) :
    Lambda (interleave ((rsCode dom (2 ^ 28) : Submodule F (Fin (2 ^ 30) → F)) :
      Set (Fin (2 ^ 30) → F)) κ) (1 / 2) ≤ ((2 ^ 30 : ℕ) : ℕ∞) := by
  refine le_trans (Lambda_rs_interleave_le (κ := κ) dom (k := 2 ^ 28) (a := 2 ^ 29)
    (by norm_num) (by norm_num) (1 / 2) (by norm_num)) ?_
  norm_num

/-- **Rate 1/8, `n = 2^30`, `k = 2^27`:** at `δ_J = 694116762/2^30 ≈ 0.64644661`
(`a_J = 379625062`), `|Λ(C^{≡κ}, δ_J)| ≤ 1655569210 < 2^31`. -/
theorem prize_rate_eighth (dom : Fin (2 ^ 30) ↪ F) :
    Lambda (interleave ((rsCode dom (2 ^ 27) : Submodule F (Fin (2 ^ 30) → F)) :
      Set (Fin (2 ^ 30) → F)) κ) (694116762 / 2 ^ 30) ≤ (1655569210 : ℕ∞) := by
  refine le_trans (Lambda_rs_interleave_le (κ := κ) dom (k := 2 ^ 27) (a := 379625062)
    (by norm_num) (by norm_num) (694116762 / 2 ^ 30) (by norm_num)) ?_
  norm_num

/-- **Rate 1/16, `n = 2^30`, `k = 2^26`:** at `δ = 3/4` exactly (`a = 2^28`),
`|Λ(C^{≡κ}, 3/4)| ≤ 2^30`. -/
theorem prize_rate_sixteenth (dom : Fin (2 ^ 30) ↪ F) :
    Lambda (interleave ((rsCode dom (2 ^ 26) : Submodule F (Fin (2 ^ 30) → F)) :
      Set (Fin (2 ^ 30) → F)) κ) (3 / 4) ≤ ((2 ^ 30 : ℕ) : ℕ∞) := by
  refine le_trans (Lambda_rs_interleave_le (κ := κ) dom (k := 2 ^ 26) (a := 2 ^ 28)
    (by norm_num) (by norm_num) (3 / 4) (by norm_num)) ?_
  norm_num

/-- **better.codes profile shape (`n = 2^18`, rate 1/2, `k = 2^17`):** at
`δ_J = 76780/2^18 ≈ 0.29289246` (`a_J = 185364`), `|Λ(C^{≡κ}, δ_J)| ≤ 204356 < 2^18`, so the
budget holds for `|F| ≥ 2^146` (the koalaIRS12 field has `|F| = (2^31 − 2^24 + 1)^6 ≈ 2^186`).
Compare PR #122's *MCA* certificate at `307163/2^20 ≈ 0.29293` (a different quantity). -/
theorem koala_rate_half (dom : Fin (2 ^ 18) ↪ F) :
    Lambda (interleave ((rsCode dom (2 ^ 17) : Submodule F (Fin (2 ^ 18) → F)) :
      Set (Fin (2 ^ 18) → F)) κ) (76780 / 2 ^ 18) ≤ (204356 : ℕ∞) := by
  refine le_trans (Lambda_rs_interleave_le (κ := κ) dom (k := 2 ^ 17) (a := 185364)
    (by norm_num) (by norm_num) (76780 / 2 ^ 18) (by norm_num)) ?_
  norm_num

/-- **The Challenge-2 budget at rate 1/2, end to end:** for every finite field with
`|F| ≥ 2^158` (in particular every prize field `2^158 ≤ |F| < 2^256`), every injective
domain of size `2^30`, and every interleaving `κ`,
`2^128 · |Λ(RS[F, dom, 2^29]^{≡κ}, 314491699/2^30)| ≤ |F|`, i.e.
`|Λ(C^{≡m}, δ_J)| ≤ 2^{-128}·|F|`. -/
theorem prize_rate_half_budget (dom : Fin (2 ^ 30) ↪ F) (hF : 2 ^ 158 ≤ Fintype.card F) :
    (2 ^ 128 : ℕ∞) * Lambda (interleave ((rsCode dom (2 ^ 29) :
      Submodule F (Fin (2 ^ 30) → F)) : Set (Fin (2 ^ 30) → F)) κ) (314491699 / 2 ^ 30)
      ≤ (Fintype.card F : ℕ∞) := by
  have h1 := prize_rate_half (κ := κ) dom
  calc (2 ^ 128 : ℕ∞) * Lambda (interleave ((rsCode dom (2 ^ 29) :
        Submodule F (Fin (2 ^ 30) → F)) : Set (Fin (2 ^ 30) → F)) κ) (314491699 / 2 ^ 30)
      ≤ (2 ^ 128 : ℕ∞) * (1064726030 : ℕ∞) := mul_le_mul' le_rfl h1
    _ = ((2 ^ 128 * 1064726030 : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((2 ^ 158 : ℕ) : ℕ∞) := by exact_mod_cast (by norm_num : 2 ^ 128 * 1064726030 ≤ 2 ^ 158)
    _ ≤ (Fintype.card F : ℕ∞) := by exact_mod_cast hF

end RS

/-! ## 6. The same bounds for the canonical `Code.Lambda`

`Code.Lambda` measures point lists by `Set.encard`, `ListDecodable.Lambda` by `Set.ncard`.
The interleaved alphabet `κ → F` is finite here, so the two agree and every bound above
transfers verbatim. -/

section Canonical

open ProximityGap.SpikeFloor ProximityGap.Ownership

/-- Over a finite alphabet the canonical `Code.Lambda` of an interleaved code is the
`ListDecodable.Lambda` used in sections 2–5. -/
theorem codeLambda_interleave_eq {ι : Type*} [Fintype ι] {F : Type*} [Finite F]
    {κ : Type*} [Finite κ] (C : Set (ι → F)) (δ : ℝ) :
    Code.Lambda (interleave C κ) δ = Lambda (interleave C κ) δ :=
  (ProximityPrize.Compatibility.legacyLambda_eq_canonical (interleave C κ) δ).symm

/-- `Lambda_interleave_le` for `Code.Lambda`: the `m`-independent Johnson bound. -/
theorem codeLambda_interleave_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [DecidableEq F] [Fintype F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Set (ι → F)) (b : ℕ)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (univ.filter fun x => c x = c' x).card ≤ b)
    (a : ℕ) (hgap : Fintype.card ι * b < a ^ 2) (δ : ℝ)
    (hn : 0 < Fintype.card ι)
    (hδ : δ * Fintype.card ι + a ≤ Fintype.card ι) :
    Code.Lambda (interleave C κ) δ
      ≤ ((Fintype.card ι ^ 2 / (a ^ 2 - Fintype.card ι * b) : ℕ) : ℕ∞) := by
  rw [codeLambda_interleave_eq]
  exact Lambda_interleave_le C b hpair a hgap δ hn hδ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `Lambda_rs_interleave_le` for `Code.Lambda`. -/
theorem codeLambda_rs_interleave_le {n : ℕ} [NeZero n] (dom : Fin n ↪ F) {k a : ℕ}
    (hk : 1 ≤ k) (hgap : n * (k - 1) < a ^ 2) (δ : ℝ)
    (hδ : δ * n + a ≤ n) :
    Code.Lambda (interleave ((rsCode dom k : Submodule F (Fin n → F)) : Set (Fin n → F)) κ) δ
      ≤ ((n ^ 2 / (a ^ 2 - n * (k - 1)) : ℕ) : ℕ∞) := by
  rw [codeLambda_interleave_eq]
  exact Lambda_rs_interleave_le (κ := κ) dom hk hgap δ hδ

/-- `prize_rate_half_budget` for `Code.Lambda`: the Challenge-2 budget at rate 1/2 and the
finite Johnson radius, for every field with `|F| ≥ 2^158` and every interleaving `κ`. -/
theorem codeLambda_prize_rate_half_budget (dom : Fin (2 ^ 30) ↪ F)
    (hF : 2 ^ 158 ≤ Fintype.card F) :
    (2 ^ 128 : ℕ∞) * Code.Lambda (interleave ((rsCode dom (2 ^ 29) :
      Submodule F (Fin (2 ^ 30) → F)) : Set (Fin (2 ^ 30) → F)) κ) (314491699 / 2 ^ 30)
      ≤ (Fintype.card F : ℕ∞) := by
  rw [codeLambda_interleave_eq]
  exact prize_rate_half_budget (κ := κ) dom hF

end Canonical

end ArkLib.ProximityGap.Frontier.GrandLDBox

-- Axiom audit (expected: propext, Classical.choice, Quot.sound only)
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.interleave_eq_interleavedCodeSet
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.Lambda_interleave_le
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.Lambda_le_Lambda_interleave
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.Lambda_interleave_le_pow
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.Lambda_rs_interleave_le
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.prize_rate_half
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.prize_rate_quarter
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.prize_rate_eighth
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.prize_rate_sixteenth
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.koala_rate_half
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.prize_rate_half_budget
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.codeLambda_interleave_eq
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.codeLambda_interleave_le
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.codeLambda_rs_interleave_le
#print axioms ArkLib.ProximityGap.Frontier.GrandLDBox.codeLambda_prize_rate_half_budget
