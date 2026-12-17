/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.EvenDirectionDescent
import ArkLib.Data.CodingTheory.ProximityGap.DescentKernelLemma

/-!
# The even-direction incidence collapse holds in the full-fibre band

`EvenDirectionDescent.lean` proves the forward lift of bad scalars along the squaring map and
names the reverse inclusion `EvenDirectionIncidenceCollapse` as an open `Prop`. The reverse
inclusion is false in general (no-go map item K6: `n = 16`, `k = 2`, `p = 97`).

This file proves the reverse inclusion in the range where it is true: whenever every witness
set `S` of the cover contains at least `2k` points `i` whose antipode `neg i` also lies in `S`.
On a domain closed under negation this holds as soon as `2 |S| ≥ |ι| + 2k`, that is, for error
counts up to half the minimum distance of `RS[domain, 2k]`.

Proof. Write the explaining polynomial `P` of degree `< 2k` as `e(X²) + X·o(X²)`. At a point `x`
whose antipode is also a witness, `P(x)` and `P(-x)` are both equal to the same value of the
pulled-back word, so `2x·o(x²) = 0`. The polynomial `X·o(X²)` of degree `< 2k` then has `2k`
distinct roots and vanishes, so `P = e(X²)` and `e` explains the line on the image of `S`.

The statements are about the real `explainableScalars` and the real `ReedSolomon.code`.
-/

open Finset Polynomial
open scoped NNReal ENNReal

namespace ProximityGap.FarCosetExplosion

variable {ι ι' : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype ι'] [Nonempty ι'] [DecidableEq ι']
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- For an injective map `neg` of a finite type, a set `S` contains at least `2|S| - |ι|` points
whose image under `neg` is again in `S`. -/
theorem card_add_card_le_card_add_card_filter_neg_mem (neg : ι → ι)
    (hinj : Function.Injective neg) (S : Finset ι) :
    S.card + S.card ≤ Fintype.card ι + (S.filter (fun i => neg i ∈ S)).card := by
  classical
  have hsplit : (S.filter (fun i => neg i ∈ S)).card
      + (S.filter (fun i => ¬ neg i ∈ S)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun i => neg i ∈ S)
  have himg : ((S.filter (fun i => ¬ neg i ∈ S)).image neg) ⊆ Sᶜ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2
  have hcard : (S.filter (fun i => ¬ neg i ∈ S)).card ≤ Sᶜ.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card himg
  have hcompl : Sᶜ.card + S.card = Fintype.card ι := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ S
    omega
  omega

open Classical in
/-- **Reverse even-direction collapse in the full-fibre band.** Let `f` realize squaring on the
domains and `neg` realize negation on the cover. If every witness set of the cover contains at
least `2k` points whose antipode is also a witness, and images of witness sets meet the base
budget, then every bad scalar of the pulled-back line against `RS[domain, 2k]` is a bad scalar
of the base line against `RS[domain', k]`. -/
theorem evenDirectionIncidenceCollapse_of_fullFibres
    (domain : ι ↪ F) (domain' : ι' ↪ F) (k : ℕ) (f : ι → ι')
    (hf : ∀ i, domain' (f i) = (domain i) ^ 2)
    (neg : ι → ι) (hneg : ∀ i, domain (neg i) = - domain i)
    (h2 : (2 : F) ≠ 0)
    (δ δ' : ℝ≥0) (u₀' u₁' : ι' → F)
    (hfull : ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      2 * k ≤ (S.filter (fun i => neg i ∈ S)).card)
    (hbudget' : ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      (((S.image f).card : ℝ≥0) ≥ (1 - δ') * Fintype.card ι')) :
    EvenDirectionIncidenceCollapse domain domain' k f δ δ' u₀' u₁' := by
  classical
  intro γ hγ
  simp only [explainableScalars, mem_filter, mem_univ, true_and] at hγ ⊢
  obtain ⟨S, hS, w, hwC, hw⟩ := hγ
  have hwC' : w ∈ ReedSolomon.code domain (2 * k) := hwC
  rw [ReedSolomon.mem_code_iff_exists_polynomial] at hwC'
  obtain ⟨P, hPdeg, rfl⟩ := hwC'
  have hfneg : ∀ i, f (neg i) = f i := by
    intro i
    apply domain'.injective
    rw [hf, hf, hneg, neg_sq]
  -- values of `P` at witness points
  have hval : ∀ i ∈ S, P.eval (domain i) = u₀' (f i) + γ • u₁' (f i) := by
    intro i hi
    have := hw i hi
    simpa [ReedSolomon.evalOnPoints] using this
  -- an even polynomial `e` of degree `< k` with `P = e(X²)`
  obtain ⟨e, hedeg, hPe⟩ : ∃ e : F[X], e.degree < (k : WithBot ℕ) ∧
      ∀ x : F, P.eval x = e.eval (x ^ 2) := by
    rcases eq_or_ne P 0 with rfl | hP0
    · exact ⟨0, by simpa using WithBot.bot_lt_coe k, by simp⟩
    · have hPnd : P.natDegree < 2 * k :=
        (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr (by exact_mod_cast hPdeg)
      obtain ⟨e, o, he, ho, rfl⟩ := DescentKernel.exists_glue_decomposition hPnd
      have ho0 : o = 0 := by
        have hglue : DescentKernel.glue 0 o = 0 := by
          apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
            (DescentKernel.glue 0 o) ((S.filter (fun i => neg i ∈ S)).image domain)
          · intro x hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hiS, hnS⟩ := Finset.mem_filter.mp hi
            have h1 := hval i hiS
            have h3 := hval (neg i) hnS
            rw [hfneg i, hneg i] at h3
            rw [DescentKernel.glue_eval] at h1 h3 ⊢
            rw [neg_sq] at h3
            have h4 : (2 : F) * (domain i * o.eval (domain i ^ 2)) = 0 := by
              linear_combination h1 - h3
            have h5 := (mul_eq_zero.mp h4).resolve_left h2
            simpa using h5
          · have hk : 0 < k := by omega
            have hlt : (DescentKernel.glue 0 o).natDegree < 2 * k :=
              DescentKernel.glue_natDegree_lt (by simpa using hk) ho
            rw [Finset.card_image_of_injective _ domain.injective]
            exact lt_of_lt_of_le hlt (hfull S hS)
        exact (DescentKernel.eq_zero_of_glue_eq_zero hglue).2
      subst ho0
      refine ⟨e, lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast he), ?_⟩
      intro x
      simp [DescentKernel.glue_eval]
  refine ⟨S.image f, hbudget' S hS, ReedSolomon.evalOnPoints domain' e, ?_, ?_⟩
  · show ReedSolomon.evalOnPoints domain' e ∈ ReedSolomon.code domain' k
    rw [ReedSolomon.mem_code_iff_exists_polynomial]
    exact ⟨e, hedeg, rfl⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have h1 := hval i hi
    rw [hPe, ← hf i] at h1
    simpa [ReedSolomon.evalOnPoints] using h1

open Classical in
/-- **Exact even-direction incidence identity in the full-fibre band.** Under the hypotheses of
`evenDirectionIncidenceCollapse_of_fullFibres` and the forward budget transport, the bad-scalar
set of the pulled-back line against `RS[domain, 2k]` equals the bad-scalar set of the base line
against `RS[domain', k]`. -/
theorem explainableScalars_sq_pullback_eq_of_fullFibres
    (domain : ι ↪ F) (domain' : ι' ↪ F) (k : ℕ) (f : ι → ι')
    (hf : ∀ i, domain' (f i) = (domain i) ^ 2)
    (neg : ι → ι) (hneg : ∀ i, domain (neg i) = - domain i)
    (h2 : (2 : F) ≠ 0)
    (δ δ' : ℝ≥0) (u₀' u₁' : ι' → F)
    (hbudget : ∀ S' : Finset ι', ((S'.card : ℝ≥0) ≥ (1 - δ') * Fintype.card ι') →
      (((Finset.univ.filter (fun i : ι => f i ∈ S')).card : ℝ≥0)
        ≥ (1 - δ) * Fintype.card ι))
    (hfull : ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      2 * k ≤ (S.filter (fun i => neg i ∈ S)).card)
    (hbudget' : ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      (((S.image f).card : ℝ≥0) ≥ (1 - δ') * Fintype.card ι')) :
    explainableScalars (F := F) (ReedSolomon.code domain (2 * k) : Set (ι → F)) δ
        (u₀' ∘ f) (u₁' ∘ f)
      = explainableScalars (F := F) (ReedSolomon.code domain' k : Set (ι' → F)) δ' u₀' u₁' :=
  explainableScalars_sq_pullback_eq_of_collapse domain domain' k f hf δ δ' u₀' u₁' hbudget
    (evenDirectionIncidenceCollapse_of_fullFibres domain domain' k f hf neg hneg h2 δ δ'
      u₀' u₁' hfull hbudget')

omit [Fintype F] [DecidableEq F] in
/-- The full-fibre hypothesis follows from a cardinality inequality: if every witness set has
`2|S| ≥ |ι| + 2k`, it contains `2k` points whose antipode is also a witness. -/
theorem fullFibres_of_two_mul_card_ge
    (domain : ι ↪ F) (k : ℕ)
    (neg : ι → ι) (hneg : ∀ i, domain (neg i) = - domain i)
    (δ : ℝ≥0)
    (hcard : ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      Fintype.card ι + 2 * k ≤ 2 * S.card) :
    ∀ S : Finset ι, ((S.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι) →
      2 * k ≤ (S.filter (fun i => neg i ∈ S)).card := by
  intro S hS
  have hinj : Function.Injective neg := by
    intro i j hij
    apply domain.injective
    have := congrArg domain hij
    rw [hneg, hneg] at this
    exact neg_injective this
  have h1 := card_add_card_le_card_add_card_filter_neg_mem neg hinj S
  have h2 := hcard S hS
  omega

end ProximityGap.FarCosetExplosion

-- Axiom audit: must report only `[propext, Classical.choice, Quot.sound]` (no `sorryAx`).
#print axioms ProximityGap.FarCosetExplosion.card_add_card_le_card_add_card_filter_neg_mem
#print axioms ProximityGap.FarCosetExplosion.evenDirectionIncidenceCollapse_of_fullFibres
#print axioms ProximityGap.FarCosetExplosion.explainableScalars_sq_pullback_eq_of_fullFibres
#print axioms ProximityGap.FarCosetExplosion.fullFibres_of_two_mul_card_ge
