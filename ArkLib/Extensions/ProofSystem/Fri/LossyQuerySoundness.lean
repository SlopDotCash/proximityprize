/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoichi Hirai, Pietro Monticone, Aristotle (Harmonic), Alexander Hicks

Adapted from mitschabaude-bot/ArkLib at aed8ce270d7628c3ca2a75967b584947ea40870d.
-/
import ArkLib.ProofSystem.Fri.QuerySoundness
import ArkLib.Extensions.Data.CodingTheory.ProximityGenerator.LossyMca

/-!
# Lossy FRI folding and fixed-trace query soundness

A fold may discard a fraction `loss` of its agreement positions. The single-fold failure
probability is bounded by the lossy MCA error of the powers generator. Along an actual
`FoldTrace`, each fold costs at most that fraction of the initial query domain.
The fixed-trace statement requires lossy safety and a lower bound on the original word's
distance. It does not assume that every prover transcript is safe.
-/

namespace Fri

open Polynomial Domain ProximityGap ReedSolomon LinearCode CoreDefinitions
open CosetFftDomainClass (sqFoldMapGen)
open OracleComp
open scoped BigOperators ProbabilityTheory NNReal

variable {F : Type} [Field F] [DecidableEq F] {n k d : ℕ}

/-- A folding challenge is lossily bad if some large set admits a folded codeword, but agreement
cannot be lifted to the positions above any subset of it missing at most `loss · |L'|` points,
where `L'` is the folded domain. -/
def LossyFoldingAgreementFailure (domain : SmoothCosetFftDomain n F)
    (f : Fin (2 ^ n) → F) (k d : ℕ) (θ loss : ℝ) (α : F) : Prop :=
  ∃ T : Finset (Fin (2 ^ (n - k))),
    (Fintype.card (Fin (2 ^ (n - k))) : ℝ) * (1 - θ) ≤ T.card ∧
    projectedWord (foldWord domain f k α) T ∈
      projectedCodeSubmod (code (domain.subdomain k) d) T ∧
    ∀ T' ⊆ T, (T'.card : ℝ) ≥ T.card - loss * Fintype.card (Fin (2 ^ (n - k))) →
      ¬ ∃ u ∈ code domain (2 ^ k * d),
        ∀ i x, x ∈ T' → domain i ^ (2 ^ k) = domain.subdomain k x → u i = f i

/-- Without loss, the lossy folding failure is the folding failure. -/
theorem lossyFoldingAgreementFailure_zero_iff (domain : SmoothCosetFftDomain n F)
    (f : Fin (2 ^ n) → F) (θ : ℝ) (α : F) :
    LossyFoldingAgreementFailure domain f k d θ 0 α ↔
      FoldingAgreementFailure domain f k d θ α := by
  constructor
  · rintro ⟨T, hT, hfold, hbad⟩
    exact ⟨T, hT, hfold, hbad T subset_rfl (by simp)⟩
  · rintro ⟨T, hT, hfold, hbad⟩
    refine ⟨T, hT, hfold, fun T' hT' hcard ↦ ?_⟩
    rwa [Finset.eq_of_subset_of_card_le hT' (by simpa using hcard)]

/-- The lossy folding bad event is contained in the lossy MCA event for the coefficient words. -/
theorem isLossyMCA_of_lossyFoldingAgreementFailure [Fintype F]
    (domain : SmoothCosetFftDomain n F) (f : Fin (2 ^ n) → F)
    (θ loss : ℝ) (α : F) (h : LossyFoldingAgreementFailure domain f k d θ loss α) :
    IsLossyMCA (fun α (j : Fin (2 ^ k)) ↦ α ^ (j : ℕ)) (code (domain.subdomain k) d) α
      (fun j x ↦ foldWordAuxCoeff domain f k j (domain.subdomain k x)) θ loss := by
  classical
  obtain ⟨T, hT, hfold, hbad⟩ := h
  refine ⟨T, hT, ?_, fun T' hT' hcard ↦ ?_⟩
  · convert hfold using 1
    ext x
    simp only [projectedWord, Set.domRestrict_apply, smul_eq_mul, foldWord,
      foldValue_eq_sum_of_foldAuxCoeff_mul_pow_alpha]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · by_contra! h
    exact hbad T' hT' hcard (exists_codeword_agree_of_coefficients domain f T' h)

/-- FRI's single-fold lossy soundness error is bounded by the lossy MCA error, uniformly over
all agreement sets. -/
theorem lossyFoldingAgreementFailure_prob_le [Fintype F] [SampleableType F]
    (domain : SmoothCosetFftDomain n F) (f : Fin (2 ^ n) → F) (θ loss : ℝ) :
    Pr{let α ←$ᵗ F}[LossyFoldingAgreementFailure domain f k d θ loss α] ≤
      lossyMcaError (fun α (j : Fin (2 ^ k)) ↦ α ^ (j : ℕ))
        (code (domain.subdomain k : Fin (2 ^ (n - k)) ↪ F) d) θ loss := by
  apply le_trans (prEvent_mono _ _ _
    (isLossyMCA_of_lossyFoldingAgreementFailure domain f θ loss))
  exact le_iSup (fun U ↦ Pr{let α ←$ᵗ F}[
    IsLossyMCA (fun α (j : Fin (2 ^ k)) ↦ α ^ (j : ℕ))
      (code (domain.subdomain k : Fin (2 ^ (n - k)) ↪ F) d) α U θ loss]) _

/-- The lossy folding bound stated using the named powers generator. -/
theorem lossyFoldingAgreementFailure_prob_le_powers [Fintype F] [SampleableType F]
    (domain : SmoothCosetFftDomain n F) (f : Fin (2 ^ n) → F) (θ loss : ℝ) :
    Pr{let α ←$ᵗ F}[LossyFoldingAgreementFailure domain f k d θ loss α] ≤
      lossyMcaError (univariatePowersGenerator F (2 ^ k - 1))
        (code (domain.subdomain k : Fin (2 ^ (n - k)) ↪ F) d) θ loss := by
  have h := lossyFoldingAgreementFailure_prob_le (k := k) (d := d) domain f θ loss
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [hm, Nat.add_sub_cancel]
  rw [hm] at h
  exact h

omit [DecidableEq F] in
/-- The positions of `S` that fold into `W` number at most `2 ^ k · |W|`. -/
theorem card_filter_sqFoldMapGen_mem_le {n : ℕ}
    (k : ℕ) (S : Finset (Fin (2 ^ n))) (W : Finset (Fin (2 ^ (n - k)))) :
    (S.filter fun i ↦ sqFoldMapGen (i := k) i ∈ W).card ≤ 2 ^ k * W.card := by
  classical
  refine (card_le_mul_card_sqFoldMapGen_image k _).trans (Nat.mul_le_mul_left _ ?_)
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hi).2

/-- Convert lossy agreement on a large accepting set into a density bound. If every accepting
set of at least `(1 - θ + a) · 2 ^ n` positions agrees with a codeword off at most `b · 2 ^ n` of
its positions, the accepting density is at most `max (1 - θ + a) (1 - δ + b)`. -/
theorem accepting_density_le_of_lossy_agreement {n d : ℕ} (domain : SmoothCosetFftDomain n F)
    (f : Fin (2 ^ n) → F) (S : Finset (Fin (2 ^ n))) (θ δ a b : ℝ)
    (hlift : (2 ^ n : ℝ) * (1 - θ) + a * 2 ^ n ≤ S.card →
      ∃ u ∈ code domain d, ∃ S' ⊆ S, (S.card : ℝ) ≤ S'.card + b * 2 ^ n ∧
        ∀ i ∈ S', u i = f i)
    (hdist : ∀ u ∈ code domain d, δ ≤ (Code.relHammingDist f u : ℝ)) :
    (S.card : ℝ) / 2 ^ n ≤ 1 - min (θ - a) (δ - b) := by
  classical
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  apply (div_le_iff₀ hn).mpr
  by_cases hlarge : (2 ^ n : ℝ) * (1 - θ) + a * 2 ^ n ≤ S.card
  · obtain ⟨u, hu, S', _, hS', hagree⟩ := hlift hlarge
    have hc : S'.card ≤ Code.agree f u := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hagree i hi).symm⟩
    have hsum' : (Code.agree f u : ℝ) + (hammingDist f u : ℝ) = 2 ^ n := by
      exact_mod_cast (show Code.agree f u + hammingDist f u = 2 ^ n by
        simpa only [Fintype.card_fin] using Code.agree_add_hammingDist (u := f) (v := u))
    have hd := hdist u hu
    rw [Code.relHammingDist_coe] at hd
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hd
    have hd' := (le_div_iff₀ hn).mp hd
    have hmin := min_le_right (θ - a) (δ - b)
    have hc' : (S'.card : ℝ) ≤ Code.agree f u := by exact_mod_cast hc
    nlinarith
  · have hmin := min_le_left (θ - a) (δ - b)
    push Not at hlarge
    nlinarith

namespace FoldTrace

variable {domain : SmoothCosetFftDomain n F}

/-- The number of folding steps. -/
def numFolds : {n d : ℕ} → {domain : SmoothCosetFftDomain n F} → FoldTrace domain d → ℕ
  | _, _, _, .terminal _ => 0
  | _, _, _, .step _ _ _ _ tail => tail.numFolds + 1

/-- No folding challenge is lossily bad: every large agreement set of each fold lifts to the
preimage of a subset missing at most a `loss` fraction of the folded domain. -/
def SafeLossy (θ loss : ℝ) : {n d : ℕ} → {domain : SmoothCosetFftDomain n F} →
    FoldTrace domain d → Prop
  | _, _, _, .terminal _ => True
  | _, _, domain, .step (k := k) (d := d) _ _ f α tail =>
      ¬ LossyFoldingAgreementFailure domain f k d θ loss α ∧ tail.SafeLossy θ loss

/-- Without loss, lossy safety is safety. -/
theorem safeLossy_zero_iff (tr : FoldTrace domain d) (θ : ℝ) :
    tr.SafeLossy θ 0 ↔ tr.Safe θ := by
  induction tr with
  | terminal f => exact Iff.rfl
  | step hk hd f α tail ih =>
    simp only [SafeLossy, Safe, lossyFoldingAgreementFailure_zero_iff, ih]

/-- On a lossily safe trace with a valid final word, a large subset `S` of accepting queries
agrees with one original codeword off at most `numFolds · loss · 2 ^ n` of its positions. Every
fold loses `loss` relative to its domain, which is the same fraction of the initial domain. The
size threshold accounts for the losses of all but the outermost fold. -/
theorem exists_codeword_agree_on_lossy (tr : FoldTrace domain d) (θ loss : ℝ)
    (hloss : 0 ≤ loss) (hsafe : tr.SafeLossy θ loss) (hfinal : tr.FinalInCode)
    (S : Finset (Fin (2 ^ n))) (hS : S ⊆ tr.accepting)
    (hlarge : (2 ^ n : ℝ) * (1 - θ) + ((tr.numFolds : ℝ) - 1) * loss * 2 ^ n ≤ S.card) :
    ∃ u ∈ code domain d, ∃ S' ⊆ S, (S.card : ℝ) ≤ S'.card + tr.numFolds * loss * 2 ^ n ∧
      ∀ i ∈ S', u i = tr.initial i := by
  classical
  induction tr with
  | terminal f => exact ⟨f, hfinal, S, subset_rfl, by simp [numFolds], fun _ _ ↦ rfl⟩
  | @step n k d domain hk hd f α tail ih =>
    simp only [numFolds, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hlarge ⊢
    set m : ℝ := (tail.numFolds : ℝ)
    let T := S.image (sqFoldMapGen (i := k))
    have hT : T ⊆ tail.accepting := by
      rintro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp (hS hi)).2.2
    set N : ℝ := 2 ^ (n - k)
    have hn : (2 : ℝ) ^ n = 2 ^ k * N := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hkpos : (0 : ℝ) < 2 ^ k := by positivity
    have hTlarge : N * (1 - θ) + m * loss * N ≤ T.card := by
      have hc : (S.card : ℝ) ≤ 2 ^ k * (T.card : ℝ) := by
        exact_mod_cast card_le_mul_card_sqFoldMapGen_image k S
      rw [hn] at hlarge
      have : 2 ^ k * (N * (1 - θ) + m * loss * N) ≤ 2 ^ k * T.card := by linarith
      exact le_of_mul_le_mul_left this hkpos
    have hmloss : 0 ≤ loss * N := by positivity
    obtain ⟨u, hu, T₂, hT₂, hT₂card, hagree⟩ := ih hsafe.2 hfinal T hT (by nlinarith)
    have hfold : projectedWord (foldWord domain f k α) T₂ ∈
        projectedCodeSubmod (code (domain.subdomain k) d) T₂ := by
      rw [mem_projectedCodeSubmod_iff]
      refine ⟨u, hu, ?_⟩
      funext x
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (hT₂ x.property)
      have hcheck := (Finset.mem_filter.mp (hS hi)).2.1
      exact (hix ▸ hcheck).trans (hagree x x.property).symm
    obtain ⟨T₃, hT₃, hT₃card, v, hv, hvagree⟩ : ∃ T₃ ⊆ T₂,
        (T₃.card : ℝ) ≥ T₂.card - loss * Fintype.card (Fin (2 ^ (n - k))) ∧
        ∃ v ∈ code domain (2 ^ k * d),
          ∀ i x, x ∈ T₃ → domain i ^ (2 ^ k) = domain.subdomain k x → v i = f i := by
      by_contra h
      exact hsafe.1 ⟨T₂, by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith,
        hfold, fun T' hT' hc hex ↦ h ⟨T', hT', hc, hex⟩⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hT₃card
    refine ⟨v, hv, S.filter fun i ↦ sqFoldMapGen (i := k) i ∈ T₃, Finset.filter_subset _ _,
      ?_, fun i hi ↦ hvagree i _ (Finset.mem_filter.mp hi).2
        (CosetFftDomainClass.pow_eq_subdomain_sqFoldMapGen (ω := domain) i).symm⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S) (fun i ↦ sqFoldMapGen (i := k) i ∈ T₃)
    have hrest : (S.filter fun i ↦ ¬ sqFoldMapGen (i := k) i ∈ T₃).card ≤
        2 ^ k * (T \ T₃).card := by
      refine le_trans (Finset.card_le_card ?_) (card_filter_sqFoldMapGen_mem_le k S _)
      intro i hi
      obtain ⟨hiS, hiT⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiS, Finset.mem_sdiff.mpr
        ⟨Finset.mem_image_of_mem _ hiS, hiT⟩⟩
    have hsdiff : ((T \ T₃).card : ℝ) = T.card - T₃.card := by
      rw [Finset.card_sdiff_of_subset (hT₃.trans hT₂)]
      exact Nat.cast_sub (Finset.card_le_card (hT₃.trans hT₂))
    have hrest' : ((S.filter fun i ↦ ¬ sqFoldMapGen (i := k) i ∈ T₃).card : ℝ) ≤
        2 ^ k * (T.card - T₃.card) := by
      rw [← hsdiff]
      exact_mod_cast hrest
    have hsplit' : (S.card : ℝ) = (S.filter fun i ↦ sqFoldMapGen (i := k) i ∈ T₃).card +
        (S.filter fun i ↦ ¬ sqFoldMapGen (i := k) i ∈ T₃).card := by
      exact_mod_cast hsplit.symm
    rw [hn]
    have : 2 ^ k * ((T.card : ℝ) - T₃.card) ≤ 2 ^ k * ((m + 1) * loss * N) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos.le
    nlinarith

/-- On a lossily safe trace, the accepting-query density is at most
`1 - min (θ - (numFolds - 1) · loss) (δ - numFolds · loss)`, where `δ` is any lower bound on the
initial word's distance to its code. -/
theorem accepting_density_le_lossy (tr : FoldTrace domain d) (θ δ loss : ℝ) (hloss : 0 ≤ loss)
    (hsafe : tr.SafeLossy θ loss) (hfinal : tr.FinalInCode)
    (hdist : ∀ u ∈ code domain d, δ ≤ (Code.relHammingDist tr.initial u : ℝ)) :
    (tr.accepting.card : ℝ) / 2 ^ n ≤
      1 - min (θ - ((tr.numFolds : ℝ) - 1) * loss) (δ - tr.numFolds * loss) :=
  accepting_density_le_of_lossy_agreement domain tr.initial tr.accepting θ δ _ _
    (fun h ↦ tr.exists_codeword_agree_on_lossy θ loss hloss hsafe hfinal tr.accepting
      (fun _ h ↦ h) (by linarith)) hdist

/-- A lossily safe trace accepts independent uniform queries with probability at most
`(1 - min (θ - (numFolds - 1) · loss) (δ - numFolds · loss))^t`, where `δ` is a lower bound on
the initial word's distance to its code. -/
theorem query_soundness_lossy (tr : FoldTrace domain d) (θ δ loss : ℝ) (t : ℕ)
    (hloss : 0 ≤ loss) (hsafe : tr.SafeLossy θ loss)
    (hdist : ∀ u ∈ code domain d, δ ≤ (Code.relHammingDist tr.initial u : ℝ)) :
    Pr{let xs ←$ᵗ (Fin t → Fin (2 ^ n))}[tr.Accepts xs] ≤
      ENNReal.ofReal (1 - min (θ - ((tr.numFolds : ℝ) - 1) * loss)
        (δ - tr.numFolds * loss)) ^ t := by
  classical
  by_cases hfinal : tr.FinalInCode
  · rw [tr.query_acceptance_probability t hfinal]
    apply pow_le_pow_left' _ t
    have h := ENNReal.ofReal_le_ofReal
      (tr.accepting_density_le_lossy θ δ loss hloss hsafe hfinal hdist)
    simpa [ENNReal.ofReal_div_of_pos, show (0 : ℝ) < 2 ^ n by positivity] using h
  · rw [prEvent_congr _ _ (fun _ ↦ False)
      (fun xs ↦ by simp only [Accepts, hfinal, false_and])]
    rw [prEvent_const_of_not _ not_false]
    exact zero_le

end FoldTrace

end Fri

#print axioms Fri.lossyFoldingAgreementFailure_prob_le_powers
#print axioms Fri.FoldTrace.safeLossy_zero_iff
#print axioms Fri.FoldTrace.query_soundness_lossy
