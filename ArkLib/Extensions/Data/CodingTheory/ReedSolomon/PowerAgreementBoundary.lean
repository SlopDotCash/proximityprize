/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude

Adapted from mitschabaude-bot/ArkLib at ec1c17cb91147ed9240877d3926bb524ed1621d7.
-/

import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ReedSolomon.PowerAgreement

/-!
# Boundary cases for mutual correlated agreement of power curves

A generator of degree zero selects a single word. For dimension-one
Reed–Solomon codes, a union bound over pairs of evaluation positions controls
all challenges at which a nonconstant family becomes constant.
-/

namespace ReedSolomon

open Polynomial CoreDefinitions LinearCode

section Probability

variable {F : Type} [Field F] [Fintype F] [SampleableType F] {ι : Type} [Fintype ι] {ℓ : ℕ}

omit [SampleableType F] in
/-- A family is never MCA-bad for the univariate powers generator of degree `0`: the generated
word is the only word of the family. -/
theorem not_isMCA_univariatePowers_zero {A : Type} [AddCommMonoid A] [Module F A]
    (MC : ModuleCode ι F A) (z : F) (U : Fin 1 → ι → A) (δ : ℝ) :
    ¬ IsMCA (univariatePowersGenerator F 0) MC z U δ := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rintro ⟨T, -, hmem, j, hj⟩
  apply hj
  have hvec : (fun i ↦ ∑ j', univariatePowersGenerator F 0 z j' • U j' i) = U j := by
    funext i
    rw [Fintype.sum_subsingleton _ j]
    simp [univariatePowersGenerator]
  rwa [hvec] at hmem

/-- The MCA error of the univariate powers generator of degree `0` is `0`. -/
theorem mcaError_univariatePowers_zero {A : Type} [AddCommMonoid A] [Module F A]
    (MC : ModuleCode ι F A) (δ : ℝ) :
    mcaError (univariatePowersGenerator F 0) MC δ = 0 := by
  classical
  refine le_antisymm ((mcaError_le_ofReal_of_forall_card_le _ _ _ (B := 0) fun U ↦ ?_).trans
    (by simp)) bot_le
  rw [Finset.filter_false_of_mem fun z _ ↦ not_isMCA_univariatePowers_zero MC z U δ]
  simp

open Classical in
/-- **Powers MCA error of the constant code.** For the Reed–Solomon code of message length `1`
(the constant words) on `n` evaluation points, the MCA error of the univariate powers generator of
degree `ℓ` is at most `ℓ n² / |F|` at every radius. A bad challenge makes the batched word
constant on a set where some word `U t` takes two values `U t i ≠ U t i'`, so it is a root of the
nonzero polynomial `∑ s, (U s i - U s i') Z ^ s` of degree at most `ℓ`. -/
theorem mcaError_univariatePowers_code_one_le (domain : ι ↪ F) (δ : ℝ) :
    mcaError (univariatePowersGenerator F ℓ) (code domain 1) δ ≤
      ENNReal.ofReal (ℓ * Fintype.card ι ^ 2 / (Fintype.card F : ℝ)) := by
  refine mcaError_le_ofReal_of_forall_card_le _ _ _ fun U ↦ ?_
  let p : ι × ι → F[X] := fun ii ↦ powerBatchedCoordinate fun t ↦ U t ii.1 - U t ii.2
  let bad : Finset F := Finset.univ.biUnion fun ii ↦ (p ii).roots.toFinset
  have hbad : (bad.card : ℝ) ≤ ℓ * Fintype.card ι ^ 2 := by
    have hcard : bad.card ≤ ∑ ii : ι × ι, ℓ :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ii _ ↦
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (powerBatchedCoordinate_natDegree_le _)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul] at hcard
    have : (bad.card : ℝ) ≤ ((Fintype.card ι * Fintype.card ι * ℓ : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast at this
    nlinarith
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun z hz ↦ ?_)) hbad
  obtain ⟨T, -, hmem, j, hj⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨c, hc, hcT⟩ := (mem_projectedCodeSubmod_iff _ T _).mp hmem
  obtain ⟨P, hP, hPc⟩ := mem_code_iff_eval.mp hc
  have hP0 : P.degree ≤ 0 := Nat.WithBot.lt_one_iff_le_zero.mp (by exact_mod_cast hP)
  have hconst : ∀ i, c i = P.coeff 0 := by
    intro i
    rw [← hPc i, eq_C_of_degree_le_zero hP0, eval_C, coeff_C_zero]
  have hv : ∀ i ∈ T, ∑ t : Fin (ℓ + 1), z ^ (t : ℕ) * U t i = P.coeff 0 := by
    intro i hi
    have := congrFun hcT ⟨i, hi⟩
    simp only [projectedWord, Set.domRestrict, univariatePowersGenerator, smul_eq_mul] at this
    rw [this, hconst]
  obtain ⟨i, hi, i', hi', hne⟩ : ∃ i ∈ T, ∃ i' ∈ T, U j i ≠ U j i' := by
    by_contra hall
    push Not at hall
    apply hj
    rw [mem_projectedCodeSubmod_iff]
    by_cases hT : T.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hT
      refine ⟨fun _ ↦ U j i₀, mem_code_iff_eval.mpr ⟨C (U j i₀), ?_, fun _ ↦ eval_C⟩, ?_⟩
      · exact (degree_C_le).trans_lt (by norm_num)
      · funext ⟨i, hi⟩
        exact hall i hi i₀ hi₀
    · refine ⟨0, Submodule.zero_mem _, funext fun ⟨i, hi⟩ ↦ absurd ⟨i, hi⟩ hT⟩
  have hp : p (i, i') ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun q ↦ q.coeff j) h0
    simp only [p, powerBatchedCoordinate_coeff, coeff_zero] at this
    exact sub_eq_zero.mp this
  refine Finset.mem_biUnion.mpr ⟨(i, i'), Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, powerBatchedCoordinate_eval]
  simp only [mul_sub, Finset.sum_sub_distrib, hv i hi, hv i' hi', sub_self]

end Probability

end ReedSolomon
