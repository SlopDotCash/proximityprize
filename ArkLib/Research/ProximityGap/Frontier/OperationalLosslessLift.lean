/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Research.ProximityGap.Frontier.OperationalSubspaceEscape

/-!
# Lossless operational line-to-affine conversion

Unlike a global no-correlated-agreement premise, the hypotheses and conclusions
use the canonical operational `IsMCA` with its witness-local nonjointness.
Neither a list bound nor a product condition involving a list bound is used.
-/

open scoped BigOperators ProbabilityTheory
open CoreDefinitions LinearCode LinearTransformations AffineMCALemmas Affine

namespace ProximityGap.OperationalLosslessLift

variable {ι F A : Type} [Fintype ι] [Field F] [Fintype F]
    [AddCommGroup A] [Module F A]

open Classical in
/-- One coefficient direction preserves nonjointness on every admissible
support on which at least one input direction is nonjoint. -/
theorem exists_clean_direction {s : ℕ} (MC : ModuleCode ι F A) (δ : ℝ)
    {P : ℕ} (hP : P < Fintype.card F)
    (hline : ∀ W : Fin 2 → ι → A,
      (Finset.univ.filter fun z : F => IsMCA (AffineLineGenerator F) MC z W δ).card ≤ P)
    (U : Fin (s + 1) → ι → A) :
    ∃ lam : Fin s → F, ∀ T : Finset ι,
      (Fintype.card ι : ℝ) * (1 - δ) ≤ T.card →
      (∃ i : Fin s, projectedWord (U i.succ) T ∉ projectedCodeSubmod MC T) →
      projectedWord (linComb U lam) T ∉ projectedCodeSubmod MC T := by
  let J := {T : Finset ι // (Fintype.card ι : ℝ) * (1 - δ) ≤ T.card ∧
    ∃ i : Fin s, projectedWord (U i.succ) T ∉ projectedCodeSubmod MC T}
  let g (T : Finset ι) : (Fin s → F) →ₗ[F] projectedQuotient MC T :=
    Submodule.mkQ (projectedCodeSubmod MC T) ∘ₗ
      LinearMap.funLeft F A (Subtype.val : T → ι) ∘ₗ
      Fintype.linearCombination F (fun i => U i.succ)
  let K : J → Submodule F (Fin s → F) := fun T => LinearMap.ker (g T.val)
  have hmem (T : J) (x : Fin s → F) :
      x ∈ K T ↔ projectedWord (linComb U x) T.val ∈ projectedCodeSubmod MC T.val := by
    change g T.val x = 0 ↔ _
    simp only [g, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have heq : (LinearMap.funLeft F A (Subtype.val : T.val → ι))
        ((Fintype.linearCombination F (fun i => U i.succ)) x) =
        projectedWord (linComb U x) T.val := by
      funext k
      change (∑ i, x i • U i.succ) k.val = ∑ i, x i • U i.succ k.val
      simp only [Finset.sum_apply, Pi.smul_apply]
    rw [heq]
  have hproper : ∀ T, K T ≠ ⊤ := by
    intro T heq
    obtain ⟨i, hi⟩ := T.property.2
    have h : Pi.single i (1 : F) ∈ K T := by rw [heq]; trivial
    rw [hmem] at h
    apply hi
    have heq : linComb U (Pi.single i (1 : F)) = U i.succ := by
      funext k
      change (∑ j : Fin s, (Pi.single i (1 : F) : Fin s → F) j • U j.succ k) = U i.succ k
      simp
    rwa [heq] at h
  have hpair : ∀ a b : Fin s → F, ∃ z : F, ∀ T : J,
      a + z • b ∈ K T → a ∈ K T ∧ b ∈ K T := by
    intro a b
    let W : Fin 2 → ι → A := ![Affine.linComb U a, linComb U b]
    have hex : ∃ z : F, ¬ IsMCA (AffineLineGenerator F) MC z W δ := by
      by_contra! hall
      have heq : (Finset.univ.filter fun z : F =>
          IsMCA (AffineLineGenerator F) MC z W δ) = Finset.univ := by
        exact Finset.filter_eq_self.mpr (fun z _ => hall z)
      have hc := hline W
      rw [heq, Finset.card_univ] at hc
      omega
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, fun T hT => ?_⟩
    by_contra hn
    have hab : projectedWord (linComb U (a + z • b)) T.val ∈
        projectedCodeSubmod MC T.val := (hmem T _).mp hT
    have hcomb : linComb U (a + z • b) = linComb U a + z • linComb U b := by
      ext k
      simp [Affine.linComb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    apply hz
    refine ⟨T.val, T.property.1, ?_, ?_⟩
    · simpa only [affineLineGenerator_sum_smul, W, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hcomb] using hab
    · rw [not_and_or] at hn
      rcases hn with ha | hb
      · exact ⟨0, by simpa [W] using (not_congr (hmem T a)).mp ha⟩
      · exact ⟨1, by simpa [W] using (not_congr (hmem T b)).mp hb⟩
  obtain ⟨lam, hlam⟩ := exists_escape_of_pair_escape K hproper hpair
  refine ⟨lam, fun T hsize hbad => ?_⟩
  exact (not_congr (hmem ⟨T, hsize, hbad⟩ lam)).mp (hlam ⟨T, hsize, hbad⟩)

open Classical in
/-- The operational line count transfers with denominator `q`, in every affine
input dimension, including zero. All exceptional joint supports are retained. -/
theorem affine_bad_density_le {s : ℕ} (MC : ModuleCode ι F A) (δ : ℝ)
    {P : ℕ}
    (hline : ∀ W : Fin 2 → ι → A,
      (Finset.univ.filter fun z : F => IsMCA (AffineLineGenerator F) MC z W δ).card ≤ P)
    (U : Fin (s + 1) → ι → A) :
    ((Finset.univ.filter fun x : Fin s → F =>
      IsMCA (AffineSpaceGenerator F s) MC x U δ).card : ℝ) /
      (Fintype.card F : ℝ) ^ s ≤ P / (Fintype.card F : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hP : P < Fintype.card F
  · obtain ⟨lam, hlam⟩ := exists_clean_direction MC δ hP hline U
    let Bset := Finset.univ.filter fun x : Fin s → F =>
      IsMCA (AffineSpaceGenerator F s) MC x U δ
    obtain ⟨v, hv⟩ := exists_dir_line_ge lam Bset
    let W : Fin 2 → ι → A := ![affineComb U v, linComb U lam]
    have htransport : ∀ z : F, v + z • lam ∈ Bset →
        IsMCA (AffineLineGenerator F) MC z W δ := by
      intro z hz
      obtain ⟨T, hT, hmem, j, hj⟩ := (Finset.mem_filter.mp hz).2
      have hmem' : projectedWord (affineComb U (v + z • lam)) T ∈
          projectedCodeSubmod MC T := by
        simpa only [affineSpaceGenerator_sum_smul] using hmem
      have hdir := exists_succ_not_mem MC T U (v + z • lam) hmem' ⟨j, hj⟩
      refine ⟨T, hT, ?_, 1, ?_⟩
      · simpa only [affineLineGenerator_sum_smul, W, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, ← affineComb_line] using hmem'
      · simpa only [W, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hlam T hT hdir
    have hcount : (Finset.univ.filter fun z : F => v + z • lam ∈ Bset).card ≤ P :=
      (Finset.card_le_card (fun z hz => Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, htransport z (Finset.mem_filter.mp hz).2⟩)).trans (hline W)
    exact hv.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) hq.le)
  · have hcard : (Finset.univ.filter fun x : Fin s → F =>
        IsMCA (AffineSpaceGenerator F s) MC x U δ).card ≤ (Fintype.card F) ^ s := by
      calc _ ≤ Fintype.card (Fin s → F) := Finset.card_le_univ _
        _ = _ := by rw [Fintype.card_fun, Fintype.card_fin]
    have hle1 : ((Finset.univ.filter fun x : Fin s → F =>
        IsMCA (AffineSpaceGenerator F s) MC x U δ).card : ℝ) /
          (Fintype.card F : ℝ) ^ s ≤ 1 := by
      apply (div_le_one (pow_pos hq _)).mpr
      exact_mod_cast hcard
    apply hle1.trans
    apply (le_div_iff₀ hq).mpr
    simp only [one_mul]
    exact_mod_cast (Nat.le_of_not_gt hP)

open Classical in
/-- Canonical probability bound: `P/q`, with no list-size assumption, for any
linear module code and arbitrary affine input dimension and output alphabet. -/
theorem mcaError_affineSpace_le {s : ℕ} [SampleableType F]
    (MC : ModuleCode ι F A) (δ : ℝ) {P : ℕ}
    (hline : ∀ W : Fin 2 → ι → A,
      (Finset.univ.filter fun z : F => IsMCA (AffineLineGenerator F) MC z W δ).card ≤ P) :
    mcaError (AffineSpaceGenerator F s) MC δ ≤
      ENNReal.ofReal (P / (Fintype.card F : ℝ)) := by
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  simpa [Fintype.card_fun, Fintype.card_fin] using affine_bad_density_le MC δ hline U

open Classical in
/-- The worst affine-space error is at most the worst line error, with no
field-size or list-budget side condition. Finite output alphabets suffice for
all scalar and finite-width interleaved applications. -/
theorem mcaError_affineSpace_le_line {s : ℕ} [SampleableType F] [Fintype A]
    (MC : ModuleCode ι F A) (δ : ℝ) :
    mcaError (AffineSpaceGenerator F s) MC δ ≤
      mcaError (AffineLineGenerator F) MC δ := by
  let count : (Fin 2 → ι → A) → ℕ := fun W =>
    (Finset.univ.filter fun z : F => IsMCA (AffineLineGenerator F) MC z W δ).card
  let P := Finset.univ.sup count
  have hline : ∀ W, count W ≤ P := fun W => Finset.le_sup (Finset.mem_univ W)
  obtain ⟨W, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty count
  have hu := mcaError_affineSpace_le (s := s) MC δ hline
  apply hu.trans
  change ENNReal.ofReal ((P : ℝ) / (Fintype.card F : ℝ)) ≤ _
  have hp := le_iSup (fun V : Fin 2 → ι → A =>
    Pr{let z ←$ᵗ F}[IsMCA (AffineLineGenerator F) MC z V δ]) W
  rw [SampleableType.prEvent_uniformSample_eq_ofReal] at hp
  simpa only [mcaError, P, hmax, count] using hp

omit [Fintype F] in
open Classical in
/-- Zero-padding a pair shows the reverse inequality for every positive affine
input dimension. -/
theorem mcaError_line_le_affineSpace (s : ℕ) [SampleableType F]
    (MC : ModuleCode ι F A) (δ : ℝ) :
    mcaError (AffineLineGenerator F) MC δ ≤
      mcaError (AffineSpaceGenerator F (s + 1)) MC δ := by
  unfold mcaError
  apply iSup_le
  intro W
  let U : Fin (s + 2) → ι → A := Fin.cons (W 0) (Fin.cons (W 1) (fun _ => 0))
  have hcomb (x : Fin (s + 1) → F) :
      affineComb U x = W 0 + x 0 • W 1 := by
    funext k
    simp [Affine.affineComb, U, Fin.sum_univ_succ]
  have hevent (x : Fin (s + 1) → F) :
      IsMCA (AffineSpaceGenerator F (s + 1)) MC x U δ ↔
      IsMCA (AffineLineGenerator F) MC (x 0) W δ := by
    unfold IsMCA
    simp only [affineSpaceGenerator_sum_smul, affineLineGenerator_sum_smul, hcomb]
    apply exists_congr
    intro T
    have hzT : projectedWord (0 : ι → A) T ∈ projectedCodeSubmod MC T :=
      (projectedCodeSubmod MC T).zero_mem
    simp [U, Fin.exists_fin_succ, hzT]
  have hequiv := SampleableType.prEvent_uniformSample_equiv
    (Fin.consEquiv (fun _ : Fin (s + 1) => F)).symm
    (fun y : F × (Fin s → F) => IsMCA (AffineLineGenerator F) MC y.1 W δ)
  have hprob :
      Pr{let x ←$ᵗ (Fin (s + 1) → F)}[
        IsMCA (AffineSpaceGenerator F (s + 1)) MC x U δ] =
      Pr{let z ←$ᵗ F}[IsMCA (AffineLineGenerator F) MC z W δ] := by
    simp_rw [hevent]
    calc _ = Pr{let y ←$ᵗ (F × (Fin s → F))}[
          IsMCA (AffineLineGenerator F) MC y.1 W δ] := hequiv
      _ = _ := SampleableType.prEvent_uniformSample_fst (α := F) (β := Fin s → F)
        (fun z => IsMCA (AffineLineGenerator F) MC z W δ)
  rw [← hprob]
  exact le_iSup (fun V : Fin ((s + 1) + 1) → ι → A =>
    Pr{let x ←$ᵗ (Fin (s + 1) → F)}[
      IsMCA (AffineSpaceGenerator F (s + 1)) MC x V δ]) U

/-- Exact operational affine-input invariance. This includes arbitrary finite
vector-valued output alphabets and needs no list-budget condition. -/
theorem mcaError_affineSpace_eq_line (s : ℕ) [SampleableType F] [Fintype A]
    (MC : ModuleCode ι F A) (δ : ℝ) :
    mcaError (AffineSpaceGenerator F (s + 1)) MC δ =
      mcaError (AffineLineGenerator F) MC δ :=
  le_antisymm (mcaError_affineSpace_le_line MC δ)
    (mcaError_line_le_affineSpace s MC δ)

/-- Both independent dimensions are free: positive affine input dimension and
positive output interleaving width have exactly the scalar-line MCA error. -/
theorem mcaError_affine_interleaved_eq_line {κ : Type} [Fintype κ] [Nonempty κ]
    (s : ℕ) [SampleableType F] [Fintype A] (MC : ModuleCode ι F A) (δ : ℝ) :
    mcaError (AffineSpaceGenerator F (s + 1)) (MC^⋈κ) δ =
      mcaError (AffineLineGenerator F) MC δ := by
  classical
  rw [mcaError_affineSpace_eq_line]
  exact mcaError_moduleInterleavedCode_eq_of_card_le _ MC δ le_rfl

end ProximityGap.OperationalLosslessLift

#print axioms ProximityGap.OperationalLosslessLift.exists_clean_direction
#print axioms ProximityGap.OperationalLosslessLift.affine_bad_density_le
#print axioms ProximityGap.OperationalLosslessLift.mcaError_affineSpace_le
#print axioms ProximityGap.OperationalLosslessLift.mcaError_affineSpace_le_line
#print axioms ProximityGap.OperationalLosslessLift.mcaError_line_le_affineSpace
#print axioms ProximityGap.OperationalLosslessLift.mcaError_affineSpace_eq_line
#print axioms ProximityGap.OperationalLosslessLift.mcaError_affine_interleaved_eq_line
