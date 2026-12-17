/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Verified-zkEVM/ArkLib PR #1669 (b3511947445b3393d887344bb610ad42ff5f7cca).
-/
module

public import ArkLib.OracleReduction.ProtocolSpec.SeqCompose
public import ArkLib.Extensions.ProofSystem.Whir.Spec.WeightDegree

/-! # WHIR: auxiliary lemmas -/

@[expose]
public section Public

namespace Whir.Spec.Utils

open MvPolynomial in
lemma composePolynomials_degree_separate
    {F : Type} [Field F]
  {num_vars degZ degX : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : {w : MvPolynomial (Fin (num_vars + 1)) F //
    degreeOf 0 w ≤ degZ ∧ ∀ i : Fin num_vars, degreeOf i.succ w ≤ degX}) :
  MvPolynomial.eval₂
    MvPolynomial.C
    (Fin.cases f.val MvPolynomial.X)
    w.val
  ∈ F⦃≤ degZ + degX⦄[X Fin num_vars] := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq']
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd₀ : d 0 ≤ degZ := (monomial_le_degreeOf 0 hd).trans w.2.1
  have hdₛ : ∀ i : Fin num_vars, d i.succ ≤ degX :=
    fun i => (monomial_le_degreeOf i.succ hd).trans (w.2.2 i)
  have hf : degreeOf v f.val ≤ 1 := (mem_restrictDegree_iff_degreeOf_le _ _).mp f.2 v
  refine (degreeOf_prod_le v _ _).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have h₀ : degreeOf v (f.val ^ d 0) ≤ degZ :=
    (degreeOf_pow_le _ _ _).trans (by nlinarith [hd₀])
  have hₛ :
      ∑ i : Fin num_vars, degreeOf v (X i ^ d i.succ : MvPolynomial (Fin num_vars) F) ≤ degX :=
    calc _ ≤ ∑ i : Fin num_vars, d i.succ * (if v = i then 1 else 0) :=
          Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X])
      _ = d v.succ := by simp
      _ ≤ degX := hdₛ _
  omega

/-- `simulateQ` of a `Vector.mapM` whose every step simulates to a pure value is pure. -/
theorem simulateQ_vector_mapM_of_pure {ι : Type} {spec : OracleSpec ι} {r : Type → Type}
    [Monad r] [LawfulMonad r] (impl : QueryImpl spec r) {α β : Type} {n : ℕ}
    (f : α → OracleComp spec β) (g : α → β) (hf : ∀ a, simulateQ impl (f a) = pure (g a))
    (xs : Vector α n) :
    simulateQ impl (xs.mapM f) = pure (xs.map g) := by
  apply Vector.map_toArray_inj.mp
  rw [← simulateQ_map, Vector.toArray_mapM, Array.mapM_eq_mapM_toList, simulateQ_map,
    simulateQ_list_mapM]
  simp only [hf, List.mapM_pure, map_pure, Vector.toArray_map]
  exact congrArg pure (Array.ext' (by simp))

section WeightPolynomialDegree

open MvPolynomial

theorem degreeOf_eval₂_C_le {σ τ F : Type} [CommRing F] {n : ℕ}
    (p : MvPolynomial σ F) (φ : σ → MvPolynomial τ F) (v : τ)
    (hφ : ∀ i, degreeOf v (φ i) ≤ 1)
    (hn : ∀ i, degreeOf v (φ i) ≠ 0 → degreeOf i p ≤ n)
    (huniq : ∀ i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    degreeOf v (eval₂ C φ p) ≤ n := by
  rw [eval₂_eq]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hpow : ∀ i, degreeOf v (φ i ^ d i) ≤ d i * degreeOf v (φ i) :=
    fun i => degreeOf_pow_le v (φ i) (d i)
  refine degreeOf_prod_le_of_unique v _ _ (fun i _ => ?_) (fun i _ j _ hi hj => ?_)
  · by_cases h : degreeOf v (φ i) = 0
    · exact (hpow i).trans (by simp [h])
    · exact (hpow i).trans (by nlinarith [monomial_le_degreeOf i hd, hn i h, hφ i])
  · refine huniq i j (fun h => hi ?_) (fun h => hj ?_)
    · exact Nat.le_zero.mp (by simpa [h] using hpow i)
    · exact Nat.le_zero.mp (by simpa [h] using hpow j)

/-- `ŵ(Z, α, X)`: the weight polynomial with its first `k` variables after `Z` bound to `α`. -/
noncomputable def foldWeight {F : Type} [Field F] {n k : ℕ}
    (ω : MvPolynomial (Fin (n + 1)) F) (α : Fin k → F) :
    MvPolynomial (Fin (n - k + 1)) F :=
  eval₂ C
    (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
      then C (α ⟨x.val, h⟩)
      else X (Fin.mk (x.val - k + 1) (by omega))))
    ω

/-- The weight polynomial produced by the WHIR prover,
`ŵ(Z, α, X) + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)`, has the same individual degree bounds as `ŵ`. -/
theorem whirWeightPolynomial_mem_restrictDegree_separate {F : Type} [Field F]
    {n k q degZ degX : ℕ} [NeZero degZ] [NeZero degX]
    {ω : MvPolynomial (Fin (n + 1)) F}
    (hω : degreeOf 0 ω ≤ degZ ∧ ∀ i : Fin n, degreeOf i.succ ω ≤ degX)
    (α : Fin k → F) (zs : Fin (q + 1) → Fin (n - k) → F) (γ : F) :
    letI p : MvPolynomial (Fin (n - k + 1)) F :=
      foldWeight ω α +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))
    degreeOf 0 p ≤ degZ ∧ ∀ i : Fin (n - k), degreeOf i.succ p ≤ degX := by
  have hφ : ∀ (i : Fin (n + 1)) (v : Fin (n - k + 1)),
      degreeOf v ((Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) i) ≤ 1 := by
    intro i v
    refine Fin.cases ?_ (fun x => ?_) i
    · simp only [Fin.cases_zero, degreeOf_X]; split <;> omega
    · simp only [Fin.cases_succ]
      split
      · simp [degreeOf_C]
      · rw [degreeOf_X]; split <;> omega
  have key : ∀ (i : Fin (n + 1)) (v : Fin (n - k + 1)),
      degreeOf v ((Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) i) ≠ 0 →
      v.val = i.val - k ∧ (i.val = 0 ∨ k < i.val) := by
    intro i v
    refine Fin.cases ?_ (fun x => ?_) i
    · simp only [Fin.cases_zero, degreeOf_X]
      split_ifs with h <;> simp [h]
    · simp only [Fin.cases_succ]
      split_ifs with h
      · simp [degreeOf_C]
      · rw [degreeOf_X]
        split_ifs with h''
        · intro; subst h''; simp; omega
        · simp
  have hA : ∀ v, degreeOf v (foldWeight ω α) ≤ if v = 0 then degZ else degX := by
    intro v
    refine degreeOf_eval₂_C_le ω _ v (fun i => hφ i v) (fun i hi => ?_) (fun i j hi hj => ?_)
    · obtain ⟨h1, h2⟩ := key i v hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨x, rfl⟩
      · have hv : v = 0 := Fin.ext (by simpa using h1)
        simp [hv, hω.1]
      · have hv : v ≠ 0 := by
          intro hv
          subst hv
          simp at h1 h2
          omega
        simp [hv, hω.2 x]
    · obtain ⟨hi1, hi2⟩ := key i v hi
      obtain ⟨hj1, hj2⟩ := key j v hj
      ext; omega
  have hB : ∀ v, degreeOf v (X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ)) :
      MvPolynomial (Fin (n - k + 1)) F) ≤ 1 := by
    intro v
    have heq : ∀ i, degreeOf v (∏ j : Fin (n - k),
        (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      intro i
      split_ifs with hv
      · refine (degreeOf_prod_le v _ _).trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_))
        have := degreeOf_eqFactor_le (zs i j) j.succ v
        have hne : v ≠ j.succ := by rw [hv]; exact (Fin.succ_ne_zero j).symm
        simp only [hne, ↓reduceIte] at this
        omega
      · refine degreeOf_prod_le_of_unique v _ _ (fun j _ => ?_) (fun j _ j' _ h h' => ?_)
        · exact (degreeOf_eqFactor_le _ _ v).trans (by split <;> omega)
        · have a := degreeOf_eqFactor_le (zs i j) j.succ v
          have b := degreeOf_eqFactor_le (zs i j') j'.succ v
          split_ifs at a b with ha hb <;> try omega
          exact Fin.succ_injective _ (ha.symm.trans hb)
    have hsum : degreeOf v (∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← C_pow]
      exact (degreeOf_C_mul_le _ v _).trans (heq i)
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_X]
    split_ifs at hsum ⊢ <;> omega
  have h : ∀ v, degreeOf v (foldWeight ω α +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))) ≤
      if v = 0 then degZ else degX := fun v =>
    (degreeOf_add_le v _ _).trans (max_le (hA v) ((hB v).trans (by split <;> exact NeZero.one_le)))
  exact ⟨by simpa using h 0, fun i => by simpa [Fin.succ_ne_zero] using h i.succ⟩

end WeightPolynomialDegree

end Whir.Spec.Utils

end Public
