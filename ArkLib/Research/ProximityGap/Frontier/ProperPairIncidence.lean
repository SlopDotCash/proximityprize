/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FiniteFibreIncidence

/-! # Retaining a second equation in finite-fibre incidence

The component argument follows `LocalIncidence.hypersurface_of_large`, whose
incidence proof derives from Quang Dao's Apache-2.0 agreement-incidence work.
A proper additional equation removes one incidence-price factor. Properness
is explicit on every minimal prime, so geometric reducibility is allowed.
-/
set_option autoImplicit false
namespace ProximityGap.LocalIncidence
open MvPolynomial Finset
noncomputable section
variable {F σ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- A proper cut in a prime costs its degree and one fewer incidence factor. -/
theorem prime_cut_of_large {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ∉ P)
    (hS : ∀ x ∈ S, x ∈ zeroLocus F P) (hgS : ∀ x ∈ S, aeval x g = 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (g.totalDegree : ℚ) * affineDegree P *
      R ^ ((affineHilbertPolynomial P).natDegree - 1) := by
  classical
  have hb := ncard_inter_cut_le_of_retained_le (P := P)
    (1 : MvPolynomial σ F) (f := g) hg (le_refl g.totalDegree) S
    (fun x hx => ⟨hS x hx, by simp⟩)
    (pow_nonneg (zero_le_one.trans hR) ((affineHilbertPolynomial P).natDegree - 1))
    (fun Q hQ => ?_)
  · have he : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = (S : Set (σ → F)) :=
      Set.inter_eq_left.mpr (fun x hx => hgS x hx)
    simpa only [he, Set.ncard_coe_finset] using hb
  have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
  have : Q.IsPrime := hmin.isPrime
  have hd : (affineHilbertPolynomial Q).natDegree =
      (affineHilbertPolynomial P).natDegree - 1 := by
    have := principalCut_natDegree_affineHilbertPolynomial_add_one hg hmin
    omega
  have hchild := card_le_of_large (P := Q) r hR (S.filter (· ∈ zeroLocus F Q))
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun T hT => htests T (hT.trans (filter_subset _ _)))
  have he : (S : Set (σ → F)) ∩ zeroLocus F Q =
      (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
  rw [he, Set.ncard_coe_finset]
  simpa only [hd] using hchild

/-- Two equations pay only ambient dimension minus two. Neither equation must
be irreducible or squarefree; the second must avoid every component of the first.
The empty-coordinate and constant-polynomial cases are included. -/
theorem proper_pair_of_large
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (S : Finset (σ → F)) (f g : MvPolynomial σ F) (hf : f ≠ 0)
    (hproper : ∀ P ∈ (Ideal.span {f}).minimalPrimes, g ∉ P)
    (hfS : ∀ x ∈ S, aeval x f = 0) (hgS : ∀ x ∈ S, aeval x g = 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (f.totalDegree : ℚ) * (g.totalDegree : ℚ) *
      R ^ (Nat.card σ - 2) := by
  classical
  have hb := ncard_inter_cut_le_of_retained_le (P := ⊥)
    (1 : MvPolynomial σ F) (f := f) (by simpa only [Ideal.mem_bot] using hf)
    (le_refl f.totalDegree) S (fun x _ => ⟨by simp, by simp⟩)
    (mul_nonneg (Nat.cast_nonneg g.totalDegree)
      (pow_nonneg (zero_le_one.trans hR) (Nat.card σ - 2)))
    (fun P hP => ?_)
  · have he : (S : Set (σ → F)) ∩ {x | aeval x f = 0} = (S : Set (σ → F)) :=
      Set.inter_eq_left.mpr (fun x hx => hfS x hx)
    simpa only [he, Set.ncard_coe_finset, affineDegree_bot, mul_one, mul_assoc] using hb
  have hmin : P ∈ (Ideal.span {f}).minimalPrimes := by
    simpa only [bot_sup_eq] using (Ideal.mem_retainedMinimalPrimes.mp hP).1
  have : P.IsPrime := hmin.isPrime
  have hd : (affineHilbertPolynomial P).natDegree - 1 = Nat.card σ - 2 := by
    have := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hf hmin
    omega
  have hchild := prime_cut_of_large (P := P) r hR (S.filter (· ∈ zeroLocus F P)) g
    (hproper P hmin) (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hgS x (mem_filter.mp hx).1)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun T hT => htests T (hT.trans (filter_subset _ _)))
  have he : (S : Set (σ → F)) ∩ zeroLocus F P =
      (↑(S.filter (· ∈ zeroLocus F P)) : Set (σ → F)) := by ext; simp
  rw [he, Set.ncard_coe_finset]
  simpa only [hd, mul_assoc, mul_comm (g.totalDegree : ℚ) (affineDegree P)] using hchild

#print axioms prime_cut_of_large
#print axioms proper_pair_of_large
end
end ProximityGap.LocalIncidence
