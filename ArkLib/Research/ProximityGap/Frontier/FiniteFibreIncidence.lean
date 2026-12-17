/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Quang Dao
Modifications (c) 2026 Proximity Prize Contributors.
New contributions are released under both MIT and Apache-2.0. See LICENSE-MIT and LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.LocalIncidence

/-! # Local incidence with finite fibres below the test threshold

This generalizes `LocalIncidence.card_le`: local cuts are required only for
subfamilies of cardinality strictly larger than the rational budget `R`.
On a positive-dimensional prime, smaller subfamilies are paid for by
`1 ≤ affineDegree P` and `1 ≤ R`. Zero-dimensional components still use
the unconditional degree bound on their rational points.

`hypersurface_of_large` applies this induction to the components of a
nonzero hypersurface, retained with the constant polynomial `1`. It allows
finite multivalued coordinates without demanding cuts on small fibres.
There is no positivity assumption on the number of variables, no squarefree
assumption on the hypersurface, and no integrality assumption on `R`.

The double count follows `LocalIncidence.card_le`, adapting Quang Dao's
Apache-2.0 agreement-incidence proof. The component assembly uses the
existing affine principal-cut degree and purity theorems, as in
`PolynomialDifferential`'s initial Taylor-chart prime family. These are
unconditional incidence implications with explicit `LocalCuts` hypotheses;
no weighted pullback or numerical prize cutoff is asserted here.
-/

set_option autoImplicit false
namespace ProximityGap.LocalIncidence
open MvPolynomial Finset
noncomputable section
variable {F σ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- Local cuts are needed only for subfamilies whose cardinality exceeds `R`.
The conclusion and all other hypotheses agree with `LocalIncidence.card_le`. -/
theorem card_le_of_large {P : Ideal (MvPolynomial σ F)} [hP : P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (affineHilbertPolynomial P).natDegree = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing P S with
  | zero =>
    have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
    have hsub : (S : Set (σ → F)) ⊆ zeroLocus F P := fun x hx => hS x hx
    have hcard := Set.ncard_le_ncard hsub hf.1
    rw [Set.ncard_coe_finset] at hcard
    rw [pow_zero, mul_one]
    exact (Nat.cast_le.mpr hcard).trans hf.2
  | succ e ih =>
    have hp : 0 ≤ R ^ e := pow_nonneg (zero_le_one.trans hR) _
    by_cases hsmall : (S.card : ℚ) ≤ R
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simpa using mul_nonneg (affineDegree_nonneg P) (pow_nonneg (zero_le_one.trans hR) (e + 1))
      apply hsmall.trans
      calc
        R ≤ R ^ e * R := le_mul_of_one_le_left (zero_le_one.trans hR) (one_le_pow₀ hR)
        _ = R ^ (e + 1) := (pow_succ R e).symm
        _ ≤ affineDegree P * R ^ (e + 1) :=
          le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hR) _)
            (one_le_degree x (hS x hx))
    obtain ⟨u, b, cuts, hu, hratio, hf⟩ := htests S (Subset.refl _) (lt_of_not_ge hsmall)
    have hc : 0 < ((A - u.card : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hu
    have hl : (S.card : ℚ) * ((A - u.card : ℕ) : ℚ) ≤
        ∑ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) := by
      have hl' : S.card * (A - u.card) ≤ ∑ i ∈ uᶜ, (S.bipartiteBelow r i).card := by
        refine Finset.card_mul_sub_card_le_sum_compl_card_bipartiteBelow r u fun x hx => ?_
        rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
        simpa using hA x hx
      exact_mod_cast hl'
    have hcut : ∀ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) ≤
        b * affineDegree P * R ^ e := by
      intro i hi
      obtain ⟨hdeg, ⟨x, hx, hmiss⟩, heval⟩ := hf i (mem_compl.mp hi)
      have hne : cuts i ∉ P := fun h => hmiss ((heval x hx).mpr (hS x hx _ h))
      have heq : (↑(S.bipartiteBelow r i) : Set (σ → F)) =
          (S : Set (σ → F)) ∩ {y | aeval y (cuts i) = 0} := by
        rw [Finset.coe_bipartiteBelow]
        ext y
        exact and_congr_right fun hy => heval y hy
      rw [← Set.ncard_coe_finset, heq]
      refine ncard_inter_cut_le_of_retained_le (1 : MvPolynomial σ F) hne hdeg S
        (fun y hy => ⟨hS y hy, by simp⟩) hp fun Q hQ => ?_
      have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
      have : Q.IsPrime := hmin.isPrime
      have hdim : (affineHilbertPolynomial Q).natDegree = e := by
        have := principalCut_natDegree_affineHilbertPolynomial_add_one hne hmin
        omega
      have hchild := ih (P := Q) (S := S.filter (· ∈ zeroLocus F Q))
        (fun y hy => (mem_filter.mp hy).2) (fun y hy => hA y (mem_filter.mp hy).1)
        (fun T hT => htests T (hT.trans (filter_subset _ _))) hdim
      have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
          (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
      rw [heqQ, Set.ncard_coe_finset]
      exact hchild
    have hupp : ∑ i ∈ uᶜ, ((S.bipartiteBelow r i).card : ℚ) ≤
        ((Fintype.card ι - u.card : ℕ) : ℚ) * (b * affineDegree P * R ^ e) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hcut).trans_eq ?_
      rw [nsmul_eq_mul, Finset.card_compl]
    refine le_of_mul_le_mul_right (hl.trans (hupp.trans ?_)) hc
    calc
      _ = (((Fintype.card ι - u.card) * b : ℕ) : ℚ) * (affineDegree P * R ^ e) := by
        rw [Nat.cast_mul]
        ring
      _ ≤ (R * ((A - u.card : ℕ) : ℚ)) * (affineDegree P * R ^ e) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg (affineDegree_nonneg P) hp)
      _ = _ := by rw [pow_succ]; ring


/-- A nonzero hypersurface carries at most its degree times `R` to the
ambient dimension minus one, when local cuts exist above cardinality `R`. -/
theorem hypersurface_of_large
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ≠ 0)
    (hS : ∀ x ∈ S, aeval x g = 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (g.totalDegree : ℚ) * R ^ (Nat.card σ - 1) := by
  classical
  have hbound := ncard_inter_cut_le_of_retained_le (P := ⊥)
    (1 : MvPolynomial σ F) (f := g) (by simpa only [Ideal.mem_bot] using hg)
    (le_refl g.totalDegree) S (fun x _ => ⟨by simp, by simp⟩)
    (pow_nonneg (zero_le_one.trans hR) (Nat.card σ - 1))
    (fun Q hQ => ?_)
  · have heq : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = (S : Set (σ → F)) :=
      Set.inter_eq_left.mpr (fun x hx => hS x hx)
    simpa only [heq, Set.ncard_coe_finset, affineDegree_bot, mul_one] using hbound
  have hmin : Q ∈ (Ideal.span {g}).minimalPrimes := by
    simpa only [bot_sup_eq] using (Ideal.mem_retainedMinimalPrimes.mp hQ).1
  have : Q.IsPrime := hmin.isPrime
  have hdim : (affineHilbertPolynomial Q).natDegree = Nat.card σ - 1 := by
    have := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hg hmin
    omega
  have hchild := card_le_of_large (P := Q) r hR (S.filter (· ∈ zeroLocus F Q))
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun T hT => htests T (hT.trans (filter_subset _ _)))
  have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
      (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
  rw [heqQ, Set.ncard_coe_finset]
  simpa only [hdim] using hchild

#print axioms card_le_of_large
#print axioms hypersurface_of_large
end
end ProximityGap.LocalIncidence
