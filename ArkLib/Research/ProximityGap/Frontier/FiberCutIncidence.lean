/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Quang Dao
Modifications (c) 2026 Proximity Prize Contributors.
New contributions are released under both MIT and Apache-2.0. See LICENSE-MIT and LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.LocalIncidence
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.FiniteZeroLocus

/-! # Incidence through finite polynomial maps without a multiplicity guard

The coordinate equations of a finite fibre cut every positive-dimensional
component properly. Their degrees, rather than the number of points in a
fibre, pay for the induction when all retained points have one image.
The agreement double count adapts Quang Dao's proof, as in `LocalIncidence`.
-/
set_option autoImplicit false
namespace ProximityGap.LocalIncidence
open MvPolynomial Finset
noncomputable section
variable {F σ τ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- A finite fibre cannot contain the whole zero locus of a positive-dimensional ideal. -/
theorem exists_fiber_cut (P : Ideal (MvPolynomial σ F))
    (hd : 0 < (affineHilbertPolynomial P).natDegree)
    (f : τ → MvPolynomial σ F) (y : τ → F)
    (hfinite : {x : σ → F | ∀ i, aeval x (f i) = y i}.Finite) :
    ∃ i, f i - C (y i) ∉ P := by
  classical
  by_contra! h
  have hfin : (zeroLocus F P).Finite := hfinite.subset (by
    intro x hx i
    have he := hx (f i - C (y i)) (h i)
    simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero] using he)
  have hz := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp hfin
  omega

/-- A fibre intersection on a prime of dimension d costs at most degree(P) R^d.
Only the coordinate degrees must be at most R; the fibre size is unrestricted. -/
theorem card_fiber_le {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (f : τ → MvPolynomial σ F) (y : τ → F) {R : ℚ} (hR : 0 ≤ R)
    (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R)
    (hfinite : {x : σ → F | ∀ i, aeval x (f i) = y i}.Finite)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (himage : ∀ x ∈ S, ∀ i, aeval x (f i) = y i) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (affineHilbertPolynomial P).natDegree = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing P S with
  | zero =>
    have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
    have hcard := Set.ncard_le_ncard (show (S : Set (σ → F)) ⊆ zeroLocus F P from
      fun x hx => hS x hx) hf.1
    rw [Set.ncard_coe_finset] at hcard
    rw [pow_zero, mul_one]
    exact (Nat.cast_le.mpr hcard).trans hf.2
  | succ e ih =>
    obtain ⟨i, hi⟩ := exists_fiber_cut P (by omega) f y hfinite
    let g := f i - C (y i)
    have hgdeg : (g.totalDegree : ℚ) ≤ R :=
      (Nat.cast_le.mpr ((totalDegree_sub _ _).trans (by simp))).trans (hdeg i)
    have heq : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = S := by
      apply Set.inter_eq_left.mpr
      intro x hx
      change aeval x (f i - C (y i)) = 0
      rw [map_sub, aeval_C, Algebra.algebraMap_self_apply, himage x hx i, sub_self]
    have hbound := ncard_inter_cut_le_of_retained_le
      (1 : MvPolynomial σ F) hi (le_refl g.totalDegree) S
      (fun x hx => ⟨hS x hx, by simp⟩) (pow_nonneg hR e) (fun Q hQ => ?_)
    · rw [heq, Set.ncard_coe_finset] at hbound
      apply hbound.trans
      calc
        _ ≤ R * affineDegree P * R ^ e :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgdeg (affineDegree_nonneg P)) (pow_nonneg hR e)
        _ = _ := by rw [pow_succ]; ring
    have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
    have : Q.IsPrime := hmin.isPrime
    have hdim : (affineHilbertPolynomial Q).natDegree = e := by
      have := principalCut_natDegree_affineHilbertPolynomial_add_one hi hmin
      omega
    have hchild := ih (P := Q) (S := S.filter (· ∈ zeroLocus F Q))
      (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => himage x (mem_filter.mp hx).1) hdim
    have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
        (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
    rw [heqQ, Set.ncard_coe_finset]
    exact hchild

omit [IsAlgClosed F] in
/-- An incidence induction with a separate geometric bound on each single-image
subfamily. This interface also permits rational maps on principal open sets. -/
theorem card_le_of_fiber_bound {P : Ideal (MvPolynomial σ F)} [hP : P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (π : (σ → F) → τ)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (hfiber : ∀ (Q : Ideal (MvPolynomial σ F)) [Q.IsPrime] (T : Finset (σ → F)),
      T ⊆ S → (∀ x ∈ T, x ∈ zeroLocus F Q) → ∀ y : τ, (∀ x ∈ T, π x = y) →
      (T.card : ℚ) ≤ affineDegree Q * R ^ (affineHilbertPolynomial Q).natDegree)
    (htests : ∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T, π x ≠
      π z) → LocalCuts r A R T) :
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
    by_cases htwo : ∃ x ∈ S, ∃ z ∈ S, π x ≠
        π z
    swap
    · obtain hS0 | ⟨x, hx⟩ := S.eq_empty_or_nonempty
      · subst S
        simpa using mul_nonneg (affineDegree_nonneg P)
          (pow_nonneg (zero_le_one.trans hR) (e + 1))
      have himage : ∀ z ∈ S, π z = π x := by
        intro z hz
        by_contra hn
        exact htwo ⟨z, hz, x, hx, hn⟩
      simpa only [hd] using hfiber P S (Subset.refl _) hS (π x) himage
    obtain ⟨u, b, cuts, hu, hratio, hf⟩ := htests S (Subset.refl _) htwo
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
        (fun P _ T hT => hfiber P T (hT.trans (filter_subset _ _)))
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

/-- Local agreement tests are needed only when two different images occur.
Finite fibres are controlled by their defining coordinate degrees, with no
restriction on their multiplicity or on their cardinality. -/
theorem card_le_of_finite_map {P : Ideal (MvPolynomial σ F)} [hP : P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (f : τ → MvPolynomial σ F)
    (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R)
    (hfinite : ∀ y : τ → F, {x : σ → F | ∀ i, aeval x (f i) = y i}.Finite)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T, (fun i => aeval x (f i)) ≠
      (fun i => aeval z (f i))) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  apply card_le_of_fiber_bound r hR (fun x i => aeval x (f i)) S hS hA _ htests
  intro Q _ T _ hT y hy
  exact card_fiber_le f y (zero_le_one.trans hR) hdeg (hfinite y) T hT
    (fun x hx i => congrFun (hy x hx) i)

/-- A nonzero hypersurface carries at most its degree times `R` to the
ambient dimension minus one, when local cuts exist on subfamilies with two
distinct images under a finite map. -/
theorem hypersurface_of_finite_map
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (f : τ → MvPolynomial σ F)
    (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R)
    (hfinite : ∀ y : τ → F, {x : σ → F | ∀ i, aeval x (f i) = y i}.Finite)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ≠ 0)
    (hS : ∀ x ∈ S, aeval x g = 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T, (fun i => aeval x (f i)) ≠
      (fun i => aeval z (f i))) → LocalCuts r A R T) :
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
  have hchild := card_le_of_finite_map (P := Q) r hR f hdeg hfinite (S.filter (· ∈ zeroLocus F Q))
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun T hT => htests T (hT.trans (filter_subset _ _)))
  have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
      (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
  rw [heqQ, Set.ncard_coe_finset]
  simpa only [hdim] using hchild

#print axioms hypersurface_of_finite_map
#print axioms card_le_of_fiber_bound
#print axioms exists_fiber_cut
#print axioms card_fiber_le
#print axioms card_le_of_finite_map
end
end ProximityGap.LocalIncidence
