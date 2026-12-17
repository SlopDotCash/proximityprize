/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FiberCutIncidence

/-! # Finite rational charts in the local incidence induction

A chart f_i/q is used only where q is nonzero. Its fibre equations
f_i-y_i*q have degree at most the maximum of the numerator and denominator
degrees. No product of degrees or number of sheets enters the bound.
This includes affine charts of projective maps when the chart fibres are finite.
-/
set_option autoImplicit false
namespace ProximityGap.LocalIncidence
open MvPolynomial Finset
noncomputable section
variable {F σ τ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- Some rational fibre equation cuts properly on every positive-dimensional
prime meeting the denominator's principal open set. -/
theorem exists_rational_fiber_cut {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (q : MvPolynomial σ F) (hq : q ∉ P)
    (hd : 0 < (affineHilbertPolynomial P).natDegree)
    (f : τ → MvPolynomial σ F) (y : τ → F)
    (hfinite : {x : σ → F | aeval x q ≠ 0 ∧
      ∀ i, aeval x (f i) = y i * aeval x q}.Finite) :
    ∃ i, f i - C (y i) * q ∉ P := by
  classical
  by_contra! h
  have hreg : IsLeftRegular (Ideal.Quotient.mk P q) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hfin : {x : σ → F | x ∈ zeroLocus F P ∧ aeval x q ≠ 0}.Finite :=
    hfinite.subset (by
      intro x hx
      refine ⟨hx.2, fun i => ?_⟩
      have he := hx.1 (f i - C (y i) * q) (h i)
      simpa only [map_sub, map_mul, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero] using he)
  have hz := (finite_principalOpen_iff_natDegree_affineHilbertPolynomial_eq_zero hreg).mp hfin
  omega

/-- A finite rational fibre on an open prime of dimension d has at most
 degree(P) R^d selected points. Denominator degree is paid once per cut. -/
theorem card_rational_fiber_le {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (f : τ → MvPolynomial σ F) (q : MvPolynomial σ F) (y : τ → F)
    {R : ℚ} (hR : 0 ≤ R) (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R)
    (hqdeg : (q.totalDegree : ℚ) ≤ R)
    (hfinite : {x : σ → F | aeval x q ≠ 0 ∧
      ∀ i, aeval x (f i) = y i * aeval x q}.Finite)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P ∧ aeval x q ≠ 0)
    (himage : ∀ x ∈ S, ∀ i, aeval x (f i) = y i * aeval x q) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (affineHilbertPolynomial P).natDegree = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing P S with
  | zero =>
    have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
    have hcard := Set.ncard_le_ncard (show (S : Set (σ → F)) ⊆ zeroLocus F P from
      fun x hx => (hS x hx).1) hf.1
    rw [Set.ncard_coe_finset] at hcard
    rw [pow_zero, mul_one]
    exact (Nat.cast_le.mpr hcard).trans hf.2
  | succ e ih =>
    obtain hS0 | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · subst S
      simpa using mul_nonneg (affineDegree_nonneg P) (pow_nonneg hR (e + 1))
    have hq : q ∉ P := fun h => (hS x hx).2 ((hS x hx).1 q h)
    obtain ⟨i, hi⟩ := exists_rational_fiber_cut q hq (by omega) f y hfinite
    let g := f i - C (y i) * q
    have hgdeg : (g.totalDegree : ℚ) ≤ R := by
      have h : g.totalDegree ≤ max (f i).totalDegree q.totalDegree :=
        (totalDegree_sub _ _).trans (max_le_max le_rfl (by
          simpa only [totalDegree_C, zero_add] using totalDegree_mul (C (y i)) q))
      apply (Nat.cast_le.mpr h).trans
      rw [Nat.cast_max]
      exact max_le (hdeg i) hqdeg
    have heq : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = S := by
      apply Set.inter_eq_left.mpr
      intro x hx
      change aeval x (f i - C (y i) * q) = 0
      rw [map_sub, map_mul, aeval_C, Algebra.algebraMap_self_apply, himage x hx i, sub_self]
    have hbound := ncard_inter_cut_le_of_retained_le q hi (le_refl g.totalDegree) S
      hS (pow_nonneg hR e) (fun Q hQ => ?_)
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
      (fun x hx => ⟨(mem_filter.mp hx).2, (hS x (mem_filter.mp hx).1).2⟩)
      (fun x hx => himage x (mem_filter.mp hx).1) hdim
    have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
        (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
    rw [heqQ, Set.ncard_coe_finset]
    exact hchild

/-- Finite rational charts obey the same incidence estimate as polynomial maps.
There is no fibre-multiplicity guard and no extra factor for the denominator. -/
theorem card_le_of_rational_map {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (f : τ → MvPolynomial σ F) (q : MvPolynomial σ F)
    (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R) (hqdeg : (q.totalDegree : ℚ) ≤ R)
    (hfinite : ∀ y : τ → F, {x : σ → F | aeval x q ≠ 0 ∧
      ∀ i, aeval x (f i) = y i * aeval x q}.Finite)
    (π : (σ → F) → τ → F) (S : Finset (σ → F))
    (hS : ∀ x ∈ S, x ∈ zeroLocus F P ∧ aeval x q ≠ 0)
    (hπ : ∀ x ∈ S, ∀ i, aeval x (f i) = π x i * aeval x q)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T, π x ≠ π z) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ affineDegree P * R ^ (affineHilbertPolynomial P).natDegree := by
  apply card_le_of_fiber_bound r hR π S (fun x hx => (hS x hx).1) hA _ htests
  intro Q _ T hT hQ y hy
  apply card_rational_fiber_le f q y (zero_le_one.trans hR) hdeg hqdeg (hfinite y) T
    (fun x hx => ⟨hQ x hx, (hS x (hT hx)).2⟩)
  intro x hx i
  rw [hπ x (hT hx) i, hy x hx]

/-- A nonzero hypersurface carries at most its degree times `R` to the
ambient dimension minus one, when local cuts exist on subfamilies with two
distinct images under a finite rational map on the denominator open set. -/
theorem hypersurface_of_rational_map
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (f : τ → MvPolynomial σ F) (q : MvPolynomial σ F)
    (hdeg : ∀ i, ((f i).totalDegree : ℚ) ≤ R) (hqdeg : (q.totalDegree : ℚ) ≤ R)
    (hfinite : ∀ y : τ → F, {x : σ → F | aeval x q ≠ 0 ∧
      ∀ i, aeval x (f i) = y i * aeval x q}.Finite)
    (π : (σ → F) → τ → F)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ≠ 0)
    (hS : ∀ x ∈ S, aeval x g = 0)
    (hq : ∀ x ∈ S, aeval x q ≠ 0)
    (hπ : ∀ x ∈ S, ∀ i, aeval x (f i) = π x i * aeval x q)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T, π x ≠ π z) → LocalCuts r A R T) :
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
  have hchild := card_le_of_rational_map (P := Q) r hR f q hdeg hqdeg hfinite π
    (S.filter (· ∈ zeroLocus F Q))
    (fun x hx => ⟨(mem_filter.mp hx).2, hq x (mem_filter.mp hx).1⟩)
    (fun x hx => hπ x (mem_filter.mp hx).1)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun T hT => htests T (hT.trans (filter_subset _ _)))
  have heqQ : (S : Set (σ → F)) ∩ zeroLocus F Q =
      (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
  rw [heqQ, Set.ncard_coe_finset]
  simpa only [hdim] using hchild

#print axioms hypersurface_of_rational_map
#print axioms exists_rational_fiber_cut
#print axioms card_rational_fiber_le
#print axioms card_le_of_rational_map
end
end ProximityGap.LocalIncidence
