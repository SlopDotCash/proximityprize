/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FiniteFibreIncidence

/-! # One degree budget for an ordered family of regular charts

The first nonvanishing selector chooses a chart. On an irreducible component,
the first selector not in its prime ideal works off a proper section; recurse
on that section, whose dimension is one smaller. Consequently the price depends
on dimension, not on the number of selectors. This is useful for derivative
strata of a polar intersection. Local incidence tests remain explicit inputs.

The principal-section assembly follows the affine incidence proofs of Quang Dao
(ArkLib, Apache-2.0), using the downstream finite-fibre extension.
-/
set_option autoImplicit false
namespace ProximityGap.StratifiedPolarIncidence
open MvPolynomial Finset ProximityGap.LocalIncidence
noncomputable section

/-- Dimension recursion: an open chart plus its proper boundary. -/
def price (R E : ℚ) : ℕ → ℚ
  | 0 => 1
  | d + 1 => R ^ (d + 1) + E * price R E d

theorem price_nonneg {R E : ℚ} (hR : 0 ≤ R) (hE : 0 ≤ E) (d : ℕ) :
    0 ≤ price R E d := by
  induction d with
  | zero => simp [price]
  | succ d ih => exact add_nonneg (pow_nonneg hR _) (mul_nonneg hE ih)

theorem price_two (R E : ℚ) : price R E 2 = R^2 + E*R + E^2 := by
  simp [price]
  ring

variable {F σ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- The first nonzero member of an ordered polynomial family at a point. -/
def stratum {t : ℕ} (s : Fin t → MvPolynomial σ F) (i : Fin t) (x : σ → F) : Prop :=
  (∀ j < i, aeval x (s j) = 0) ∧ aeval x (s i) ≠ 0

/-- Incidence on finitely many charts with a shared proper-boundary budget.
There is no factor depending on `t`. The selectors must cover the listed points;
points where all selectors vanish are deliberately excluded. -/
theorem prime_card_le {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    {t E : ℕ} (s : Fin t → MvPolynomial σ F) (hs : ∀ i, (s i).totalDegree ≤ E)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hcover : ∀ x ∈ S, ∃ i, aeval x (s i) ≠ 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ i T, T ⊆ S → (∀ x ∈ T, stratum s i x) →
      R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ affineDegree P * price R E (affineHilbertPolynomial P).natDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, (affineHilbertPolynomial P).natDegree = d := ⟨_, rfl⟩
  rw [hd]
  induction d generalizing P S with
  | zero =>
    have hf := finite_zeroLocus_and_ncard_le_affineDegree (K := F) P hd
    have hc := Set.ncard_le_ncard (show (S : Set (σ → F)) ⊆ zeroLocus F P from
      fun x hx => hS x hx) hf.1
    rw [Set.ncard_coe_finset] at hc
    simpa [price] using (Nat.cast_le.mpr hc).trans hf.2
  | succ d ih =>
    by_cases hempty : S = ∅
    · subst S
      simpa using mul_nonneg (affineDegree_nonneg P)
        (price_nonneg (zero_le_one.trans hR) (Nat.cast_nonneg E) (d + 1))
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨i, hi⟩ := hcover x hx
    let candidates := Finset.univ.filter fun j => s j ∉ P
    have hn : candidates.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,
      fun h => hi (hS x hx _ h)⟩⟩
    let j := candidates.min' hn
    have hj : s j ∉ P := (mem_filter.mp (min'_mem candidates hn)).2
    have hbefore : ∀ i < j, s i ∈ P := by
      intro i hij
      by_contra hi
      have hle : j ≤ i := min'_le candidates i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      exact (not_le_of_gt hij) hle
    let regular := S.filter fun x => aeval x (s j) ≠ 0
    have hreg := card_le_of_large (P := P) r hR regular
      (fun x hx => hS x (mem_filter.mp hx).1)
      (fun x hx => hA x (mem_filter.mp hx).1) (by
        intro T hT hbig
        apply htests j T (hT.trans (filter_subset _ _)) ?_ hbig
        intro x hx
        have hm := mem_filter.mp (hT hx)
        exact ⟨fun i hi => hS x hm.1 _ (hbefore i hi), hm.2⟩)
    rw [hd] at hreg
    have hboundary := ncard_inter_cut_le_of_retained_le (P := P)
      (1 : MvPolynomial σ F) hj (hs j) S
      (fun x hx => ⟨hS x hx, by simp⟩)
      (price_nonneg (zero_le_one.trans hR) (Nat.cast_nonneg E) d) (fun Q hQ => ?_)
    · have he : (S : Set (σ → F)) ∩ {x | aeval x (s j) = 0} =
          (↑(S.filter fun x => ¬aeval x (s j) ≠ 0) : Set (σ → F)) := by
        ext x
        simp
      rw [he, Set.ncard_coe_finset] at hboundary
      have hsplit := card_filter_add_card_filter_not (s := S)
        (p := fun x => aeval x (s j) ≠ 0)
      have hsplitQ : (S.card : ℚ) = (regular.card : ℚ) +
          ((S.filter fun x => ¬aeval x (s j) ≠ 0).card : ℚ) := by
        exact_mod_cast hsplit.symm
      rw [hsplitQ, price]
      nlinarith [add_le_add hreg hboundary]
    have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
    have : Q.IsPrime := hmin.isPrime
    have hdim : (affineHilbertPolynomial Q).natDegree = d := by
      have := principalCut_natDegree_affineHilbertPolynomial_add_one hj hmin
      omega
    have hchild := ih (P := Q) (S := S.filter (· ∈ zeroLocus F Q))
      (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => hcover x (mem_filter.mp hx).1)
      (fun x hx => hA x (mem_filter.mp hx).1)
      (fun i T hT => htests i T (hT.trans (filter_subset _ _))) hdim
    have he : (S : Set (σ → F)) ∩ zeroLocus F Q =
        (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
    rw [he, Set.ncard_coe_finset]
    exact hchild

/-- A nonzero hypersurface pays one shared chart budget, even if it is
reducible or nonreduced. No assumption on a first separant is needed. -/
theorem hypersurface_card_le
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    {t E : ℕ} (s : Fin t → MvPolynomial σ F) (hs : ∀ i, (s i).totalDegree ≤ E)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ≠ 0)
    (hS : ∀ x ∈ S, aeval x g = 0)
    (hcover : ∀ x ∈ S, ∃ i, aeval x (s i) ≠ 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ i T, T ⊆ S → (∀ x ∈ T, stratum s i x) →
      R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (g.totalDegree : ℚ) * price R E (Nat.card σ - 1) := by
  classical
  have hb := ncard_inter_cut_le_of_retained_le (P := ⊥)
    (1 : MvPolynomial σ F) (f := g) (by simpa only [Ideal.mem_bot] using hg)
    (le_refl g.totalDegree) S (fun x _ => ⟨by simp, by simp⟩)
    (price_nonneg (zero_le_one.trans hR) (Nat.cast_nonneg E) (Nat.card σ - 1))
    (fun P hP => ?_)
  · have he : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = (S : Set (σ → F)) :=
      Set.inter_eq_left.mpr (fun x hx => hS x hx)
    simpa only [he, Set.ncard_coe_finset, affineDegree_bot, mul_one] using hb
  have hmin : P ∈ (Ideal.span {g}).minimalPrimes := by
    simpa only [bot_sup_eq] using (Ideal.mem_retainedMinimalPrimes.mp hP).1
  have : P.IsPrime := hmin.isPrime
  have hd : (affineHilbertPolynomial P).natDegree = Nat.card σ - 1 := by
    have := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hg hmin
    omega
  have hchild := prime_card_le (P := P) r hR s hs (S.filter (· ∈ zeroLocus F P))
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hcover x (mem_filter.mp hx).1)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun i T hT => htests i T (hT.trans (filter_subset _ _)))
  have he : (S : Set (σ → F)) ∩ zeroLocus F P =
      (↑(S.filter (· ∈ zeroLocus F P)) : Set (σ → F)) := by ext; simp
  rw [he, Set.ncard_coe_finset]
  simpa only [hd] using hchild

/-- A proper section of a prime starts the chart recursion one dimension lower. -/
theorem prime_cut_card_le {P : Ideal (MvPolynomial σ F)} [P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    {t E : ℕ} (s : Fin t → MvPolynomial σ F) (hs : ∀ i, (s i).totalDegree ≤ E)
    (S : Finset (σ → F)) (g : MvPolynomial σ F) (hg : g ∉ P)
    (hS : ∀ x ∈ S, x ∈ zeroLocus F P) (hgS : ∀ x ∈ S, aeval x g = 0)
    (hcover : ∀ x ∈ S, ∃ i, aeval x (s i) ≠ 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ i T, T ⊆ S → (∀ x ∈ T, stratum s i x) →
      R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (g.totalDegree : ℚ) * affineDegree P *
      price R E ((affineHilbertPolynomial P).natDegree - 1) := by
  classical
  have hb := ncard_inter_cut_le_of_retained_le (P := P)
    (1 : MvPolynomial σ F) (f := g) hg (le_refl g.totalDegree) S
    (fun x hx => ⟨hS x hx, by simp⟩)
    (price_nonneg (zero_le_one.trans hR) (Nat.cast_nonneg E)
      ((affineHilbertPolynomial P).natDegree - 1)) (fun Q hQ => ?_)
  · have he : (S : Set (σ → F)) ∩ {x | aeval x g = 0} = (S : Set (σ → F)) :=
      Set.inter_eq_left.mpr (fun x hx => hgS x hx)
    simpa only [he, Set.ncard_coe_finset] using hb
  have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
  have : Q.IsPrime := hmin.isPrime
  have hd : (affineHilbertPolynomial Q).natDegree =
      (affineHilbertPolynomial P).natDegree - 1 := by
    have := principalCut_natDegree_affineHilbertPolynomial_add_one hg hmin
    omega
  have hchild := prime_card_le (P := Q) r hR s hs (S.filter (· ∈ zeroLocus F Q))
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hcover x (mem_filter.mp hx).1)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun i T hT => htests i T (hT.trans (filter_subset _ _)))
  have he : (S : Set (σ → F)) ∩ zeroLocus F Q =
      (↑(S.filter (· ∈ zeroLocus F Q)) : Set (σ → F)) := by ext; simp
  rw [he, Set.ncard_coe_finset]
  simpa only [hd] using hchild

/-- Two proper equations share one chart budget in ambient dimension minus two.
Properness is geometric, on every minimal prime of the first equation. -/
theorem proper_pair_card_le
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    {t E : ℕ} (s : Fin t → MvPolynomial σ F) (hs : ∀ i, (s i).totalDegree ≤ E)
    (S : Finset (σ → F)) (f g : MvPolynomial σ F) (hf : f ≠ 0)
    (hproper : ∀ P ∈ (Ideal.span {f}).minimalPrimes, g ∉ P)
    (hfS : ∀ x ∈ S, aeval x f = 0) (hgS : ∀ x ∈ S, aeval x g = 0)
    (hcover : ∀ x ∈ S, ∃ i, aeval x (s i) ≠ 0)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ i T, T ⊆ S → (∀ x ∈ T, stratum s i x) →
      R < (T.card : ℚ) → LocalCuts r A R T) :
    (S.card : ℚ) ≤ (f.totalDegree : ℚ) * (g.totalDegree : ℚ) *
      price R E (Nat.card σ - 2) := by
  classical
  have hb := ncard_inter_cut_le_of_retained_le (P := ⊥)
    (1 : MvPolynomial σ F) (f := f) (by simpa only [Ideal.mem_bot] using hf)
    (le_refl f.totalDegree) S (fun x _ => ⟨by simp, by simp⟩)
    (mul_nonneg (Nat.cast_nonneg g.totalDegree)
      (price_nonneg (zero_le_one.trans hR) (Nat.cast_nonneg E) (Nat.card σ - 2)))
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
  have hchild := prime_cut_card_le (P := P) r hR s hs
    (S.filter (· ∈ zeroLocus F P)) g (hproper P hmin)
    (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hgS x (mem_filter.mp hx).1)
    (fun x hx => hcover x (mem_filter.mp hx).1)
    (fun x hx => hA x (mem_filter.mp hx).1)
    (fun i T hT => htests i T (hT.trans (filter_subset _ _)))
  have he : (S : Set (σ → F)) ∩ zeroLocus F P =
      (↑(S.filter (· ∈ zeroLocus F P)) : Set (σ → F)) := by ext; simp
  rw [he, Set.ncard_coe_finset]
  simpa only [hd, mul_assoc, mul_comm (g.totalDegree : ℚ) (affineDegree P)] using hchild

/-- The dimension-three charge has only three boundary terms. -/
theorem price_three (R E : ℚ) : price R E 3 = R^3 + E*R^2 + E^2*R + E^3 := by
  simp [price]
  ring

/-- When the boundary degree is small compared with the incidence ratio, the
entire recursion is controlled by a geometric series. -/
theorem price_mul_gap {R E : ℚ} (_hR : 0 ≤ R) (hE : 0 ≤ E) (_hER : E ≤ R) (d : ℕ) :
    (R - E) * price R E d ≤ R ^ (d + 1) := by
  induction d with
  | zero => simp [price]; exact hE
  | succ d ih =>
    simp only [price, pow_succ] at *
    nlinarith [mul_le_mul_of_nonneg_left ih hE]

/-- Relative overhead, uniform in the number of charts and in the degree cap.
For weighted pinned cuts one may take `q = 2*k`, because `q*E ≤ R`. -/
theorem price_relative {R E q : ℚ} (hR : 0 < R) (hE : 0 ≤ E)
    (hq : 1 ≤ q) (hbudget : q * E ≤ R) (d : ℕ) :
    (q - 1) * price R E d ≤ q * R ^ d := by
  have hER : E ≤ R := (le_mul_of_one_le_left hE hq).trans hbudget
  have hg := price_mul_gap hR.le hE hER d
  have hp := price_nonneg hR.le hE d
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hmul := mul_le_mul_of_nonneg_left hg hq0
  have hb := mul_le_mul_of_nonneg_right hbudget hp
  rw [pow_succ] at hmul
  apply (mul_le_mul_iff_left₀ hR).mp
  nlinarith

#print axioms price_nonneg
#print axioms price_two
#print axioms prime_card_le
#print axioms hypersurface_card_le
#print axioms prime_cut_card_le
#print axioms proper_pair_card_le
#print axioms price_three
#print axioms price_mul_gap
#print axioms price_relative
end
end ProximityGap.StratifiedPolarIncidence
