/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Quang Dao
Modifications (c) 2026 Proximity Prize Contributors.
New contributions are released under both MIT and Apache-2.0. See LICENSE-MIT and LICENSE.
-/
import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
import ArkLib.Research.ProximityGap.Frontier.PinnedTaylor

/-! # Incidence with cuts chosen afresh on each finite subfamily

The agreement relation stays fixed. The equations used to represent that relation
are allowed to depend on the points retained at each step. The double count
adapts the proof of `MvPolynomial.card_le_prod_of_agreement_off_excluded`
by Quang Dao (ArkLib, Apache-2.0) to these varying cut degrees.
-/
set_option autoImplicit false
namespace ProximityGap.LocalIncidence
open MvPolynomial Finset
noncomputable section
variable {F σ ι : Type*} [Field F] [IsAlgClosed F] [Finite σ] [Fintype ι]

/-- Every prime with a rational point has affine degree at least one.
Use the coordinate cuts through that point in the sharp incidence bound. -/
theorem one_le_degree {P : Ideal (MvPolynomial σ F)} [P.IsPrime] (x : σ → F)
    (hx : x ∈ zeroLocus F P) : (1 : ℚ) ≤ affineDegree P := by
  classical
  let _ := Fintype.ofFinite σ
  let cuts : σ → MvPolynomial σ F := fun i => X i - C (x i)
  have hdeg (i : σ) : (cuts i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have huni : ∀ T : Finset σ, T.card = Fintype.card σ → Set.Subsingleton
      {y : σ → F | y ∈ zeroLocus F P ∧ aeval y (1 : MvPolynomial σ F) ≠ 0 ∧
        ∀ i ∈ T, aeval y (cuts i) = 0} := by
    intro T hT y hy z hz
    have ht : T = univ := eq_univ_of_card T hT
    subst T
    ext i
    have h₁ := hy.2.2 i (mem_univ _)
    have h₂ := hz.2.2 i (mem_univ _)
    simp only [cuts, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply] at h₁ h₂
    exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm
  have hh := card_le_of_agreement_of_subsingleton_sharp (P := P) (1 : MvPolynomial σ F)
    cuts hdeg le_rfl huni {x} (by simpa using hx) (by
      intro y hy
      have : y = x := mem_singleton.mp hy
      subst y
      simp [cuts, Nat.card_eq_fintype_card])
  simpa only [card_singleton, Nat.cast_one, Nat.sub_self, zero_add, one_mul,
    div_one, one_pow, mul_one] using hh

/-- A set of pinned sites and bounded-degree tests on the other sites. Each unpinned
site must fail on some member, so it cuts properly on any prime containing the set. -/
def LocalCuts (r : (σ → F) → ι → Prop) (A : ℕ) (R : ℚ) (T : Finset (σ → F)) : Prop :=
  ∃ (u : Finset ι) (b : ℕ) (cuts : ι → MvPolynomial σ F), u.card < A ∧
    (((Fintype.card ι - u.card) * b : ℕ) : ℚ) ≤ R * ((A - u.card : ℕ) : ℚ) ∧
    ∀ i ∉ u, (cuts i).totalDegree ≤ b ∧ (∃ x ∈ T, ¬ r x i) ∧
      ∀ x ∈ T, (r x i ↔ aeval x (cuts i) = 0)

/-- A local incidence bound. It suffices to find a representation on each
nonsingleton subset of the initial points. No growing list of equations is needed. -/
theorem card_le {P : Ideal (MvPolynomial σ F)} [hP : P.IsPrime]
    (r : (σ → F) → ι → Prop) {A : ℕ} {R : ℚ} (hR : 1 ≤ R)
    (S : Finset (σ → F)) (hS : ∀ x ∈ S, x ∈ zeroLocus F P)
    (hA : ∀ x ∈ S, A ≤ {i | r x i}.ncard)
    (htests : ∀ T ⊆ S, 1 < T.card → LocalCuts r A R T) :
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
    by_cases hsmall : S.card ≤ 1
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simpa using mul_nonneg (affineDegree_nonneg P) (pow_nonneg (zero_le_one.trans hR) (e + 1))
      apply (show (S.card : ℚ) ≤ 1 by exact_mod_cast hsmall).trans
      exact one_le_mul_of_one_le_of_one_le (one_le_degree x (hS x hx)) (one_le_pow₀ hR)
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

#print axioms one_le_degree
#print axioms card_le
end
end ProximityGap.LocalIncidence
