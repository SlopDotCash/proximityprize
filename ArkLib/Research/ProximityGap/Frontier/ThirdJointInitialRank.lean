/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointKernelRank

/-! # Multiplicative initial terms for third-contact kernel families

Strict initial coefficients multiply without elimination. A family with distinct
initial weights gives independent kernels over every field. This is a modular
interface for arbitrarily large product families, without inverse coefficient tables.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointInitialRank
open MvPolynomial Finset Module ThirdTaylorParent
noncomputable section
variable {F : Type*} [Field F]
variable {A : Type*} [AddCommMonoid A] [LinearOrder A] [IsOrderedCancelAddMonoid A]

/-- A unit coefficient whose weight is strictly less than every other term's. -/
def Initial (w : Exp →+ A) (P : MvPolynomial (Fin 4) F) (e : Exp) : Prop :=
  P.coeff e = 1 ∧ ∀ d ∈ P.support, d ≠ e → w e < w d

/-- The strict initial coefficient survives multiplication in every characteristic. -/
theorem initial_mul (w : Exp →+ A) {P Q : MvPolynomial (Fin 4) F} {a b : Exp}
    (hP : Initial w P a) (hQ : Initial w Q b) : Initial w (P * Q) (a+b) := by
  classical
  have hminP : ∀ d ∈ P.support, w a ≤ w d := by
    intro d hd
    by_cases he : d = a
    · subst d; rfl
    · exact (hP.2 d hd he).le
  have hminQ : ∀ d ∈ Q.support, w b ≤ w d := by
    intro d hd
    by_cases he : d = b
    · subst d; rfl
    · exact (hQ.2 d hd he).le
  constructor
  · rw [coeff_mul]
    rw [sum_eq_single (a,b)]
    · simp [hP.1, hQ.1]
    · intro x hx hne
      by_contra hz
      have hp : P.coeff x.1 ≠ 0 := (mul_ne_zero_iff.mp hz).1
      have hq : Q.coeff x.2 ≠ 0 := (mul_ne_zero_iff.mp hz).2
      have he := mem_antidiagonal.mp hx
      have hew : w x.1 + w x.2 = w a + w b := by rw [← map_add, he, map_add]
      have hleP := hminP x.1 (mem_support_iff.mpr hp)
      have hleQ := hminQ x.2 (mem_support_iff.mpr hq)
      by_cases ha : x.1 = a
      · have hb : x.2 = b := by simpa [ha] using he
        exact hne (Prod.ext ha hb)
      · have hlt := add_lt_add_of_lt_of_le (hP.2 _ (mem_support_iff.mpr hp) ha) hleQ
        exact (ne_of_lt hlt) hew.symm
    · intro hn
      exact (hn (mem_antidiagonal.mpr rfl)).elim
  · intro e he hne
    obtain ⟨a',ha,b',hb,rfl⟩ := mem_add.mp (support_mul _ _ he)
    rw [map_add, map_add]
    by_cases haa : a' = a
    · have hbb : b' ≠ b := by intro h; exact hne (by rw [haa,h])
      exact add_lt_add_of_le_of_lt (hminP _ ha) (hQ.2 _ hb hbb)
    · exact add_lt_add_of_lt_of_le (hP.2 _ ha haa) (hminQ _ hb)

/-- Products indexed by distinct initial weights are linearly independent. -/
theorem independent {ι : Type*} (w : Exp →+ A)
    (P : ι → MvPolynomial (Fin 4) F) (pivot : ι → Exp)
    (hP : ∀ i, Initial w (P i) (pivot i))
    (hinj : Function.Injective (fun i => w (pivot i))) : LinearIndependent F P := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a ha i hi
  by_contra hn
  let u := s.filter (fun j => a j ≠ 0)
  have hu : u.Nonempty := ⟨i, by simp [u,hi,hn]⟩
  obtain ⟨j,hj,hmin⟩ := u.exists_min_image (fun k => w (pivot k)) hu
  have hjs : j ∈ s := (mem_filter.mp hj).1
  have hjn : a j ≠ 0 := (mem_filter.mp hj).2
  have he := congrArg (lcoeff F (pivot j)) ha
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
  have hs : ∑ k ∈ s, a k * (P k).coeff (pivot j) = a j := by
    rw [sum_eq_single j]
    · simp [(hP j).1]
    · intro k hk hkj
      by_cases hak : a k = 0
      · simp [hak]
      · have hku : k ∈ u := mem_filter.mpr ⟨hk,hak⟩
        have hle := hmin k hku
        have hneq : pivot j ≠ pivot k := by
          intro heq
          exact hkj (hinj (congrArg w heq.symm))
        have hz : (P k).coeff (pivot j) = 0 := by
          by_contra hz
          have hlt := (hP k).2 _ (mem_support_iff.mpr hz) hneq
          exact (not_lt_of_ge hle) hlt
        simp [hz]
    · exact fun h => (h hjs).elim
  change (∑ k ∈ s, a k * (P k).coeff (pivot j)) = 0 at he
  exact hjn (hs.symm.trans he)

/-- An arbitrary finite product family saves one rank per distinct initial term. -/
theorem rank_of_initials {ι : Type*} [Fintype ι] (w : Exp →+ A)
    (S : Finset Exp) (c : ℕ) (P : ι → MvPolynomial (Fin 4) F) (pivot : ι → Exp)
    (hP : ∀ i, Initial w (P i) (pivot i))
    (hinj : Function.Injective (fun i => w (pivot i)))
    (hS : ∀ i, (P i).support ⊆ S)
    (ho : ∀ i, taylor (P i) ∈ restrictWeightedOrder outputWeight c) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict (restrictSupport F (S : Set Exp)))) +
      Fintype.card ι ≤ S.card := by
  classical
  let V := restrictSupport F (S : Set Exp)
  let _ : Module.Finite F V := Module.Finite.of_basis (basisRestrictSupport F _)
  let T := ((weightedTruncation outputWeight c).comp
    (taylor (K := F)).toLinearMap).domRestrict V
  let family (i : ι) : LinearMap.ker T :=
    ⟨⟨P i, hS i⟩, (weightedTruncation_eq_zero_iff _ _ _).mpr (ho i)⟩
  have hind : LinearIndependent F family :=
    LinearIndependent.of_comp (V.subtype.comp (LinearMap.ker T).subtype)
      (independent w P pivot hP hinj)
  have hdim := hind.fintype_card_le_finrank
  have hrank := T.finrank_range_add_finrank_ker
  have hcard : finrank F V = S.card := by
    rw [Module.finrank_eq_card_basis (basisRestrictSupport F _),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change finrank F (LinearMap.range T) + Fintype.card ι ≤ S.card
  omega

#print axioms initial_mul
#print axioms independent
#print axioms rank_of_initials
end
end ProximityGap.ThirdJointInitialRank
