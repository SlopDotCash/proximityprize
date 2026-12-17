/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticParentFinite
import ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots

/-! # Explicit source containment for quadratic Taylor parents

The support envelope is integral: reduction of coefficients in any
characteristic can only delete monomials. Residual monomials are counted
once for a common parent, not separately for its terms.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorParentSupport
open MvPolynomial Finset Module
open QuadraticTaylorParent QuadraticParentFinite
noncomputable section

private theorem conic_support {F : Type*} [Field F] {e : Exp}
    (h : e ∈ (conic : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 + e 2 = 2 ∧ e 2 ≤ 1 ∧ 1 ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ 2 := by
  have h' := support_sub (Fin 3) (X 0 * (X 1 + X 2)) (X 1 ^ 2) h
  rcases mem_union.mp h' with h' | h'
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h')
    have ha' : a = Finsupp.single 0 1 := by simpa only [support_X, mem_singleton] using ha
    subst a
    rcases mem_union.mp (support_add hb) with hb | hb
    · have : b = Finsupp.single 1 1 := by simpa only [support_X, mem_singleton] using hb
      subst b
      simp
    · have : b = Finsupp.single 2 1 := by simpa only [support_X, mem_singleton] using hb
      subst b
      simp
  · have : e = Finsupp.single 1 2 := by simpa [support_X_pow] using h'
    subst e
    simp

/-- Four linear inequalities contain the support of every power of the conic. -/
theorem conic_power_support {F : Type*} [Field F] (j : ℕ) {e : Exp}
    (h : e ∈ (conic ^ j : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 + e 2 = 2 * j ∧ e 2 ≤ j ∧ j ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ 2 * j := by
  induction j generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ j ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
    have := ih ha
    have := conic_support hb
    simp only [Finsupp.add_apply]
    omega

/-- Explicit envelope for a monomial times a quadratic parent. -/
theorem parent_support {F : Type*} [Field F] (i j : ℕ) {e : Exp}
    (h : e ∈ (parentPolynomial i j : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 + e 2 = i + 2 * j ∧ i ≤ e 2 ∧ e 2 ≤ i + j ∧
      2 * i + j ≤ e 1 + 2 * e 2 ∧ e 1 + 2 * e 2 ≤ 2 * i + 2 * j := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
  have ha' : a = Finsupp.single 2 i := by simpa [support_X_pow] using ha
  subst a
  have := conic_power_support j hb
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num
  omega

/-- Homogeneous source exponents in a shaped displacement block. -/
def sources (P : Finset (ℕ × ℕ)) (t lo hi : ℕ) : Finset Exp :=
  ((P.filter fun q => q.1 + q.2 ≤ t ∧ lo ≤ q.1 + 2 * q.2 ∧ q.1 + 2 * q.2 < hi)).image
    fun q => exponent (t - q.1 - q.2) q.1 q.2

@[simp] theorem mem_sources {P : Finset (ℕ × ℕ)} {t lo hi : ℕ} {v : Exp} :
    v ∈ sources P t lo hi ↔ v 0 + v 1 + v 2 = t ∧ (v 1,v 2) ∈ P ∧
      lo ≤ v 1 + 2 * v 2 ∧ v 1 + 2 * v 2 < hi := by
  simp only [sources, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hP,ht,hl,hh⟩,rfl⟩
    simp [exponent]
    exact ⟨by omega,hP,hl,hh⟩
  · rintro ⟨ht,hP,hl,hh⟩
    refine ⟨(v 1,v 2),⟨hP,by omega,hl,hh⟩,?_⟩
    ext k
    fin_cases k <;> simp [exponent]; omega

/-- Source cardinality uses the existing closed positive-jet count. -/
theorem sources_card (P : Finset (ℕ × ℕ)) (t lo hi : ℕ) :
    (sources P t lo hi).card = PositiveJetRank.count P t lo hi := by
  apply card_image_of_injective
  intro a b h
  have h1 := congrArg (fun e : Exp => e 1) h
  have h2 := congrArg (fun e : Exp => e 2) h
  exact Prod.ext h1 h2

/-- Residual monomials satisfying the full parent envelope.
The finite universal test covers every intermediate top-jet exponent. -/
def residualPairs (e : ℕ) (f : ℕ → ℕ) (t lo W i j : ℕ) : Finset (ℕ × ℕ) :=
  ((range (W + 1)) ×ˢ (range (e + 1))).filter fun q =>
    q.1 + q.2 + i + 2 * j ≤ t ∧ q.2 + i + j ≤ e ∧ lo ≤ q.1 + 2 * q.2 + 2 * i + j ∧
    q.1 + 2 * q.2 + 2 * i + 2 * j ≤ W ∧
      ∀ s : Fin (j + 1), q.1 + 2 * (j - s.val) ≤ f (q.2 + i + s.val)

/-- The residual support is homogeneous of degree `t-i-2*j`. -/
def residuals (e : ℕ) (f : ℕ → ℕ) (t lo W i j : ℕ) : Finset Exp :=
  (residualPairs e f t lo W i j).image
    fun q => exponent (t - i - 2 * j - q.1 - q.2) q.1 q.2

/-- Erasing the determined degree coordinate preserves the residual count. -/
theorem residuals_card (e : ℕ) (f : ℕ → ℕ) (t lo W i j : ℕ) :
    (residuals e f t lo W i j).card = (residualPairs e f t lo W i j).card := by
  apply card_image_of_injective
  intro a b h
  exact Prod.ext (congrArg (fun v : Exp => v 1) h) (congrArg (fun v : Exp => v 2) h)

theorem residual_degree (e : ℕ) (f : ℕ → ℕ) (t lo W i j : ℕ)
    {v : Exp} (hv : v ∈ residuals e f t lo W i j) : v 0 + v 1 + v 2 = t - i - 2 * j := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hv
  have h := (mem_filter.mp hab).2.1
  simp [exponent]
  omega

/-- Every selected residual multiple belongs to the actual shaped source block. -/
theorem parent_containment {F : Type*} [Field F]
    (e : ℕ) (f : ℕ → ℕ) (t lo W i j : ℕ)
    {v : Exp} (hv : v ∈ residuals e f t lo W i j) :
    ((parentPolynomial i j : MvPolynomial (Fin 3) F) * monomial v 1).support ⊆
      sources (PositiveJetSlots.positiveSet e f) t lo (W + 1) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hv
  obtain ⟨_,ht,he,hl,hw,hf⟩ := mem_filter.mp hab
  intro d hd
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (support_mul _ _ hd)
  have hv' := support_monomial_subset hv
  simp only [mem_singleton] at hv'
  subst v
  have hp := parent_support i j hu
  have hs : u 2 - i ∈ range (j + 1) := mem_range.mpr (by omega)
  have hh := hf ⟨u 2 - i, mem_range.mp hs⟩
  dsimp only at hh
  rw [mem_sources]
  simp only [Finsupp.add_apply]
  change (u 0 + (t - i - 2 * j - a - b)) + (u 1 + a) + (u 2 + b) = t ∧
    (u 1 + a,u 2 + b) ∈ PositiveJetSlots.positiveSet e f ∧
      lo ≤ u 1 + a + 2 * (u 2 + b) ∧ u 1 + a + 2 * (u 2 + b) < W + 1
  refine ⟨by omega, PositiveJetSlots.mem_positiveSet.mpr ⟨by omega,?_⟩,by omega,by omega⟩
  have hb : b + i + (u 2 - i) = u 2 + b := by omega
  rw [hb] at hh
  omega

/-- No support assumption remains: this is a field-uniform finite Taylor rank bound. -/
theorem rank_bound {F : Type*} [Field F] (e : ℕ) (f : ℕ → ℕ) (t lo W i j c : ℕ) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict
        (restrictSupport F (sources (PositiveJetSlots.positiveSet e f) t lo (W + 1) : Set Exp)))) ≤
      PositiveJetRank.count (PositiveJetSlots.positiveSet e f) t lo (W + 1) +
        SecondOrderBlockCounts.countBelow (t - i - 2 * j) (c - (i + 2 * j)) -
        (residuals e f t lo W i j).card := by
  have h := finite_polynomial_parent_rank
    (sources (PositiveJetSlots.positiveSet e f) t lo (W + 1)) (residuals e f t lo W i j)
    (parentPolynomial i j : MvPolynomial (Fin 3) F) (i + 2 * j) (t - i - 2 * j) c
    (parentPolynomial_ne_zero i j) (parentPolynomial_order i j)
    (fun _ h => residual_degree e f t lo W i j h)
    (fun _ h => parent_containment e f t lo W i j h)
  rw [sources_card] at h
  omega

#print axioms conic_power_support
#print axioms parent_support
#print axioms parent_containment
#print axioms rank_bound
end
end ProximityGap.TaylorParentSupport
