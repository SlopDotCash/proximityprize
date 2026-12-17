/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentBlocks

/-! # A cubic pivot for second-order Taylor blocks

The cubic `u²w + uv² - v³` has output order two, but its source derivative
weights lie between two and three. Combining it with the quadratic parent
fits narrow source strips which the quadratic alone does not improve.
All identities and support bounds hold in every characteristic.
-/
set_option autoImplicit false
namespace ProximityGap.CubicTaylorParent
open MvPolynomial Finset Module
open QuadraticTaylorParent QuadraticParentFinite
open TaylorParentSupport SecondOrderBlockCounts
noncomputable section
variable {K : Type*} [CommRing K]

/-- A cubic with a narrower source strip than a degree-three quadratic multiple. -/
def cubic : MvPolynomial (Fin 3) K := X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2 - X 1 ^ 3

/-- Integral Taylor cancellation, with both summands visibly of order at least two. -/
theorem cubic_image : taylor (cubic : MvPolynomial (Fin 3) K) =
    X 2 * (X 0 ^ 2 + 2 * X 1 * X 0 + X 1 * X 2 - 2 * X 1 ^ 2) + X 1 ^ 2 * (X 1 - 2 * X 0) := by
  simp [cubic,taylor]
  ring

theorem cubic_ne_zero [Nontrivial K] : (cubic : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval ![0,1,0]) h
  simp [cubic] at hh

/-- Each cubic factor supplies two units of normalized contact order. -/
theorem cubic_order (k : ℕ) : taylor (cubic ^ k : MvPolynomial (Fin 3) K) ∈
    restrictWeightedOrder outputWeight (2 * k) := by
  rw [map_pow,cubic_image,Nat.mul_comm 2 k]
  apply pow_mem_restrictWeightedOrder
  apply Submodule.add_mem
  · apply mul_mem_restrictWeightedOrder (a := 2) (b := 0)
    · exact X_mem_restrictWeightedOrder outputWeight (2 : Fin 3) (by decide)
    · rw [restrictWeightedOrder_zero]; trivial
  · apply mul_mem_restrictWeightedOrder (a := 2) (b := 0)
    · simpa using pow_mem_restrictWeightedOrder
        (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 3)
          (by decide : 1 ≤ outputWeight 1)) 2
    · rw [restrictWeightedOrder_zero]; trivial

private theorem cubic_support {F : Type*} [Field F] {e : Exp}
    (h : e ∈ (cubic : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 + e 2 = 3 ∧ e 2 ≤ 1 ∧ 2 ≤ e 1 + 2 * e 2 ∧ e 1 + 3 * e 2 ≤ 3 := by
  rcases mem_union.mp (support_sub (Fin 3) _ _ h) with h | h
  · rcases mem_union.mp (support_add h) with h | h
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
      have ha' : a = Finsupp.single 0 2 := by simpa [support_X_pow] using ha
      have hb' : b = Finsupp.single 2 1 := by simpa only [support_X, mem_singleton] using hb
      subst a; subst b
      simp
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
      have ha' : a = Finsupp.single 0 1 := by simpa only [support_X, mem_singleton] using ha
      have hb' : b = Finsupp.single 1 2 := by simpa [support_X_pow] using hb
      subst a; subst b
      simp
  · have he : e = Finsupp.single 1 3 := by simpa [support_X_pow] using h
    subst e
    simp

/-- The support envelope retains the stronger upper bound `a+3b≤3k`. -/
theorem cubic_power_support {F : Type*} [Field F] (k : ℕ) {e : Exp}
    (h : e ∈ (cubic ^ k : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 + e 2 = 3 * k ∧ e 2 ≤ k ∧ 2 * k ≤ e 1 + 2 * e 2 ∧ e 1 + 3 * e 2 ≤ 3 * k := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ h)
    have := ih ha
    have := cubic_support hb
    simp only [Finsupp.add_apply]
    omega

/-- The difference pivot has one unit of output order. -/
def difference : MvPolynomial (Fin 3) K := X 0 - X 1

theorem difference_order (h : ℕ) : taylor (difference ^ h : MvPolynomial (Fin 3) K) ∈
    restrictWeightedOrder outputWeight h := by
  have he : taylor (difference : MvPolynomial (Fin 3) K) = X 2 - X 1 := by
    simp [difference,taylor]
    ring
  rw [map_pow,he]
  simpa using pow_mem_restrictWeightedOrder (Submodule.sub_mem _
    (X_mem_restrictWeightedOrder (R := K) outputWeight (2 : Fin 3) (by decide : 1 ≤ outputWeight 2))
    (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 3)
      (by decide : 1 ≤ outputWeight 1))) h

/-- A basis pivot cancels the source monomial `u²v`, narrowing the support strip. -/
theorem cubic_pivot : (cubic : MvPolynomial (Fin 3) K) = X 0 * conic - X 1 * difference ^ 2 := by
  simp only [cubic,conic,difference]
  ring

theorem difference_ne_zero [Nontrivial K] : (difference : MvPolynomial (Fin 3) K) ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval ![0,1,0]) h
  simp [difference] at hh

theorem difference_power_support {F : Type*} [Field F] (h : ℕ) {e : Exp}
    (he : e ∈ (difference ^ h : MvPolynomial (Fin 3) F).support) :
    e 0 + e 1 = h ∧ e 2 = 0 := by
  induction h generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp
  | succ h ih =>
    rw [pow_succ] at he
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ he)
    have hh := ih ha
    rcases mem_union.mp (support_sub (Fin 3) _ _ hb) with hb | hb
    · have : b = Finsupp.single 0 1 := by simpa only [support_X,mem_singleton] using hb
      subst b
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      norm_num
      omega
    · have : b = Finsupp.single 1 1 := by simpa only [support_X,mem_singleton] using hb
      subst b
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      norm_num
      omega

/-- Mixed parent: top-jet, quadratic, cubic and difference powers. -/
def mixedParent (h i j k : ℕ) : MvPolynomial (Fin 3) K :=
  parentPolynomial i j * cubic ^ k * difference ^ h

theorem mixedParent_ne_zero {F : Type*} [Field F] (h i j k : ℕ) :
    (mixedParent h i j k : MvPolynomial (Fin 3) F) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (parentPolynomial_ne_zero i j) (pow_ne_zero k cubic_ne_zero))
    (pow_ne_zero h difference_ne_zero)

theorem mixedParent_order (h i j k : ℕ) :
    taylor (mixedParent h i j k : MvPolynomial (Fin 3) K) ∈
      restrictWeightedOrder outputWeight (i + 2 * j + 2 * k + h) := by
  rw [mixedParent,map_mul]
  rw [map_mul]
  exact mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (parentPolynomial_order i j) (cubic_order k))
        (difference_order h)

/-- Residual monomials whose every parent term remains inside the shaped strip. -/
def residualPairs (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (W + 1)) ×ˢ (range (e + 1))).filter fun q =>
    q.1 + q.2 + i + 2 * j + 3 * k + h ≤ t ∧ q.2 + i + j + k ≤ e
      ∧ lo ≤ q.1 + 2 * q.2 + 2 * i + j + 2 * k ∧
    q.1 + 2 * q.2 + 2 * i + 2 * j + 3 * k + h ≤ W ∧
    ∀ s : Fin (j + 1), ∀ r : Fin (k + 1),
        q.1 + 2 * (j - s.val) + 3 * (k - r.val) + h ≤ f (q.2 + i + s.val + r.val)

/-- Homogeneous residual support. -/
def residuals (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k : ℕ) : Finset Exp :=
  (residualPairs e f t lo W h i j k).image
    fun q => exponent (t - i - 2 * j - 3 * k - h - q.1 - q.2) q.1 q.2

theorem residuals_card (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k : ℕ) :
    (residuals e f t lo W h i j k).card = (residualPairs e f t lo W h i j k).card := by
  apply card_image_of_injective
  intro a b h
  exact Prod.ext (congrArg (fun v : Exp => v 1) h) (congrArg (fun v : Exp => v 2) h)

theorem residual_degree (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k : ℕ)
    {v : Exp} (hv : v ∈ residuals e f t lo W h i j k) :
        v 0 + v 1 + v 2 = t - i - 2 * j - 3 * k - h := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hv
  have h := (mem_filter.mp hab).2.1
  simp [exponent]
  omega

/-- Field-uniform containment, including all intermediate quadratic/cubic exponents. -/
theorem parent_containment {F : Type*} [Field F]
    (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k : ℕ)
    {v : Exp} (hv : v ∈ residuals e f t lo W h i j k) :
    ((mixedParent h i j k : MvPolynomial (Fin 3) F) * monomial v 1).support ⊆
      sources (PositiveJetSlots.positiveSet e f) t lo (W + 1) := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hv
  obtain ⟨_,ht,he,hl,hw,hf⟩ := mem_filter.mp hab
  intro d hd
  obtain ⟨uv,huv,v,hv,rfl⟩ := mem_add.mp (support_mul _ _ hd)
  have hv' := support_monomial_subset hv
  simp only [mem_singleton] at hv'
  subst v
  obtain ⟨uw,huw,l,hl',rfl⟩ := mem_add.mp (support_mul _ _ huv)
  obtain ⟨u,hu,w,hw',rfl⟩ := mem_add.mp (support_mul _ _ huw)
  have hd := difference_power_support h hl'
  have hp := parent_support i j hu
  have hc := cubic_power_support k hw'
  have hs : u 2 - i < j + 1 := by omega
  have hr : w 2 < k + 1 := by omega
  have hh := hf ⟨u 2 - i,hs⟩ ⟨w 2,hr⟩
  dsimp only at hh
  rw [mem_sources]
  simp only [Finsupp.add_apply]
  change (u 0 + w 0 + l 0 + (t - i - 2 * j - 3 * k - h - a - b))
        + (u 1 + w 1 + l 1 + a) + (u 2 + w 2 + l 2 + b) = t ∧
    (u 1 + w 1 + l 1 + a,u 2 + w 2 + l 2 + b) ∈ PositiveJetSlots.positiveSet e f ∧
      lo ≤ u 1 + w 1 + l 1 + a + 2 * (u 2 + w 2 + l 2 + b)
        ∧ u 1 + w 1 + l 1 + a + 2 * (u 2 + w 2 + l 2 + b) < W + 1
  refine ⟨by omega, PositiveJetSlots.mem_positiveSet.mpr ⟨by omega,?_⟩,by omega,by omega⟩
  have hb : b + i + (u 2 - i) + w 2 = u 2 + w 2 + l 2 + b := by omega
  rw [hb] at hh
  omega

/-- One residual rank charge for all multiples of the mixed parent. -/
theorem rank_bound {F : Type*} [Field F] (e : ℕ) (f : ℕ → ℕ) (t lo W h i j k c : ℕ) :
    finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
      (taylor (K := F)).toLinearMap).domRestrict
        (restrictSupport F (sources (PositiveJetSlots.positiveSet e f) t lo (W + 1) : Set Exp)))) ≤
      PositiveJetRank.count (PositiveJetSlots.positiveSet e f) t lo (W + 1) +
        countBelow (t - i - 2 * j - 3 * k - h) (c - (i + 2 * j + 2 * k + h)) -
        (residuals e f t lo W h i j k).card := by
  have hh := finite_polynomial_parent_rank
    (sources (PositiveJetSlots.positiveSet e f) t lo (W + 1)) (residuals e f t lo W h i j k)
    (mixedParent h i j k : MvPolynomial (Fin 3) F) (i + 2 * j + 2 * k + h)
      (t - i - 2 * j - 3 * k - h) c
    (mixedParent_ne_zero h i j k) (mixedParent_order h i j k)
    (fun _ hv => residual_degree e f t lo W h i j k hv)
    (fun _ hv => parent_containment e f t lo W h i j k hv)
  rw [sources_card] at hh
  omega

/-- The bound applies directly to the normalized constraint matrix. -/
theorem rank_parent {F : Type*} [Field F] (e : ℕ) (f : ℕ → ℕ)
    (t lo W outlo outhi h i j k : ℕ) :
    (TaylorParentBlocks.block (F := F) (PositiveJetSlots.positiveSet e f) t lo
      (W + 1) outlo outhi).rank ≤
      PositiveJetRank.count (PositiveJetSlots.positiveSet e f) t lo (W + 1) +
        countBelow (t - i - 2 * j - 3 * k - h) (outhi - (i + 2 * j + 2 * k + h)) -
          (residuals e f t lo W h i j k).card :=
  (TaylorParentBlocks.rank_truncation _ _ _ _ _ _).trans (rank_bound e f t lo W h i j k outhi)

#print axioms cubic_pivot
#print axioms cubic_image
#print axioms cubic_power_support
#print axioms parent_containment
#print axioms rank_parent
end
end ProximityGap.CubicTaylorParent
