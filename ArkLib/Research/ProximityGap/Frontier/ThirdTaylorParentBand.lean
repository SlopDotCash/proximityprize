/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdTaylorParent

/-! # Third-order shared cubic on capped derivative bands

The source has fixed total degree, a closed derivative-weight interval,
and a cap on the sum of the two highest derivative exponents. A residual
band may be multiplied by the third-order cubic. Its rank cost is paid once.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdTaylorParentBand
open MvPolynomial Finset Module ThirdTaylorParent
noncomputable section

/-- Positive-jet exponents in a closed derivative band with a joint high-slot cap. -/
def triples (t lo W cap : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (W + 1)) ×ˢ ((range (W / 2 + 1)) ×ˢ (range (min cap (W / 3) + 1)))).filter
    fun q => q.1 + q.2.1 + q.2.2 ≤ t ∧ lo ≤ q.1 + 2 * q.2.1 + 3 * q.2.2 ∧
      q.1 + 2 * q.2.1 + 3 * q.2.2 ≤ W ∧ q.2.1 + q.2.2 ≤ cap

/-- Homogeneous source exponents. -/
def band (t lo W cap : ℕ) : Finset Exp :=
  (triples t lo W cap).image fun q =>
    exponent (t - q.1 - q.2.1 - q.2.2) q.1 q.2.1 q.2.2

theorem band_card (t lo W cap : ℕ) : (band t lo W cap).card = (triples t lo W cap).card := by
  apply card_image_of_injective
  intro a b h
  exact Prod.ext (congrArg (fun e : Exp => e 1) h)
    (Prod.ext (congrArg (fun e : Exp => e 2) h) (congrArg (fun e : Exp => e 3) h))

/-- Membership has no omitted positivity or strip-nonemptiness condition. -/
theorem mem_band (t lo W cap : ℕ) (e : Exp) : e ∈ band t lo W cap ↔
    e 0 + e 1 + e 2 + e 3 = t ∧ lo ≤ e 1 + 2 * e 2 + 3 * e 3 ∧
      e 1 + 2 * e 2 + 3 * e 3 ≤ W ∧ e 2 + e 3 ≤ cap := by
  constructor
  · rintro h
    obtain ⟨⟨a,b,c⟩,hq,rfl⟩ := mem_image.mp h
    simp only [triples,mem_filter,mem_product,mem_range] at hq
    simp [exponent]
    omega
  · rintro ⟨ht,hl,hw,hc⟩
    apply mem_image.mpr
    refine ⟨(e 1,e 2,e 3),?_,?_⟩
    · simp only [triples,mem_filter,mem_product,mem_range]
      omega
    · ext i
      fin_cases i <;> simp [exponent]; omega

/-- Containment of all cubic multiples, proved from the actual polynomial support. -/
theorem containment {F : Type*} [Field F] (t lo W cap k : ℕ)
    (ht : 3 * k ≤ t) (hw : 3 * k ≤ W) (hc : k ≤ cap)
    {e : Exp} (he : e ∈ band (t - 3 * k) (lo - 2 * k) (W - 3 * k) (cap - k)) :
    (cubic ^ k * monomial e (1 : F)).support ⊆ band t lo W cap := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ hd)
  have hb' := mem_singleton.mp (support_monomial_subset hb)
  subst b
  have hp := cubic_power_support k ha
  have hr := (mem_band _ _ _ _ _).mp he
  apply (mem_band _ _ _ _ _).mpr
  simp only [Finsupp.add_apply]
  omega

/-- The actual truncated Taylor rank of this band. -/
def rank {F : Type*} [Field F] (t lo W cap c : ℕ) : ℕ :=
  finrank F (LinearMap.range (((weightedTruncation outputWeight c).comp
    (taylor (K := F)).toLinearMap).domRestrict
      (restrictSupport F (band t lo W cap : Set Exp))))

/-- No normalization denominators or characteristic assumptions occur. -/
theorem rank_cubic {F : Type*} [Field F] (t lo W cap k c : ℕ)
    (ht : 3 * k ≤ t) (hw : 3 * k ≤ W) (hc : k ≤ cap) :
    rank (F := F) t lo W cap c +
      (triples (t - 3 * k) (lo - 2 * k) (W - 3 * k) (cap - k)).card ≤
    (triples t lo W cap).card +
      ThirdOrderOriginBlocks.countBelow3 (t - 3 * k) (c - 3 * k) := by
  have h := cubic_rank (F := F) (band t lo W cap)
    (band (t - 3 * k) (lo - 2 * k) (W - 3 * k) (cap - k)) k (t - 3 * k) c
    (fun e he => ((mem_band _ _ _ _ _).mp he).1) (fun _ he => containment t lo W cap k ht hw hc he)
  simpa only [rank,band_card] using h

/-- A capped block with 168 source monomials loses at least eight ranks. -/
theorem cubic_block {F : Type*} [Field F] : rank (F := F) 16 10 18 5 16 ≤ 160 := by
  have h := rank_cubic (F := F) 16 10 18 5 2 16 (by decide) (by decide) (by decide)
  have counts : (triples 16 10 18 5).card = 168 ∧
      (triples 10 6 12 3).card = 61 ∧ ThirdOrderOriginBlocks.countBelow3 10 10 = 53 := by
    decide +kernel
  norm_num only [Nat.mul_one, Nat.reduceMul, Nat.reduceSub] at h
  rw [counts.1, counts.2.1, counts.2.2] at h
  omega

/-- Containment for cubic powers times arbitrary first-difference powers. -/
theorem mixed_containment {F : Type*} [Field F] (t lo W cap h k : ℕ)
    (ht : 3 * k + h ≤ t) (hw : 3 * k + h ≤ W) (hc : k ≤ cap)
    {e : Exp} (he : e ∈ band (t - (3 * k + h)) (lo - 2 * k)
      (W - (3 * k + h)) (cap - k)) :
    (mixed h k * monomial e (1 : F)).support ⊆ band t lo W cap := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ hd)
  have hb' := mem_singleton.mp (support_monomial_subset hb)
  subst b
  have hp := mixed_support h k ha
  have hr := (mem_band _ _ _ _ _).mp he
  apply (mem_band _ _ _ _ _).mpr
  simp only [Finsupp.add_apply]
  omega

/-- The first-difference power improves the cubic-only rank estimate. -/
theorem rank_mixed {F : Type*} [Field F] (t lo W cap h k c : ℕ)
    (ht : 3 * k + h ≤ t) (hw : 3 * k + h ≤ W) (hc : k ≤ cap) :
    rank (F := F) t lo W cap c +
      (triples (t - (3 * k + h)) (lo - 2 * k) (W - (3 * k + h)) (cap - k)).card ≤
    (triples t lo W cap).card +
      ThirdOrderOriginBlocks.countBelow3 (t - (3 * k + h)) (c - (3 * k + h)) := by
  have hh := finite_polynomial_parent_rank (F := F) (band t lo W cap)
    (band (t - (3 * k + h)) (lo - 2 * k) (W - (3 * k + h)) (cap - k))
    (mixed h k) (3 * k + h) (t - (3 * k + h)) c
    (mixed_ne_zero h k) (mixed_order h k)
    (fun e he => ((mem_band _ _ _ _ _).mp he).1)
    (fun _ he => mixed_containment t lo W cap h k ht hw hc he)
  simpa only [rank,band_card] using hh

/-- Ten dimensions are lost in the joint-cap block, over every field. -/
theorem strict_block {F : Type*} [Field F] : rank (F := F) 16 10 18 5 16 ≤ 158 := by
  have h := rank_mixed (F := F) 16 10 18 5 1 2 16 (by decide) (by decide) (by decide)
  have counts : (triples 16 10 18 5).card = 168 ∧
      (triples 9 6 11 3).card = 51 ∧ ThirdOrderOriginBlocks.countBelow3 9 9 = 41 := by
    decide +kernel
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at h
  rw [counts.1, counts.2.1, counts.2.2] at h
  omega

#print axioms band_card
#print axioms mem_band
#print axioms containment
#print axioms rank_cubic
#print axioms cubic_block
#print axioms mixed_containment
#print axioms rank_mixed
#print axioms strict_block
end
end ProximityGap.ThirdTaylorParentBand
