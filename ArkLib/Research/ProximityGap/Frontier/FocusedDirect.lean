/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.FocusedCofactors
import ArkLib.Research.ProximityGap.Frontier.GradedSynthesis
import ArkLib.Research.ProximityGap.Frontier.GradedSource

/-! # Direct focused comparison from the contact matrix

Work over F itself. The parameter strips discarded at quotient level i
fit the rational layer of the same index. Combining this with the local
rank theorem eliminates the need for a separate filtration estimate.
-/
set_option autoImplicit false
open Finset Module ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient TriangularContact

open private label lower label_inj from ArkLib.Research.ProximityGap.Frontier.GradedLoss

variable {F : Type} [Field F] {r : Window} {H : DifferentialPolynomial F 4}

private theorem stripFits (hD : 4 < r.D) (hH : H ≠ 0)
    {z : Cell} (hz : z.Valid r H) {a b : ℕ} (hs : a*r.D ≤ b*r.γ)
    {i : ℕ} {e : JetVariable 4 →₀ ℕ} (he : e ∈ exponents r H i r.γ) :
    extract e ∈ rationalLayer r z a b i := by
  obtain ⟨ht,hw,hl,hc,he⟩ := he
  rw [total_eq] at ht
  rw [order_eq] at hw
  rw [last_eq] at hl
  rw [grade_eq] at hc
  apply mem_filter.mpr
  refine ⟨mem_jets.mpr ⟨(Nat.le_add_right _ _).trans ht,(Nat.le_add_right _ _).trans hw,
    (Nat.le_add_right _ _).trans hl,?_⟩,
    (Nat.add_le_add_left (Nat.mul_le_mul_left i hz.1) _).trans ht,
    (Nat.add_le_add_left (Nat.mul_le_mul_left i hz.2.1) _).trans hw,
    (Nat.add_le_add_left (Nat.mul_le_mul_left i hz.2.2.1) _).trans hl,
    (Nat.add_le_add_left (Nat.mul_le_mul_left i hz.2.2.2) _).trans hc,?_⟩
  · exact (Nat.le_add_left _ (extract e).b).trans ((Nat.le_add_right _ _).trans ht)
  · have hd := (Nat.mul_le_mul_left r.D hz.1).trans (delta_lower r H hD hH)
    have hi := Nat.mul_le_mul_left i hd
    have hj := Nat.mul_le_mul_left i hs
    have heq := width_eq r hD e
    rw [Nat.mul_add] at hi he
    have h : r.D*(extract e).total + i*(r.D*z.d) + i*r.γ ≤ r.L+r.W+r.γ := by omega
    apply (Nat.le_div_iff_mul_le (by omega : 0 < r.D)).mpr
    have hh := Nat.mul_le_mul_left b h
    linarith only [hh,hj]

theorem stripBound (hD : 4 < r.D) (hH : H ≠ 0)
    {z : Cell} (hz : z.Valid r H) {a b : ℕ} (hs : a*r.D ≤ b*r.γ) (i : ℕ) :
    (exponents r H i r.γ).ncard - (exponents r H i 0).ncard ≤
      r.γ * (rationalLayer r z a b i).card := by
  have hh : exponents r H i 0 ⊆ exponents r H i r.γ := by
    intro e he
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.trans_le
      (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  rw [← Set.ncard_sdiff hh (exponents_finite r H hD i 0)]
  let B := range r.γ ×ˢ rationalLayer r z a b i
  have hm : ∀ e ∈ exponents r H i r.γ \ exponents r H i 0,
      label r H i e ∈ (↑B : Set _) := by
    intro e he
    refine mem_product.mpr ⟨mem_range.mpr ?_,stripFits hD hH hz hs he.1⟩
    have hlo := lower r H i he
    have := he.1.2.2.2.2
    simp only [label]
    omega
  have := Set.ncard_le_ncard_of_injOn _ hm (label_inj r H hD i) B.finite_toSet
  simpa only [B, Set.ncard_coe_finset, card_product, card_range] using this

def costAt (r : Window) (m : ℕ) :=
  cost (GradedCurvature.caps r.W r.v r.c r.C) m

/-- A purely numerical source comparison. -/
def sourceSurplus (r : Window) (m n S : ℕ) : Prop :=
  n * costAt r m + S + r.D * (∑ j ∈ sourceJets r, j.total) ≤
    r.L * (sourceJets r).card + (∑ j ∈ sourceJets r, j.wt)

theorem escapeOfCounts {z : Cell} {a b m S : ℕ} (sites : Finset F) (word : F → F)
    (hD : 4 < r.D) (hC : 3*r.v ≤ r.C) (hα : r.α = 3) (hβ : r.β = 2)
    (hH : H ≠ 0) (hz : z.Valid r H) (hq : 0 < z.q) (hs : a*r.D ≤ b*r.γ)
    (source : sourceSurplus r m sites.card S)
    (mass : r.γ * (∑ i ∈ range (r.c+1), (rationalLayer r z a b (i+1)).card) < S) :
    ∃ i < r.c+1, ∃ B ∈ windowSpace r H i 0,
      (∀ x ∈ sites, SatisfiesLocalConstraints m x (word x) (H^i*B)) ∧ ¬ H ∣ B := by
  classical
  let _ : Fintype (exponents r H 0 0) := (exponents_finite r H hD 0 0).fintype
  have small : ∑ i ∈ range (r.c+1), ((exponents r H (i+1) r.γ).ncard -
      (exponents r H (i+1) 0).ncard) < S := by
    rw [mul_sum] at mass
    exact lt_of_le_of_lt (sum_le_sum fun _ _ => stripBound hD hH hz hs _) mass
  have dim := signed_source r H hD hC hα hβ
  rw [window_rank, ← Nat.card_coe_set_eq (exponents r H 0 0), Nat.card_eq_fintype_card] at dim
  unfold sourceSurplus at source
  have size : sites.card * costAt r m + (∑ i ∈ range (r.c+1),
      ((exponents r H (i+1) r.γ).ncard - (exponents r H (i+1) 0).ncard)) <
      Fintype.card (exponents r H 0 0) := by omega
  have anti : Antitone (GradedCurvature.caps r.W r.v r.c r.C).X := by
    intro x y h
    dsimp only [GradedCurvature.caps]
    omega
  let es := fun e : exponents r H 0 0 => e.val
  have ranks : (∑ x : ↥sites, ((Matrix.of fun k j =>
      localConstraintCoordinatesAt m x.val (word x.val) (monomial (es j) (1:F)) k).rank : ℝ))
      ≤ ↑(sites.card * costAt r m) := by
    calc
      _ ≤ ∑ _x : ↥sites, (costAt r m : ℝ) := by
        apply sum_le_sum
        intro x _
        exact Nat.cast_le.mpr (clipped_rank _ anti m x.val (word x.val) es
          (fun e => initial_fits r H hα hβ e.property))
      _ = _ := by simp
  obtain ⟨i,hi,B,hB,hc,hnd⟩ := escape_of_matrix (fun _ : ↥sites => m) Subtype.val
    (fun x => word x.val) es r H Subtype.val_injective (fun e => e.property)
    hD hH (hq.trans_le hz.2.2.1) ranks (by exact_mod_cast size)
  exact ⟨i,hi,B,hB,fun x hx => hc ⟨x,hx⟩,hnd⟩

#print axioms stripBound
#print axioms escapeOfCounts
end ProximityGap.FocusedGradeBudget
