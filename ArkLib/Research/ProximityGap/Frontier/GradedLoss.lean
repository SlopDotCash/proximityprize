/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedWidths
import ArkLib.Research.ProximityGap.Frontier.GradedMatrix
import Mathlib.Tactic.FinCases

/-! # Counting the discarded coefficient strips

Every discarded exponent is labelled by a jet and its displacement
from the narrow cutoff. The latter has fewer than γ+1 possibilities.
The jet obeys the five linear cuts used by height_half.tot, with
slope 1/3 when D ≤ 3γ.
-/
set_option autoImplicit false
open Finset Module MvPolynomial PolynomialDifferential
noncomputable section
namespace ProximityGap.GradedQuotient
open TriangularContact

variable (r : Window) {K : Type*} [Field K] (G : DifferentialPolynomial K 4)

theorem total_eq (e : JetVariable 4 →₀ ℕ) : e.weight jetDegreeWeight = (extract e).total := by
  change totalJetDegree e = _
  rw [totalJetDegree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_four]
  simp only [extract, Jet.total, Jet.pos, Nat.add_assoc]
  rfl

theorem order_eq (e : JetVariable 4 →₀ ℕ) : e.weight orderWt = (extract e).wt := by
  simp [orderWt, Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ,
    extract, Jet.wt, Nat.mul_comm, Nat.add_assoc]

theorem last_eq (e : JetVariable 4 →₀ ℕ) : e.weight lastWt = (extract e).r := by
  simp [lastWt, Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ, extract]

theorem grade_eq (e : JetVariable 4 →₀ ℕ) :
    e.weight (gradeWt r) = r.α*(extract e).total + r.β*(extract e).pos := by
  simp [gradeWt, Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_succ,
    extract, Jet.total, Jet.pos]
  ring

theorem width_eq (hD : 4 < r.D) (e : JetVariable 4 →₀ ℕ) :
    e.weight (differentialWeight r.D) + (extract e).wt =
      e none + r.D*(extract e).total := by
  rw [← order_eq, ← total_eq, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum,
    Finsupp.weight_eq_sum, Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  simp only [orderWt,differentialWeight,jetDegreeWeight,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_assoc,← sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← mul_add, Nat.sub_add_cancel (by have := j.isLt; omega), Nat.mul_comm]

theorem initial_fits (hα : r.α = 3) (hβ : r.β = 2)
    {e : JetVariable 4 →₀ ℕ} (h : e ∈ exponents r G 0 0) :
    Fits (GradedCurvature.caps r.W r.v r.c r.C) (extract e) := by
  simp only [exponents, Set.mem_ofPred_eq, total_eq, order_eq, last_eq,
    grade_eq, hα, hβ, zero_mul, add_zero] at h
  simp only [Fits, GradedCurvature.caps]
  omega

/-- The lower bound Δ+w ≥ Dd follows from a term of maximum jet degree. -/
theorem delta_lower (hD : 4 < r.D) (hg : G ≠ 0) :
    r.D * weightedTotalDegree jetDegreeWeight G ≤
      weightedTotalDegree (differentialWeight r.D) G + weightedTotalDegree orderWt G := by
  obtain ⟨e,he,hm⟩ := Finset.exists_mem_eq_sup G.support
    (MvPolynomial.support_nonempty.mpr hg) (Finsupp.weight jetDegreeWeight)
  change weightedTotalDegree jetDegreeWeight G = e.weight jetDegreeWeight at hm
  rw [hm,total_eq]
  apply le_trans _ (Nat.add_le_add (Finset.le_sup (f := Finsupp.weight (differentialWeight r.D)) he)
    (Finset.le_sup (f := Finsupp.weight orderWt) he))
  rw [order_eq,width_eq r hD]
  exact Nat.le_add_left _ _

/-- The cell contains lower bounds on the four degrees of G. -/
structure Cell where
  d : ℕ
  w : ℕ
  q : ℕ
  μ : ℕ

def Cell.Valid (z : Cell) (r : Window) (G : DifferentialPolynomial K 4) : Prop :=
  z.d ≤ weightedTotalDegree jetDegreeWeight G ∧
  z.w ≤ weightedTotalDegree orderWt G ∧
  z.q ≤ weightedTotalDegree lastWt G ∧
  z.μ ≤ weightedTotalDegree (gradeWt r) G

def layer (z : Cell) (i : ℕ) : Finset Jet :=
  (jets ⟨r.v,r.W,r.c,fun _ => r.v⟩).filter fun j =>
    j.total+i*z.d ≤ r.v ∧ j.wt+i*z.w ≤ r.W ∧ j.r+i*z.q ≤ r.c ∧
    r.α*j.total+r.β*j.pos+i*z.μ ≤ r.C ∧
    r.D*(3*j.total+(3*z.d+1)*i) + 3 ≤ 3*(r.L+r.W+r.γ)

private theorem slope (D t d i h w δ L W γ : ℕ)
    (hw : h+i*w ≤ W) (hd : D*d ≤ δ+w) (hg : D ≤ 3*γ)
    (hc : D*t+i*(δ+γ) < L+γ+h) :
    D*(3*t+(3*d+1)*i) + 3 ≤ 3*(L+W+γ) := by
  have hi := Nat.mul_le_mul_left i hd
  have hj := Nat.mul_le_mul_left i hg
  linarith only [hw,hi,hj,Nat.succ_le_of_lt hc]

theorem mem_layer (hD : 4 < r.D) (hg : G ≠ 0) (hs : r.D ≤ 3*r.γ)
    {z : Cell} (hz : z.Valid r G) {i : ℕ} {e : JetVariable 4 →₀ ℕ}
    (he : e ∈ exponents r G i r.γ) : extract e ∈ layer r z i := by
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
  · apply slope _ _ _ _ _ _ _ _ _ _ hw
      ((Nat.mul_le_mul_left r.D hz.1).trans (delta_lower r G hD hg)) hs
    have := width_eq r hD e
    omega

private def label (i : ℕ) (e : JetVariable 4 →₀ ℕ) : ℕ × Jet :=
  (e.weight (differentialWeight r.D) +
    i * (weightedTotalDegree (differentialWeight r.D) G + r.γ) - r.L, extract e)

private theorem lower (i : ℕ) {e : JetVariable 4 →₀ ℕ}
    (he : e ∈ exponents r G i r.γ \ exponents r G i 0) :
    r.L ≤ e.weight (differentialWeight r.D) +
      i * (weightedTotalDegree (differentialWeight r.D) G + r.γ) := by
  apply le_of_not_gt
  intro h
  exact he.2 ⟨he.1.1, he.1.2.1, he.1.2.2.1, he.1.2.2.2.1, by simpa using h⟩

private theorem label_inj (hD : 4 < r.D) (i : ℕ) :
    Set.InjOn (label r G i) (exponents r G i r.γ \ exponents r G i 0) := by
  intro e he f hf h
  have h₁ := lower r G i he
  have h₂ := lower r G i hf
  have h₃ := width_eq r hD e
  have h₄ := width_eq r hD f
  obtain ⟨hn,hj⟩ := Prod.mk.inj h
  change extract e = extract f at hj
  rw [hj] at h₃
  ext j
  cases j with
  | none => omega
  | some j =>
    simp only [extract, Jet.mk.injEq] at hj
    fin_cases j
    · exact hj.1
    · exact hj.2.1
    · exact hj.2.2.1
    · exact hj.2.2.2.1
    · exact hj.2.2.2.2

theorem layer_bound (hD : 4 < r.D) (hg : G ≠ 0) (hs : r.D ≤ 3*r.γ)
    {z : Cell} (hz : z.Valid r G) (i : ℕ) :
    (exponents r G i r.γ).ncard - (exponents r G i 0).ncard ≤ r.γ * (layer r z i).card := by
  have hh : exponents r G i 0 ⊆ exponents r G i r.γ := by
    intro e he
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.trans_le
      (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  rw [← Set.ncard_sdiff hh (exponents_finite r G hD i 0)]
  let B := range r.γ ×ˢ layer r z i
  have hm : ∀ e ∈ exponents r G i r.γ \ exponents r G i 0, label r G i e ∈ (↑B : Set _) := by
    intro e he
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_layer r G hD hg hs hz he.1⟩
    have hlo := lower r G i he
    have := he.1.2.2.2.2
    simp only [label]
    omega
  have := Set.ncard_le_ncard_of_injOn _ hm (label_inj r G hD i) B.finite_toSet
  simpa only [B, Set.ncard_coe_finset, card_product, card_range] using this

theorem escape_by_count (C : Submodule K (DifferentialPolynomial K 4))
    (hD : 4 < r.D) (hg : G ≠ 0) (hs : r.D ≤ 3*r.γ)
    {z : Cell} (hz : z.Valid r G) (hq : 0 < z.q)
    (h : r.γ * (∑ i ∈ range (r.c+1), (layer r z (i+1)).card) <
      finrank K (windowSpace r G 0 0 ⊓ C : Submodule K (DifferentialPolynomial K 4))) :
    ∃ i < r.c+1, ∃ Q ∈ windowSpace r G i 0, G^i * Q ∈ C ∧ ¬ G ∣ Q := by
  apply escape_window r G C hD hg (hq.trans_le hz.2.2.1)
  rw [mul_sum] at h
  exact lt_of_le_of_lt (sum_le_sum fun _ _ => layer_bound r G hD hg hs hz _) h

#print axioms initial_fits
#print axioms delta_lower
#print axioms layer_bound
#print axioms escape_by_count
end ProximityGap.GradedQuotient
