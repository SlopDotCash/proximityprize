/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaRootPackets
import ArkLib.Research.ProximityGap.Frontier.PrimeHDSyzygyResultant

/-! # The global degree in the nested discriminant argument

Use the reduced Sylvester determinant on the actual product of each
layer. The only degree hypotheses concern individual factor coefficients.
-/

set_option autoImplicit false
namespace ProximityGap.McaLayerDiscriminant

open Finset Polynomial McaNestedDiscriminants McaRootPackets
open ArkLib.ProximityGap.Frontier.PrimeHDSyzygyResultant (natDegree_discr_le_of_biWeightedDeg)
noncomputable section

variable {F G : Type*} [Field F]

/-- The site variable has weight one and the ordinate has weight D. -/
def Fits (D W : ℕ) (p : F[X][X]) : Prop :=
  ∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + D * j ≤ W

theorem Fits.leading {D W : ℕ} {p : F[X][X]} (hp : Fits D W p) (hn : p ≠ 0) :
    p.natDegree * D ≤ W := by
  rw [mul_comm]
  exact (Nat.le_add_left _ _).trans (hp _ (leadingCoeff_ne_zero.mpr hn))

theorem Fits.mul {D A B : ℕ} {p q : F[X][X]} (hp : Fits D A p) (hq : Fits D B q) :
    Fits D (A + B) (p * q) := by
  intro j hj
  rw [Polynomial.coeff_mul] at hj ⊢
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have pair : ∀ i ∈ Finset.antidiagonal j, p.coeff i.1 * q.coeff i.2 ≠ 0 →
      (p.coeff i.1 * q.coeff i.2).natDegree + D * j ≤ A + B := by
    intro i hi hi'
    have h1 := hp _ (left_ne_zero_of_mul hi')
    have h2 := hq _ (right_ne_zero_of_mul hi')
    have h3 : (p.coeff i.1 * q.coeff i.2).natDegree ≤
        (p.coeff i.1).natDegree + (q.coeff i.2).natDegree := natDegree_mul_le
    rw [← Finset.mem_antidiagonal.mp hi, Nat.mul_add]
    omega
  have hb := pair k hk hne
  suffices (∑ i ∈ Finset.antidiagonal j, p.coeff i.1 * q.coeff i.2).natDegree ≤
      A + B - D * j by omega
  apply natDegree_sum_le_of_forall_le
  intro i hi
  by_cases h : p.coeff i.1 * q.coeff i.2 = 0
  · simp [h]
  · exact Nat.le_sub_of_add_le (pair i hi h)

theorem fits_prod (s : Finset G) (p : G → F[X][X]) (D : ℕ) (W : G → ℕ)
    (hw : ∀ a ∈ s, Fits D (W a) (p a)) :
    Fits D (∑ a ∈ s, W a) (∏ a ∈ s, p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    intro j hj
    by_cases he : j = 0
    · simp [he]
    · exact (hj (by rw [Polynomial.coeff_one, ite_eq_right he])).elim
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (hw a (mem_insert_self _ _)).mul
      (ih fun b hb => hw b (mem_insert_of_mem hb))

theorem degree {D W : ℕ} {p : F[X][X]} (hp : Fits D W p) (hv : 2 ≤ p.natDegree) :
    (p.discr.natDegree : ℚ) ≤
      ((p.natDegree : ℚ) - 1) * (2 * W - p.natDegree * (D : ℚ)) := by
  have h := natDegree_discr_le_of_biWeightedDeg p hv D W hp
  have hn := hp.leading (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hsub : D * p.natDegree * (p.natDegree - 1) ≤ (2 * p.natDegree - 2) * W := by
    rw [mul_comm D, mul_comm _ W]
    exact Nat.mul_le_mul hn (by omega)
  have hc : (p.discr.natDegree : ℚ) ≤
      (((2 * p.natDegree - 2) * W - D * p.natDegree * (p.natDegree - 1) : ℕ) : ℚ) :=
    Nat.cast_le.mpr h
  rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * p.natDegree),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p.natDegree)] at hc
  push_cast at hc
  linarith only [hc]

/-- A global degree bound for the actual product, obtained by adding
the input weight budgets. -/
theorem prod_degree (s : Finset G) (f : G → F[X][X]) (D : ℕ) (W : G → ℕ)
    (hf : ∀ a ∈ s, f a ≠ 0) (hw : ∀ a ∈ s, Fits D (W a) (f a))
    (hv : 2 ≤ ∑ a ∈ s, (f a).natDegree) :
    ((∏ a ∈ s, f a).discr.natDegree : ℚ) ≤
      (((∑ a ∈ s, (f a).natDegree : ℕ) : ℚ) - 1) *
        (2 * (∑ a ∈ s, (W a : ℚ)) - ((∑ a ∈ s, (f a).natDegree : ℕ) : ℚ) * D) := by
  have hh := natDegree_prod s f hf
  have h := degree (fits_prod s f D W hw) (by rwa [hh])
  rw [hh, Nat.cast_sum (s := s) (f := W)] at h
  exact h

/-- The chart comparison is the only remaining discriminant estimate.
The product degrees are calculated from the constituent polynomials. -/
theorem packet_bound {ι κ E : Type*} [Field E] [DecidableEq κ]
    (groups : Finset G) (m : G → ℕ) {h : ℕ} (sites : Finset F)
    (hm : ∀ a ∈ groups, m a ≤ h) (D : ℕ) (f : G → F[X][X]) (W : G → ℕ)
    (α : ℕ → ℚ) (p : ℕ → F → PacketData ι κ E)
    (hf : ∀ a ∈ groups, f a ≠ 0) (hw : ∀ a ∈ groups, Fits D (W a) (f a))
    (hv : ∀ i ∈ range h, 2 ≤ layerDegree groups m (fun a => (f a).natDegree) i)
    (hD : 2 * D ≤ sites.card) (hα : ∀ i ∈ range h, 0 ≤ α i)
    (hcal : ∀ i ∈ range h, 2 * α i *
      ((layerDegree groups m (fun a => (f a).natDegree) i : ℚ) - 1) ≤ sites.card)
    (hchart : ∀ i ∈ range h, ∀ y ∈ sites,
      (p i y).ν (signedDisc (p i y).roots (p i y).r) ≤
        ((((∏ a ∈ layer groups m i, f a).discr.rootMultiplicity y) : ℚ) : WithTop ℚ)) :
    (∑ y ∈ sites, ∑ i ∈ range h, credit D
      (layerDegree groups m (fun a => (f a).natDegree) i) (α i) (p i y).score) ≤
      sites.card * ∑ a ∈ groups, (m a : ℚ) * W a := by
  refine packet_credit groups m sites hm D (fun a => (f a).natDegree) (fun a => W a)
    α p (fun i => (∏ a ∈ layer groups m i, f a).discr)
    (by exact_mod_cast hD) ?_ hα hcal hchart ?_
  · intro a ha
    exact_mod_cast (hw a ha).leading (hf a ha)
  · intro i hi
    exact prod_degree (layer groups m i) f D W (fun a ha => hf a (mem_filter.mp ha).1)
      (fun a ha => hw a (mem_filter.mp ha).1) (hv i hi)

#print axioms degree
#print axioms packet_bound

end
end ProximityGap.McaLayerDiscriminant
