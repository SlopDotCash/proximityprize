/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L30RegionChain

/-! # The shaped index invariant along the region-priced chain

`ShapeStays Q f e z`: after `z` top derivatives every surviving monomial has `b₁ ≤ f (b₂ + z)`
and `b₂ + z ≤ e`. It survives separants (`ShapeStays.step`) and bounds the index of a top stage
at counter `z` by `shapeIndex f e z = max_{z ≤ b ≤ e} (f b + 2b) - 2z`, sharper than the flat
`W - 2z` of `IndexStays` when the shape is not linear. `chain_bound_shaped` is
`chain_bound_region` with this index; `pcostShaped` is its integer charge.
-/

set_option autoImplicit false

namespace ProximityGap.S16L30Region

open MvPolynomial PolynomialDifferential Finset ReedSolomon ReedSolomon.HiddenDerivative
open ProximityGap.S16L27PinnedMca
open scoped Polynomial

noncomputable section

/-- After `z` top derivatives, surviving monomials keep the source shape. -/
def ShapeStays {R : Type*} [CommSemiring R] (Q : DifferentialPolynomial R 2) (f : ℕ → ℕ)
    (e z : ℕ) : Prop :=
  ∀ u ∈ Q.support, u (some 1) ≤ f (u (some 2) + z) ∧ u (some 2) + z ≤ e

theorem ShapeStays.step {R : Type*} [CommRing R] {Q : DifferentialPolynomial R 2}
    {f : ℕ → ℕ} {e z : ℕ} (hs : ShapeStays Q f e z) (j : Fin 3) (z' : ℕ)
    (hz : z' = if j = Fin.last 2 then z + 1 else z) : ShapeStays (separant Q j) f e z' := by
  classical
  intro u hu
  have hu' : u + Finsupp.single (some j) 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    rw [separant, MvPolynomial.coeff_pderiv] at hu
    exact left_ne_zero_of_mul hu
  obtain ⟨h1, h2⟩ := hs _ hu'
  fin_cases j
  · simp [Finsupp.single_apply] at h1 h2 hz
    subst hz
    exact ⟨h1, h2⟩
  · simp [Finsupp.single_apply] at h1 h2 hz
    subst hz
    exact ⟨by omega, h2⟩
  · simp [Finsupp.single_apply] at h1 h2 hz
    subst hz
    refine ⟨?_, by omega⟩
    convert h1 using 2
    omega

/-- The index bound of a top stage at counter `z`. -/
def shapeIndex (f : ℕ → ℕ) (e z : ℕ) : ℕ :=
  ((Finset.Icc z e).sup fun b => f b + 2 * b) - 2 * z

theorem ShapeStays.index_le {R : Type*} [CommSemiring R] {Q : DifferentialPolynomial R 2}
    {f : ℕ → ℕ} {e z : ℕ} (hs : ShapeStays Q f e z) : index Q ≤ shapeIndex f e z := by
  unfold index MvPolynomial.weightedTotalDegree
  refine Finset.sup_le fun u hu => ?_
  obtain ⟨h1, h2⟩ := hs u hu
  have hw : Finsupp.weight (indexWeight (2 + 1)) u = u (some 1) + 2 * u (some 2) :=
    weight_index_three u
  have hmem : u (some 2) + z ∈ Finset.Icc z e := Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hle : f (u (some 2) + z) + 2 * (u (some 2) + z) ≤ _ :=
    Finset.le_sup (f := fun b => f b + 2 * b) hmem
  rw [hw]
  unfold shapeIndex
  omega

open PositiveJetSlots
open private column column_injective total weight exponent from
  ArkLib.Research.ProximityGap.Frontier.PositiveJetSlots

/-- `CubicParentSlots.certificate_with_height`, also recording the shape of its support:
`b₁ ≤ f b₂` and `b₂ ≤ e`. -/
theorem certificate_with_shape {F : Type} [Field F] {D W e m n A k ν H : ℕ} (f C : ℕ → ℕ)
    (cut : ℕ → ℕ → ℕ × ℕ) (parent : ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ))
    (hD : 2 ≤ D) (hkD : k ≤ D + 1) (hshape : ∀ b ≤ e, f b + 2 * b ≤ W) (hmono : Antitone C)
    (hν : C 0 ≤ ν) (hcap : ∀ b ≤ e, D * C b ≤ m * A)
    (dom : Fin n ↪ F) (w : Fin n → Polynomial F) (hw : ∀ i, (w i).natDegree ≤ 1)
    (hbudget : 0 < m * A)
    (hs : n * CubicParentCertificate.rowSlots m W e f ν H cut parent <
      budget D (m * A) e H f C) :
    ∃ cert : SymbolicReceivedCurve.Certificate A k 1 ν 2 H dom w,
      jetDegree cert.Q (Fin.last 2) ≤ e ∧ ClassCapMixedChain.Stays cert.Q C 0 ∧
      (∀ u ∈ cert.Q.support, (cert.Q.coeff u).natDegree + totalJetDegree u ≤ H) ∧
      ShapeStays cert.Q f e 0 := by
  classical
  let J : Slots D (m * A) e f C ↪
      ↥(PositiveJetRank.exponents D W ((m * A + W : ℕ) : ℝ) (positiveSet e f) (by omega)) :=
    ⟨column (by omega) hshape, column_injective (by omega) hshape⟩
  have ht (s : Slots D (m * A) e f C) : totalJetDegree (J s).val ≤ ν := by
    rw [show totalJetDegree (J s).val = s.2.1.val from total s]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans ((hmono (Nat.zero_le _)).trans hν)
  obtain ⟨cert, hsup, hheight⟩ := CubicParentCertificate.certificate_with_height (H := H)
    e f cut parent (by omega) hkD dom w hw
    J ht (fun s => weight hD s) hbudget (by
      change n * CubicParentCertificate.rowSlots m W e f ν H cut parent <
        ∑ s : Slots D (m * A) e f C, (H + 1 - totalJetDegree (exponent s))
      rwa [source_slots hcap])
  refine ⟨cert, ?_, ?_, hheight, ?_⟩
  · rw [jetDegree, MvPolynomial.degreeOf_le_iff]
    intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    change s.1.val ≤ e
    omega
  · intro u hu i hi
    obtain ⟨s, rfl⟩ := hsup u hu
    change i ≤ s.1.val + 0 at hi
    rw [show totalJetDegree (J s).val = s.2.1.val from total s, Nat.add_zero]
    exact (Nat.le_of_lt_succ s.2.1.isLt).trans (hmono (by omega))
  · intro u hu
    obtain ⟨s, rfl⟩ := hsup u hu
    have hpos := (PositiveJetRank.mem_exponents.mp (J s).property).2
    simp only [PositiveJetRank.positive, PositiveJetSlots.mem_positiveSet] at hpos
    exact ⟨by simpa using hpos.2, by simpa using hpos.1⟩

/-- The integer region-aware pinned charge with shifted heights and shaped indices. -/
def pcostShaped (Rc H : ℕ) (f : ℕ → ℕ) (T v e z : ℕ) (C : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, chargeNat (C (i + z) - (i + z)) (H - (i + z)) (shapeIndex f T (i + z)) *
    Rc ^ 3) + ∑ t ∈ range (v + 1), (embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)

open Classical in
/-- The region-aware chain charge with the scalar height and the support shape retained
through differentiation. -/
theorem chain_bound_shaped {R : Type*} [CommRing R]
    {Q term : DifferentialPolynomial (Polynomial R) 2}
    {stages : List (SeparantStage (Polynomial R) 2)}
    (hc : SeparantChain Q stages term) {n k A H h₀ Rc E T : ℕ} {f : ℕ → ℕ} (hR : price n A k ≤ Rc)
    (hh₀ : h₀ + E ≤ H) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      ClassCapMixedChain.Stays Q C z → ShiftedJetHeight.Stays Q H z → ShapeStays Q f T z →
      e + z ≤ E →
      ∑ s ∈ stages.toFinset, stageCharge s.2.val n k A (jetTotalDegree s.1)
        (max (ShiftedJetHeight.height s.1) h₀) (index s.1) ≤
          (pcostShaped Rc H f T v e z C : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _ _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs hh hi hz
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have hmax : max (ShiftedJetHeight.height Q) h₀ ≤ H - z :=
      max_le hh.height_le (by omega)
    have hRc : (0 : ℚ) ≤ price n A k := by unfold price; positivity
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
        (hh.step _ (by omega)) (hi.step _ _ (by simp)) (by omega)
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top : stageCharge (Fin.last 2).val n k A (jetTotalDegree Q)
          (max (ShiftedJetHeight.height Q) h₀) (index Q) ≤
          ((chargeNat (C z - z) (H - z) (shapeIndex f T z) * Rc ^ 3 : ℕ) : ℚ) := by
        rw [stageCharge, if_pos (by simp), Nat.cast_mul, Nat.cast_pow]
        apply mul_le_mul (by exact_mod_cast topDegree_le_chargeNat hv' hmax hi.index_le)
          (pow_le_pow_left₀ hRc hR 3) (pow_nonneg hRc 3) (Nat.cast_nonneg _)
      have hstep : chargeNat (C z - z) (H - z) (shapeIndex f T z) * Rc ^ 3 +
          pcostShaped Rc H f T v e (z + 1) C ≤ pcostShaped Rc H f T (v + 1) (e + 1) z C := by
        unfold pcostShaped
        rw [sum_range_succ' (fun i => chargeNat (C (i + z) - (i + z)) (H - (i + z))
            (shapeIndex f T (i + z)) * Rc ^ 3),
          sum_range_succ (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2)
            (v + 1)]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he)
        (hs.step _ _ (by rw [ite_eq_right hj'])) (hh.step _ (by omega))
        (hi.step _ _ (by rw [if_neg hj'])) hz
      have low : stageCharge j.val n k A (jetTotalDegree Q)
          (max (ShiftedJetHeight.height Q) h₀) (index Q) ≤
          ((embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 : ℕ) : ℚ) := by
        rw [stageCharge, if_neg (by omega)]
        refine (stageBound_le_height j.val n k A hv (hmax.trans (Nat.sub_le H z)) hR).trans ?_
        apply Nat.cast_le.mpr
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
        · rw [h0]
          simp
        · rw [h1]
          exact Nat.le_add_left _ _
      have hstep : embeddedDegree 0 (v + 1) H * Rc + embeddedDegree 1 (v + 1) H * Rc ^ 2 +
          pcostShaped Rc H f T v e z C = pcostShaped Rc H f T (v + 1) e z C := by
        simp only [pcostShaped, sum_range_succ
          (fun t : ℕ => embeddedDegree 0 t H * Rc + embeddedDegree 1 t H * Rc ^ 2) (v + 1)]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)

end

end ProximityGap.S16L30Region

#print axioms ProximityGap.S16L30Region.certificate_with_shape
#print axioms ProximityGap.S16L30Region.chain_bound_shaped
