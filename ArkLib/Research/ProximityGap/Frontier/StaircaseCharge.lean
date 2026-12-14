/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderCappedLists

/-! # A height bound for each successive top-jet derivative

After z separants in the top variable, only original monomials of top
exponent at least z can survive, each having lost at least z in total
jet degree. Charge this stage using its own height ceiling.
-/
namespace ProximityGap.StaircaseLists
open Polynomial

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-- All surviving exponents respect the original height ceilings after z top steps. -/
def Stays {F : Type*} [CommSemiring F] {d : ℕ} (Q : DifferentialPolynomial F d)
    (H : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ u ∈ Q.support, ∀ i ≤ u (some (Fin.last d)) + z, totalJetDegree u + z ≤ H i

theorem Stays.step {F : Type*} [Field F] {d : ℕ} {Q : DifferentialPolynomial F d}
    {H : ℕ → ℕ} {z : ℕ} (hs : Stays Q H z) (j : Fin (d+1)) (z' : ℕ)
    (hz : z' = if j = Fin.last d then z+1 else z) :
    Stays (separant Q j) H z' := by
  classical
  intro u hu i hi
  have hu' : u + Finsupp.single (some j) 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    rw [separant, MvPolynomial.coeff_pderiv] at hu
    exact left_ne_zero_of_mul hu
  have he : (u + Finsupp.single (some j) 1 : JetVariable d →₀ ℕ) (some (Fin.last d)) + z =
      u (some (Fin.last d)) + z' := by
    simp only [Finsupp.add_apply, Finsupp.single_apply, Option.some.injEq, hz]
    split <;> omega
  have ht : totalJetDegree (u + Finsupp.single (some j) 1) = totalJetDegree u + 1 := by
    simp only [totalJetDegree, map_add, Finsupp.weight_single, one_smul, jetDegreeWeight]
  have hh := hs _ hu' i (he.symm ▸ hi)
  rw [ht] at hh
  split at hz <;> omega

def cost (n A k K ν e d z : ℕ) (H : ℕ → ℕ) : ℚ :=
  ∑ i ∈ range e, charge n A k K d (H (i+z)-(i+z)) + directJetCommonOrderSum n A k K ν (d - 1)

theorem chain_sum_le_cost {F : Type*} [Field F] {d : ℕ}
    {Q terminal : DifferentialPolynomial F d} {stages : List (SeparantStage F d)}
    (hchain : SeparantChain Q stages terminal) {n A : ℕ} (k K : ℕ) (hAn : A ≤ n) :
    ∀ (H : ℕ → ℕ) (ν e z : ℕ), jetTotalDegree Q ≤ ν → jetDegree Q (Fin.last d) ≤ e → Stays Q H z →
      (stages.map (directJetStageCharge n A k K)).sum ≤ cost n A k K ν e d z H := by
  induction hchain with
  | terminal _ _ =>
    intro H ν e z _ _ _
    simp only [List.map_nil, List.sum_nil, cost, TieredSeparantLists.common_eq]
    exact add_nonneg (sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _)
      (sum_nonneg fun _ _ => charge_nonneg _ _ _ _ _ _)
  | @active Q tail terminal j hne hhighest next ih =>
    intro H ν e z hν he hs
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hhighest).1
    have hlt := jetTotalDegree_separant_lt (Q := Q) (s := j) hdep
    simp only [List.map_cons, List.sum_cons, stageCharge_eq]
    by_cases hj : j = Fin.last d
    · subst hj
      have he1 : 1 ≤ e := hdep.trans_le he
      have hsep : jetDegree (separant Q (Fin.last d)) (Fin.last d) ≤ e - 1 :=
        (jetDegree_separant_le_sub_one Q (Fin.last d)).trans (Nat.sub_le_sub_right he 1)
      have ih' := ih H (ν - 1) (e - 1) (z+1) (by omega) hsep (hs.step (Fin.last d) (z+1) (by simp))
      have hc : charge n A k K (Fin.last d).val (jetTotalDegree Q) ≤ charge n A k K d (H z-z) := by
        rw [Fin.val_last]
        exact charge_mono_weight n A k K d ((jetTotalDegree_le_iff Q _).mpr
          fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega)))
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      have htop : ∑ i ∈ range (e' + 1), charge n A k K d (H (i+z)-(i+z)) =
          ∑ i ∈ range e', charge n A k K d (H (i+(z+1))-(i+(z+1))) + charge n A k K d (H z-z) := by
        rw [sum_range_succ']
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
      have hcom : directJetCommonOrderSum n A k K (ν - 1) (d - 1) ≤
          directJetCommonOrderSum n A k K ν (d - 1) := by
        rw [TieredSeparantLists.common_eq, TieredSeparantLists.common_eq]
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => charge_nonneg _ _ _ _ _ _)
      simp only [Nat.add_sub_cancel] at ih'
      unfold cost at ih' ⊢
      rw [htop]
      linarith
    · have hjv : j.val ≤ d - 1 := by
        have := Fin.val_lt_last hj
        omega
      have ih' := ih H (ν - 1) e z (by omega) ((jetDegree_separant_le Q j (Fin.last d)).trans he)
        (hs.step j z (by simp [hj]))
      have hc : charge n A k K j.val (jetTotalDegree Q) ≤ charge n A k K (d - 1) ν :=
        (charge_mono_order k K hAn _ hjv).trans (charge_mono_weight n A k K (d - 1) hν)
      have hcom : directJetCommonOrderSum n A k K ν (d - 1) =
          directJetCommonOrderSum n A k K (ν - 1) (d - 1) + charge n A k K (d - 1) ν := by
        obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + 1 := ⟨ν - 1, by omega⟩
        rw [TieredSeparantLists.common_eq, TieredSeparantLists.common_eq, sum_range_succ]
        simp
      unfold cost at ih' ⊢
      linarith

theorem cost_eq (n A k K ν e : ℕ) (H : ℕ → ℕ) :
    cost n A k K ν e 3 0 H =
      dimensionSensitiveIncidenceProduct n A k 1 3 *
          ((sumTo (fun i => (H i - i) * (1 + 2*K*(H i - i - 1))^3) e : ℕ) : ℚ) +
        dimensionSensitiveIncidenceProduct n A k 1 2 *
          ((sumTo (fun j => j*(1+2*K*(j-1))^2) (ν+1) : ℕ) : ℚ) := by
  simp only [cost, Nat.add_zero, show (3:ℕ) - 1 = 2 from rfl]
  rw [sumTo_eq, sumTo_eq, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    TieredSeparantLists.common_eq]
  congr 1
  · apply sum_congr rfl
    intro i _
    unfold charge
    push_cast
    ring
  · apply sum_congr rfl
    intro j _
    unfold charge
    push_cast
    ring

open Classical in
/-- A constant-curve certificate whose equation has degree at most `e` in the top jet `Y_d`
bounds the close list by the staircase sum with `e` top-order stages. -/
theorem close_list_le_cost {F : Type} [Field F] (h : ℕ → ℕ) {n k A d ν H e : ℕ} (domain : Fin n ↪ F)
    (received : Fin n → F)
    (cert : SymbolicReceivedCurve.Certificate A k 0 ν d H domain
      (fun i ↦ Polynomial.C (received i)))
    (htop : ∀ u ∈ cert.Q.support, u (some (Fin.last d)) ≤ e)
    (hs : Stays cert.Q h 0)
    (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ringChar F = 0 ∨ max (k - 1) (max d ν) < ringChar F) :
    ∃ list : Finset (Polynomial F),
      (list : Set (Polynomial F)) = closePolynomialSet domain received k A ∧
      (list.card : ℚ) ≤ cost n A k (max k (d + 1)) ν e d 0 h := by
  obtain ⟨stages, terminal, list, hchain, hlist, _, hactual⟩ :=
    exists_closePolynomial_list_of_curve_certificate_actualStages domain received cert hkA hchar
  have hweight := (cert.specialization_sound (RingHom.id F) (0 : F)).2.1
  have htop' : jetDegree (MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id F) 0) cert.Q)
      (Fin.last d) ≤ e := by
    unfold jetDegree
    rw [MvPolynomial.degreeOf_le_iff]
    intro u hu
    exact htop u (MvPolynomial.support_map_subset _ _ hu)
  exact ⟨list, hlist, hactual.trans
    (chain_sum_le_cost hchain k (max k (d + 1)) hAn h ν e 0 hweight htop'
      (fun u hu => hs u (MvPolynomial.support_map_subset _ _ hu)))⟩


end
end ProximityGap.StaircaseLists

#print axioms ProximityGap.StaircaseLists.close_list_le_cost
