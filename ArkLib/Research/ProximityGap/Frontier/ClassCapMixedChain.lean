/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SharpMixedChain
/-! # Class-dependent degree caps in the mixed MCA separant charge
The support invariant follows `StaircaseCharge.Stays`, generalized from fields
to commutative rings. Each top - jet separant uses its own surviving degree cap.
-/
set_option autoImplicit false
namespace ProximityGap.ClassCapMixedChain
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open SharpMixedChain StratifiedSecondOrderProduction
/-- After `z` top derivatives, surviving monomials obey the original caps. -/
def Stays {R : Type*} [CommSemiring R] {d : ℕ} (Q : DifferentialPolynomial R d)
    (C : ℕ → ℕ) (z : ℕ) : Prop :=
  ∀ u ∈ Q.support, ∀ i ≤ u (some (Fin.last d)) + z, totalJetDegree u + z ≤ C i
/-- A separant preserves the caps, advancing the top-derivative counter when needed. -/
theorem Stays.step {R : Type*} [CommRing R] {d : ℕ} {Q : DifferentialPolynomial R d}
    {C : ℕ → ℕ} {z : ℕ} (hs : Stays Q C z) (j : Fin (d + 1)) (z' : ℕ)
    (hz : z' = if j = Fin.last d then z + 1 else z) : Stays (separant Q j) C z' := by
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
/-- Sum of class-specific top charges and the lower-order quadratic budget. -/
def cost (k C₃ C₂ B v e z : ℕ) (C : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, high k C₃ C₂ (C (i + z) - (i + z))) + B * (∑ t ∈ range (v + 1), t ^ 2)
open Classical in
/-- The mixed chain charge respects any supplied support-cap profile. -/
theorem chain_bound {R : Type*} [CommRing R] [DecidableEq (SeparantStage R 2)]
    {Q term : DifferentialPolynomial R 2} {stages : List (SeparantStage R 2)}
    (hc : SeparantChain Q stages term) {n k L A H h C₃ C₂ B : ℕ}
    (hk : 0 < k) (hh : h ≤ H)
    (hC₃ : coeffThree n k L A H ≤ C₃) (hC₂ : coeffTwo n k L A H ≤ C₂)
    (hB : ∀ j : Fin 3, j.val < 2 → stageUnit j.val n k L A H ≤ B) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      Stays Q C z →
      ∑ s ∈ stages.toFinset, regularPowerBatchedAgreementSharpBound s.2.val n 1 k k L A
        (jetTotalDegree s.1) h ≤ (cost k C₃ C₂ B v e z C : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have ht : 0 < jetTotalDegree Q := hdep.trans_le (jetDegree_le_total _ _)
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top := stage_le_high hh hv' hC₃ hC₂
      have hstep : high k C₃ C₂ (C z - z) + cost k C₃ C₂ B v e (z + 1) C ≤
          cost k C₃ C₂ B (v + 1) (e + 1) z C := by
        unfold cost
        rw [sum_range_succ' (fun i => high k C₃ C₂ (C (i + z) - (i + z))),
          sum_range_succ (fun t : ℕ => t ^ 2) (v + 1), mul_add B]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he) (hs.step _ _ (by rw [ite_eq_right hj']))
      have low : regularPowerBatchedAgreementSharpBound j.val n 1 k k L A (jetTotalDegree Q) h ≤
          ((B * (v + 1) ^ 2 : ℕ) : ℚ) := by
        apply (stage_le_unit j.val n k L A H (jetTotalDegree Q) h hk ht hh).trans
        have hp : (jetTotalDegree Q) ^ (j.val + 1) ≤ (v + 1) ^ 2 :=
          (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.cast_mul]
        exact mul_le_mul (hB j ho) (by exact_mod_cast hp) (by positivity) (by positivity)
      have hstep : B * (v + 1) ^ 2 + cost k C₃ C₂ B v e z C = cost k C₃ C₂ B (v + 1) e z C := by
        simp only [cost, sum_range_succ (fun t : ℕ => t ^ 2) (v + 1), mul_add]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)
#print axioms Stays.step
#print axioms chain_bound
end ProximityGap.ClassCapMixedChain
