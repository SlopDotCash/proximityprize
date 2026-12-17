/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeResidualAccounting

/-! # Integer quadratic core-union bounds for rich MCA heads

The adjacent-integer polynomial `(m-a)(m-a-1)` is nonnegative at every
integer occupancy. Summing it gives a sharper union bound than continuous
Cauchy--Schwarz, and an unconditional bound on actual removed heads.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.IntegerQuadraticHeads
open Finset Polynomial Code
open SecondPrimeResidualAccounting TwoSurfaceFactorAccounting SecondPrimeEighthAssembly
open HalfPredecessorBadEventRichPointBridge HalfPredecessorLineCoreGeometry
open HalfPredecessorSecantLines
open scoped NNReal

/-- The exact integer second-moment inequality. -/
theorem adjacent (m a : ℕ) : (2 * a + 1) * m ≤ m ^ 2 + a * (a + 1) := by
  by_cases h : m ≤ a
  · nlinarith [Nat.zero_le ((a - m) * (a - m + 1))]
  · have : a + 1 ≤ m := by omega
    nlinarith [Nat.zero_le ((m - a) * (m - a - 1))]

/-- Rounded union bound, with an arbitrary positive integer tangent index. -/
def unionBound (c d j a : ℕ) : ℕ :=
  (2 * a * j * c - j * (j - 1) * d + a * (a + 1) - 1) / (a * (a + 1))

/-- Arbitrary finite sets; sizes need only be lower bounded. -/
theorem core_union {I J : Type*} [DecidableEq I]
    (S : Finset J) (C : J → Finset I) {c d a : ℕ} (ha : 0 < a)
    (hc : ∀ i ∈ S, c ≤ (C i).card)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C i ∩ C j).card ≤ d) :
    unionBound c d S.card a ≤ (S.biUnion C).card := by
  classical
  let U := S.biUnion C
  let deg (x : I) : ℕ := (S.filter fun i => x ∈ C i).card
  have hsumDeg : ∑ x ∈ U, deg x = ∑ i ∈ S, (C i).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have hsub : C i ⊆ U := Finset.subset_biUnion_of_mem C hi
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hsumSq : ∑ x ∈ U, deg x ^ 2 = ∑ i ∈ S, ∑ j ∈ S, (C i ∩ C j).card := by
    have hpoint (x : I) : deg x ^ 2 = ∑ i ∈ S, ∑ j ∈ S, if x ∈ C i ∩ C j then 1 else 0 := by
      rw [sq]
      simp only [deg, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : x ∈ C i <;> by_cases hj : x ∈ C j <;> simp [hi, hj]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : C i ∩ C j ⊆ U := Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem C hi)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have hsumPair : ∑ i ∈ S, ∑ j ∈ S, (C i ∩ C j).card ≤
      (∑ i ∈ S, (C i).card) + S.card * ((S.card - 1) * d) := by
    have hinner (i : J) (hi : i ∈ S) :
        ∑ j ∈ S, (C i ∩ C j).card ≤ (C i).card + (S.card - 1) * d := by
      rw [← Finset.add_sum_erase S (fun j => (C i ∩ C j).card) hi, Finset.inter_self]
      apply Nat.add_le_add_left
      calc ∑ j ∈ S.erase i, (C i ∩ C j).card
          ≤ ∑ _j ∈ S.erase i, d := Finset.sum_le_sum fun j hj =>
            hd i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        _ = (S.card - 1) * d := by simp [Finset.card_erase_of_mem hi]
    calc ∑ i ∈ S, ∑ j ∈ S, (C i ∩ C j).card
        ≤ ∑ i ∈ S, ((C i).card + (S.card - 1) * d) := Finset.sum_le_sum hinner
      _ = (∑ i ∈ S, (C i).card) + S.card * ((S.card - 1) * d) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hs := sum_le_sum (s := U) (fun x _ => adjacent (deg x) a)
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hs
  rw [hsumDeg, hsumSq] at hs
  have hc' : S.card * c ≤ ∑ i ∈ S, (C i).card := by simpa using sum_le_sum hc
  have hs' : 2 * a * (S.card * c) ≤ a * (a + 1) * U.card + S.card * (S.card - 1) * d := by
    nlinarith
  have hnum : 2 * a * S.card * c - S.card * (S.card - 1) * d ≤ a * (a + 1) * U.card := by
    have hh : 2 * a * S.card * c = 2 * a * (S.card * c) := by ring
    omega
  have hpos : 0 < a * (a + 1) := Nat.mul_pos ha (by omega)
  unfold unionBound
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hpos).mpr
  change _ < (U.card + 1) * (a * (a + 1))
  exact lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ hpos) (by decide : 0 < 1))
    (by nlinarith [hnum])

/-- Retain the old bound and add the integer second-moment charge. -/
def headMass (n e d c j : ℕ) : ℕ :=
  if j < 3 then SecondPrimeResidualAccounting.headMass n e d c j
  else min (SecondPrimeResidualAccounting.headMass n e d c j)
    (j * n - (j - 1) * unionBound c d j (j / 2))

/-- Full actual-head bound, with all received-pair and domain quantifiers. -/
theorem head_mass_le {I F : Type} [Fintype I] [Nonempty I]
    [Field F] [Finite F] [DecidableEq F]
    {dom : I ↪ F} {d : ℕ} {δ : ℝ≥0} {u : WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom (d + 1) δ u) {n t e c : ℕ}
    (hn : Fintype.card I = n) (ht : t ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊) (hte : t + e = n)
    (H : Finset (LineParameter F)) (hH : H ⊆ lineParameters fam)
    (hcore : ∀ h ∈ H, c ≤ (jointCore dom (u 0) (u 1) h.1 h.2).card)
    (hover : n + 2 * d < 3 * c) :
    (H.biUnion (pointsOn fam)).card ≤ headMass n e d c H.card := by
  classical
  let _ := Fintype.ofFinite F
  have hold := SecondPrimeResidualAccounting.head_mass_le fam hn ht hte H hH hcore hover
  unfold headMass
  split_ifs with hlt
  · exact hold
  refine le_min hold ?_
  obtain ⟨a,b,hab,hcoll⟩ := collinear_of_three_core_overflow fam hn H hH (by omega) hcore
    (by simpa using hover)
  have hcol := _root_.ProximityGap.TerminalCollinearHeadCount.collinear_card fam H hH a b hab hcoll
  let Cr (h : LineParameter F) := jointCore dom (u 0) (u 1) h.1 h.2
  let U := H.biUnion Cr
  change (H.biUnion (pointsOn fam)).card ≤ U.card + (Fintype.card I - U.card) * H.card at hcol
  rw [hn] at hcol
  have hUn : U.card ≤ n := hn ▸ Finset.card_le_univ U
  have hpair : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → (Cr h₁ ∩ Cr h₂).card ≤ d :=
    fun h₁ hh₁ h₂ hh₂ hne => by
      simpa using pairwise_core_inter_le fam (by omega) (hH hh₁) (hH hh₂) hne
  exact hcol.trans (union_charge_le (by omega) hUn (core_union H Cr (by omega) hcore hpair))

#print axioms core_union
#print axioms head_mass_le
end ArkLib.ProximityGap.Frontier.IntegerQuadraticHeads
