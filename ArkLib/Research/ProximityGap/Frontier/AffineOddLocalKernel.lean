/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound
/-! # Exact odd-characteristic three-core prices

The nine-site strictness is derived from actual full-core degrees. The local
certificate also consumes the row-level Fano exclusion in its geometric client.
-/
set_option autoImplicit false
namespace ProximityGap.AffineOddLocalKernel
open Finset AffineCoreExclusion AffineFullPlanes AffineCoreTriangleCharge
  AffinePlanePartition AffinePlaneSurplus AffineCoreFlagBounds
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [DecidableEq F]

theorem nine_star (D : I ↪ F) (u v : I → F) (S : Finset I)
    (L : Finset (Finset I)) (cs : S.card=9) (cl : L.card=10)
    (hc : ∀ K ∈ L, IsCore D u v K) (sz : ∀ K ∈ L, K.card=3)
    (inside : ∀ K ∈ L, K ⊆ S) : (edges L).card ≤ 88 := by
  have deg (i : I) : degree L i ≤ 4 := by
    have h := site_degree D u v S L 3 hc sz inside i
    rw [cs] at h
    omega
  have cost (i : I) : degree L i*(degree L i-1) ≤ 3*degree L i := by
    have h := deg i
    interval_cases h' : degree L i <;> decide
  have sumdeg : ∑ i : I, degree L i=30 := by rw [degree_sum L sz,cl]
  have sumedge : ∑ i : I, degree L i*(degree L i-1)=(edges L).card := by
    rw [← neighbor_sum D u v L hc,← edges_card]
  have upper := sum_le_sum (s := (univ : Finset I)) (fun i _ => cost i)
  rw [sumedge,← mul_sum,sumdeg] at upper
  have even : 2 ∣ (edges L).card := by
    rw [← sumedge]
    exact dvd_sum (fun i _ => (Nat.even_mul_pred_self _).two_dvd)
  have not90 : (edges L).card ≠ 90 := by
    intro eq
    have sums : (∑ i : I, degree L i*(degree L i-1))=∑ i : I, 3*degree L i := by
      rw [sumedge,← mul_sum,sumdeg,eq]
      decide
    have each := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ (univ : Finset I)) => cost i)).mp sums
    have div4 : 4 ∣ ∑ i : I, degree L i := by
      apply dvd_sum
      intro i _
      have h := deg i
      have e := each i (mem_univ i)
      interval_cases h' : degree L i <;> norm_num at e <;> decide
    rw [sumdeg] at div4
    norm_num at div4
  omega
/-- The parity of the ordered core-pair count. -/
theorem edges_even (D : I ↪ F) (u v : I → F) (L : Finset (Finset I))
    (hc : ∀ K ∈ L, IsCore D u v K) : 2 ∣ (edges L).card := by
  rw [edges_card,neighbor_sum D u v L hc]
  exact dvd_sum (fun i _ => (Nat.even_mul_pred_self _).two_dvd)

set_option maxHeartbeats 32000000 in
/-- The sharp odd-characteristic local surplus, with finite cases only in counts. -/
theorem local_price (s l N T : ℕ) (hs : 5 ≤ s) (upper : s ≤ 32)
    (pop : 3*l ≤ s*((s-1)/2))
    (five : s=5 → l ≤ 2) (seven : s=7 → l ≤ 6)
    (nine : s=9 → l=10 → N ≤ 88) (even : 2 ∣ N)
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 3*l*((s-1)/2-1))
    (flags : (s-3)*l ≤ T) (anchors : 2*N ≤ 3*T)
    (density : (s-1).choose 2 ≤ T) (supply : 8 ≤ T) :
    108+17*N ≤ 27*T := by
  have hl : l ≤ s*((s-1)/2)/3 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using pop)
  obtain ⟨E,rfl⟩ := even
  interval_cases s <;> norm_num [Nat.choose] at pop stars flags density hl five seven nine
  all_goals interval_cases l <;> norm_num at pairs stars flags nine <;> omega

#print axioms nine_star
#print axioms edges_even
#print axioms local_price
end ProximityGap.AffineOddLocalKernel
