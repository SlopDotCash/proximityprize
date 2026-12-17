/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/ExactPeelRankD2.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelKernel

/-!
# Exact order-two Kronecker–Pascal slice ranks
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
open scoped BigOperators

noncomputable section

/-! #### Explicit `B -> B + 1` Bijection & Exact `d = 2` `peelSlice` Counting Identity -/

private def hq2 (s A q : ℕ) : ℕ :=
  if 2 * q ≤ A ∧ q ≤ s then min (s - q) (A - 2 * q) + 1 else 0

private def tq2 (s B L q : ℕ) : ℕ :=
  if 2 * q ≤ B ∧ q ≤ s then
    let bq := min (s - q) (B - 2 * q)
    let Lq := nextL 2 (s - q) (B - 2 * q) L
    if Lq ≤ bq then bq + 1 - Lq else 0
  else 0

private def tmid2 (s B L q : ℕ) : ℕ :=
  if 2 * q ≤ B ∧ q ≤ s then
    let bq1 := min (s - q) (B + 1 - 2 * q)
    let Lq := nextL 2 (s - q) (B - 2 * q) L
    if Lq ≤ bq1 then bq1 + 1 - Lq else 0
  else 0

private def peelRHS2 (s A B L : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (s + 1), (tq2 s B L q - hq2 s A q)

private theorem sum_hq2_eq_card_peelH (s A : ℕ) :
    ∑ q ∈ Finset.range (s + 1), hq2 s A q = (peelH 2 s A).card := by
  let fib (q : ℕ) : Finset (Fin 2 → ℕ) := (peelH 2 s A).filter fun u => u 0 = q
  have hpart : (peelH 2 s A).card = ∑ q ∈ Finset.range (s + 1), (fib q).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
      constructor
      · intro hu
        have hW := (mem_peelH.mp hu).1
        simp only [vecW, Fin.sum_univ_two] at hW
        exact ⟨u 0, by omega, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    · intro q1 _ q2 _ hne
      change Disjoint (fib q1) (fib q2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  dsimp only [hq2]
  by_cases h2q : 2 * q ≤ A
  · rw [ite_eq_left ⟨h2q, hqs⟩]
    let g : ℕ → (Fin 2 → ℕ) := fun u1 => ![q, u1]
    have heq : fib q = (Finset.range (min (s - q) (A - 2 * q) + 1)).image g := by
      ext u
      simp only [fib, Finset.mem_filter, mem_peelH, Finset.mem_image, Finset.mem_range,
        vecW, vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero]
      constructor
      · rintro ⟨⟨h1, h2⟩, hu0⟩
        refine ⟨u 1, by omega, ?_⟩
        funext i; fin_cases i <;> simp [g, hu0]
      · rintro ⟨u1, hu1, rfl⟩
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
        · simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    rw [heq, Finset.card_image_of_injective _ (fun x y h => by
      have := congrFun h 1; simpa [g] using this), Finset.card_range]
  · rw [ite_eq_right (fun h => h2q h.1)]
    symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hU := (mem_peelH.mp hu'.1).2
    simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at hU
    omega

private theorem sum_tq2_eq_card_peelT (s B L : ℕ) :
    ∑ q ∈ Finset.range (s + 1), tq2 s B L q = (peelT 2 s B L).card := by
  -- Double counting via coordinate `v 1` and its contiguous `v 0`-fiber `[a(v1), a(v1) + t(v1))`!
  let a_f (v1 : ℕ) : ℕ := L - 2 * v1
  let b_f (v1 : ℕ) : ℕ := if v1 ≤ s ∧ v1 ≤ B then min (s - v1) ((B - v1) / 2) + 1 else 0
  let t_f (v1 : ℕ) : ℕ := b_f v1 - a_f v1
  have htq_card (q : ℕ) (hqs : q ≤ s) :
      tq2 s B L q = ((Finset.range (s + 1)).filter fun v1 => q < t_f v1).card := by
    have hiff (v1 : ℕ) :
        (v1 ≤ s ∧ q < t_f v1) ↔
        (2 * q ≤ B ∧ q ≤ s ∧ nextL 2 (s - q) (B - 2 * q) L ≤ v1 ∧
          v1 ≤ min (s - q) (B - 2 * q)) := by
      dsimp only [t_f, b_f, a_f]
      rw [nextL_le_iff]
      by_cases hc : v1 ≤ s ∧ v1 ≤ B
      · rw [ite_eq_left hc]
        constructor
        · rintro ⟨_, hlt⟩
          have hle : L - 2 * v1 + q ≤ min (s - v1) ((B - v1) / 2) := by omega
          have h1 : L - 2 * v1 + q ≤ s - v1 := (le_min_iff.mp hle).1
          have h2 : 2 * (L - 2 * v1 + q) ≤ B - v1 := by
            have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (le_min_iff.mp hle).2
            omega
          refine ⟨by omega, hqs, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨h2q, _, ⟨hL1, hL2⟩, hv1⟩
          refine ⟨by omega, ?_⟩
          have h1 : L - 2 * v1 + q ≤ s - v1 := by omega
          have h2 : L - 2 * v1 + q ≤ (B - v1) / 2 :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
          omega
      · rw [ite_eq_right hc]
        constructor
        · rintro ⟨_, hlt⟩; omega
        · rintro ⟨_, _, _, hv1⟩; exfalso; exact hc ⟨by omega, by omega⟩
    dsimp only [tq2]
    by_cases h2q : 2 * q ≤ B
    · rw [ite_eq_left ⟨h2q, hqs⟩]
      let bq := min (s - q) (B - 2 * q)
      let Lq := nextL 2 (s - q) (B - 2 * q) L
      by_cases hLq : Lq ≤ bq
      · rw [ite_eq_left hLq]
        have heq : ((Finset.range (s + 1)).filter fun v1 => q < t_f v1) =
            (Finset.range (bq + 1 - Lq)).image (fun x => Lq + x) := by
          ext v1
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.lt_succ_iff]
          rw [hiff v1]
          constructor
          · rintro ⟨_, _, h1, h2⟩; exact ⟨v1 - Lq, by dsimp only [bq, Lq] at *; omega, by omega⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨h2q, hqs, by dsimp only [Lq]; omega, by dsimp only [bq, Lq] at *; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
      · rw [ite_eq_right hLq]
        symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v1 hv1
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hv1
        have := (hiff v1).mp hv1
        dsimp only [bq, Lq] at hLq; omega
    · rw [ite_eq_right (fun h => h2q h.1)]
      symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v1 hv1
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hv1
      exact h2q ((hiff v1).mp hv1).1
  have hsum_swap :
      ∑ q ∈ Finset.range (s + 1), tq2 s B L q =
      ∑ v1 ∈ Finset.range (s + 1), t_f v1 := by
    calc
      ∑ q ∈ Finset.range (s + 1), tq2 s B L q
        = ∑ q ∈ Finset.range (s + 1), ((Finset.range (s + 1)).filter fun v1 => q < t_f v1).card :=
          Finset.sum_congr rfl fun q hq => htq_card q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
      _ = ∑ q ∈ Finset.range (s + 1), ∑ v1 ∈ Finset.range (s + 1), if q < t_f v1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => ?_; rw [Finset.card_filter]
      _ = ∑ v1 ∈ Finset.range (s + 1), ∑ q ∈ Finset.range (s + 1), if q < t_f v1 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ v1 ∈ Finset.range (s + 1), t_f v1 := by
          refine Finset.sum_congr rfl fun v1 hv1 => ?_
          have hv1s : v1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
          have htf_le : t_f v1 ≤ s + 1 := by dsimp only [t_f, b_f, a_f]; split_ifs <;> omega
          rw [← Finset.card_filter]
          have heq : ((Finset.range (s + 1)).filter fun q => q < t_f v1) = Finset.range (t_f v1) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [heq, Finset.card_range]
  rw [hsum_swap]
  let fib (v1 : ℕ) : Finset (Fin 2 → ℕ) := (peelT 2 s B L).filter fun v => v 1 = v1
  have hpart : (peelT 2 s B L).card = ∑ v1 ∈ Finset.range (s + 1), (fib v1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
      constructor
      · intro hv
        have hW := (mem_peelT.mp hv).1
        simp only [vecW, Fin.sum_univ_two] at hW
        exact ⟨v 1, by omega, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro v1 _ v2 _ hne
      change Disjoint (fib v1) (fib v2)
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun v1 hv1 => ?_
  have hv1s : v1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv1)
  have hfib_eq : fib v1 = (Finset.range (t_f v1)).image (fun q => ![a_f v1 + q, v1]) := by
    ext v
    simp only [fib, Finset.mem_filter, mem_peelT, Finset.mem_image, Finset.mem_range,
      vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero, zero_add, one_mul]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hv1'⟩
      have hbc : v1 ≤ s ∧ v1 ≤ B := ⟨hv1s, by omega⟩
      have hdiv : v 0 ≤ (B - v1) / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      refine ⟨v 0 - a_f v1, ?_, ?_⟩
      · dsimp only [t_f, b_f, a_f]; rw [ite_eq_left hbc]; omega
      · funext i; fin_cases i
        · change a_f v1 + (v 0 - a_f v1) = v 0; dsimp only [a_f]; omega
        · change v1 = v 1; exact hv1'.symm
    · rintro ⟨q, hq, rfl⟩
      dsimp only [t_f, b_f, a_f] at hq
      split_ifs at hq with hbc
      · have hle : L - 2 * v1 + q ≤ min (s - v1) ((B - v1) / 2) := by omega
        have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (le_min_iff.mp hle).2
        have hs' := (le_min_iff.mp hle).1
        refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [a_f]; omega
      · omega
  rw [hfib_eq, Finset.card_image_of_injective _ (fun x y h => by
    have := congrFun h 0; simp at this; omega), Finset.card_range]

private theorem sum_hq2_sub_tq2_eq_peelDefect (s A gap L : ℕ) (hL : L ≠ 0) :
    ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) L q) =
      peelDefect 2 s A gap L := by
  simp only [peelDefect, hL, ↓reduceIte]
  let R := min s (A / 2) + 1
  have hR_le : R ≤ s + 1 := by dsimp only [R]; omega
  rw [← Finset.sum_subset (Finset.range_mono hR_le)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hqR : q < R := Finset.mem_range.mp hq
    have hqs : q ≤ s := by dsimp only [R] at hqR; omega
    have h2q : 2 * q ≤ A := by
      have hd : q ≤ A / 2 := by dsimp only [R] at hqR; omega
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hd; omega
    have hB' : A - 2 * q + gap = A + gap - 2 * q := by omega
    unfold hq2 tq2
    rw [ite_eq_left ⟨h2q, hqs⟩, ite_eq_left ⟨by omega, hqs⟩, hB']
    by_cases hLq0 : nextL 2 (s - q) (A + gap - 2 * q) L = 0
    · rw [hLq0, ite_eq_left rfl, ite_eq_left (Nat.zero_le _), Nat.sub_zero]; omega
    · rw [ite_eq_right hLq0]
  · intro q hq1 hqR
    have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
    have hnot : ¬ (2 * q ≤ A) := by
      intro h2q
      have hd : q ≤ A / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      exact hqR (Finset.mem_range.mpr (by dsimp only [R]; omega))
    unfold hq2; rw [ite_eq_right (fun h => hnot h.1), Nat.zero_sub]

private theorem card_peelH_add_rhs_eq (s A gap L : ℕ) :
    (peelH 2 s A).card + peelRHS2 s A (A + gap) L =
      (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L := by
  have hpoint :
      ∑ q ∈ Finset.range (s + 1), hq2 s A q +
        ∑ q ∈ Finset.range (s + 1), (tq2 s (A + gap) L q - hq2 s A q) =
      ∑ q ∈ Finset.range (s + 1), tq2 s (A + gap) L q +
        ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) L q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by omega
  rw [sum_hq2_eq_card_peelH, sum_tq2_eq_card_peelT] at hpoint
  by_cases hL : L = 0
  · subst hL
    have hpd0 : peelDefect 2 s A gap 0 = 0 := by simp [peelDefect]
    have hsub0 : ∑ q ∈ Finset.range (s + 1), (hq2 s A q - tq2 s (A + gap) 0 q) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [hq2, tq2, nextL, Nat.zero_sub, mul_zero, Nat.not_lt_zero, ↓reduceIte, max_self,
        Nat.zero_le, Nat.sub_zero]
      split_ifs <;> omega
    rw [hsub0] at hpoint
    rw [hpd0]
    exact hpoint
  · rw [sum_hq2_sub_tq2_eq_peelDefect s A gap L hL] at hpoint
    exact hpoint

/-! #### 4-Lemma Explicit Bijection for `B -> B + 1` (`peelLeadSet2` vs `peelRHS2`) -/

private def inQs1Lin (s A B L q : ℕ) : Prop :=
  q ≤ s ∧ 2 * q ≤ B ∧ B + 1 ≤ s + q ∧
  L + 3 * q ≤ s + B + 1 ∧ 2 * L + 8 * q ≤ 4 * B + 3 ∧
  (A < 2 * q ∨ (L + q + A ≤ s + B ∧ 2 * L + 2 * q + 3 * A ≤ 4 * B))

private def inQs2Lin (s A B L q : ℕ) : Prop :=
  q ≤ s ∧ 2 * q ≤ B ∧ L + q ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q) % 3 = 0 ∧
  B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s ∧
  2 * L + 5 * q ≤ 3 * s + B + 1 ∧ 2 * L + 8 * q ≤ 4 * B + 4 ∧
  (A < 2 * q ∨ (A + 1 ≤ s + q ∧ 2 * L + 3 * A + 2 ≤ 3 * s + B + q ∧ 2 * L + 2 * q + 3 * A ≤ 4 * B + 1))

private def inVsetLin (s A B L v0 : ℕ) : Prop :=
  v0 ≤ s ∧ 2 * v0 ≤ B + 1 ∧ B + 1 ≤ s + v0 ∧ 3 * v0 + L ≤ 2 * B + 2 ∧
  v0 + A + 1 + L ≤ B + 1 + s ∧ 2 * A + 2 + L ≤ B + 1 + s + v0 ∧ 2 * A + 2 + L ≤ 2 * B + 2 + v0

private theorem d1_step_iff (s A B L q : ℕ) (hAB : A ≤ B) (hqs : q ≤ s) :
    let d0 := tq2 s B L q - hq2 s A q
    let dm := tmid2 s B L q - hq2 s A q
    d0 ≤ dm ∧ dm ≤ d0 + 1 ∧ (d0 < dm ↔ inQs1Lin s A B L q) := by
  unfold tq2 tmid2 hq2
  dsimp only
  set L0 := nextL 2 (s - q) (B - 2 * q) L
  have hnext (V : ℕ) : L0 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B - 2 * q) + 3 * V :=
    nextL_le_iff 2 (s - q) (B - 2 * q) L V
  by_cases h2q : 2 * q ≤ B
  · simp only [h2q, hqs, and_self, ↓reduceIte]
    by_cases hBs : B + 1 ≤ s + q
    · have hm0 : min (s - q) (B - 2 * q) = B - 2 * q := by omega
      have hm1 : min (s - q) (B + 1 - 2 * q) = B + 1 - 2 * q := by omega
      rw [hm0, hm1]
      have hL1 := hnext (B + 1 - 2 * q)
      have hL2 := hnext (B - A)
      by_cases h2qA : 2 * q ≤ A
      · simp only [h2qA, and_self, ↓reduceIte]
        have hmA : min (s - q) (A - 2 * q) = A - 2 * q := by omega
        rw [hmA]
        by_cases hL : L0 ≤ B - A
        · have hL0_le : L0 ≤ B - 2 * q := by omega
          have hL1_le : L0 ≤ B + 1 - 2 * q := by omega
          rw [ite_eq_left hL0_le, ite_eq_left hL1_le]
          have hlin := hL2.mp hL
          unfold inQs1Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
        · have hle_eq :
              (if L0 ≤ B + 1 - 2 * q then B + 1 - 2 * q + 1 - L0 else 0) - (A - 2 * q + 1) = 0 ∧
              (if L0 ≤ B - 2 * q then B - 2 * q + 1 - L0 else 0) - (A - 2 * q + 1) = 0 := by
            split_ifs <;> omega
          rw [hle_eq.1, hle_eq.2]
          unfold inQs1Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, h5 | ⟨h5a, h5b⟩⟩
          · omega
          · exact hL (hL2.mpr ⟨by omega, by omega⟩)
      · simp only [h2qA, false_and, ↓reduceIte, Nat.sub_zero]
        by_cases hL : L0 ≤ B + 1 - 2 * q
        · have hstep :
              (if L0 ≤ B + 1 - 2 * q then B + 1 - 2 * q + 1 - L0 else 0) =
              (if L0 ≤ B - 2 * q then B - 2 * q + 1 - L0 else 0) + 1 := by
            rw [ite_eq_left hL]; split_ifs <;> omega
          rw [hstep]
          have hlin := hL1.mp hL
          unfold inQs1Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
        · have hL0n : ¬ (L0 ≤ B - 2 * q) := by omega
          rw [ite_eq_right hL, ite_eq_right hL0n]
          unfold inQs1Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          exact hL (hL1.mpr ⟨by omega, by omega⟩)
    · have hm0 : min (s - q) (B - 2 * q) = s - q := by omega
      have hm1 : min (s - q) (B + 1 - 2 * q) = s - q := by omega
      rw [hm0, hm1]
      unfold inQs1Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.2.1 hBs⟩⟩
  · have h2qA : ¬ (2 * q ≤ A) := by omega
    simp only [h2q, h2qA, false_and, ↓reduceIte, Nat.sub_zero]
    unfold inQs1Lin
    refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩

private theorem d2_step_iff (s A B L q : ℕ) (hAB : A ≤ B) (hL : 1 ≤ L) (hqs : q ≤ s) :
    let dm := tmid2 s B L q - hq2 s A q
    let d1 := tq2 s (B + 1) L q - hq2 s A q
    dm ≤ d1 ∧ d1 ≤ dm + 1 ∧ (dm < d1 ↔ inQs2Lin s A B L q) := by
  unfold tq2 tmid2 hq2
  dsimp only
  by_cases h2q : 2 * q ≤ B
  · have h2q1 : 2 * q ≤ B + 1 := by omega
    simp only [h2q, h2q1, hqs, and_self, ↓reduceIte]
    set L0 := nextL 2 (s - q) (B - 2 * q) L
    set L1 := nextL 2 (s - q) (B + 1 - 2 * q) L
    have hL0_iff (V : ℕ) : L0 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B - 2 * q) + 3 * V :=
      nextL_le_iff 2 (s - q) (B - 2 * q) L V
    have hL1_iff (V : ℕ) : L1 ≤ V ↔ L ≤ (s - q) + V ∧ 2 * L ≤ (B + 1 - 2 * q) + 3 * V :=
      nextL_le_iff 2 (s - q) (B + 1 - 2 * q) L V
    have hL1_le_L0 : L1 ≤ L0 := (hL1_iff L0).mpr (by
      have h := (hL0_iff L0).mp (le_refl L0); omega)
    have hL0_le_L1_succ : L0 ≤ L1 + 1 := (hL0_iff (L1 + 1)).mpr (by
      have h := (hL1_iff L1).mp (le_refl L1); omega)
    have hdrop_iff : L1 < L0 ↔
        (B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s ∧
         3 * L1 = 2 * L + 2 * q - B - 1) := by
      constructor
      · intro hlt
        have h1 := (hL1_iff L1).mp (le_refl L1)
        have h0 : ¬ (L0 ≤ L1) := by omega
        rw [hL0_iff] at h0
        have hmod : 2 * L = (B + 1 - 2 * q) + 3 * L1 := by omega
        have hB2L : B < 2 * L + 2 * q := by omega
        have h3L1 : 3 * L1 = 2 * L + 2 * q - B - 1 := by omega
        refine ⟨hB2L, by omega, h3L1⟩
      · rintro ⟨hB2L, h3s, h3L1⟩
        by_contra hge
        have hle : L0 ≤ L1 := by omega
        have h := (hL0_iff L1).mp hle
        omega
    have hL1_3eq (h : L + q ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q) % 3 = 0 ∧
        B < 2 * L + 2 * q ∧ L + B + q + 1 ≤ 3 * s) :
        3 * L1 = 2 * L + 2 * q - B - 1 := by
      let u := (2 * L + 2 * q - B - 1) / 3
      have hu3 : 3 * u = 2 * L + 2 * q - B - 1 := by omega
      have hle : L1 ≤ u := (hL1_iff u).mpr ⟨by omega, by omega⟩
      have hge : u ≤ L1 := by
        have h1 := (hL1_iff L1).mp (le_refl L1); omega
      omega
    set bq := min (s - q) (B + 1 - 2 * q)
    have hbq_le1 : bq ≤ s - q := min_le_left _ _
    have hbq_le2 : bq ≤ B + 1 - 2 * q := min_le_right _ _
    have hbq_iff (x : ℕ) : x ≤ bq ↔ x ≤ s - q ∧ x ≤ B + 1 - 2 * q := le_min_iff
    by_cases h2qA : 2 * q ≤ A
    · simp only [h2qA, and_self, ↓reduceIte]
      set aq := min (s - q) (A - 2 * q)
      have haq_le_bq : aq ≤ bq := by dsimp only [aq, bq]; omega
      by_cases hlt : L1 < L0
      · obtain ⟨hB2L, h3s, h3L1⟩ := hdrop_iff.mp hlt
        have hL0eq : L0 = L1 + 1 := by omega
        rw [hL0eq]
        by_cases hact : L1 + aq + 1 ≤ bq
        · have hL1_le : L1 ≤ bq := by omega
          have hstep :
              (if L1 ≤ bq then bq + 1 - L1 else 0) - (aq + 1) =
              ((if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) - (aq + 1)) + 1 := by
            rw [ite_eq_left hL1_le]; split_ifs <;> omega
          rw [hstep]
          have haq_lt : aq < bq := by omega
          have hAsq : A + 1 ≤ s + q := by dsimp only [aq, bq] at haq_lt; omega
          have haq_eq : aq = A - 2 * q := by dsimp only [aq]; omega
          have hL1_bq := (hbq_iff L1).mp hL1_le
          have hact_bq := (hbq_iff (L1 + (A - 2 * q) + 1)).mp (by omega)
          have hmod3 : (2 * B + 2 - L - q) % 3 = 0 := by omega
          unfold inQs2Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, hmod3, by omega, by omega, by omega, by omega,
            Or.inr ⟨hAsq, by omega, by omega⟩⟩
        · have h0 :
              (if L1 ≤ bq then bq + 1 - L1 else 0) - (aq + 1) = 0 ∧
              (if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) - (aq + 1) = 0 := by
            split_ifs <;> omega
          rw [h0.1, h0.2]
          unfold inQs2Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, _, _, _, h9 | ⟨h9a, h9b, h9c⟩⟩
          · omega
          · have haq_eq : aq = A - 2 * q := by dsimp only [aq]; omega
            exact hact (by rw [haq_eq, hbq_iff]; omega)
      · have hEq : L1 = L0 := by omega
        rw [hEq]
        unfold inQs2Lin
        refine ⟨le_refl _, by omega, ?_⟩
        constructor
        · intro h; omega
        · intro hin
          have h3 := hL1_3eq ⟨hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1⟩
          exact absurd (hdrop_iff.mpr ⟨hin.2.2.2.2.1, hin.2.2.2.2.2.1, h3⟩) hlt
    · simp only [h2qA, false_and, ↓reduceIte, Nat.sub_zero]
      by_cases hlt : L1 < L0
      · obtain ⟨hB2L, h3s, h3L1⟩ := hdrop_iff.mp hlt
        have hL0eq : L0 = L1 + 1 := by omega
        rw [hL0eq]
        by_cases hL1_le : L1 ≤ bq
        · have hstep :
              (if L1 ≤ bq then bq + 1 - L1 else 0) =
              (if L1 + 1 ≤ bq then bq + 1 - (L1 + 1) else 0) + 1 := by
            rw [ite_eq_left hL1_le]; split_ifs <;> omega
          rw [hstep]
          have hL1_bq := (hbq_iff L1).mp hL1_le
          have hmod3 : (2 * B + 2 - L - q) % 3 = 0 := by omega
          unfold inQs2Lin
          refine ⟨by omega, by omega, ⟨fun _ => ?_, fun _ => by omega⟩⟩
          exact ⟨by omega, by omega, by omega, hmod3, by omega, by omega, by omega, by omega,
            Or.inl (by omega)⟩
        · have hL0n : ¬ (L1 + 1 ≤ bq) := by omega
          rw [ite_eq_right hL1_le, ite_eq_right hL0n]
          unfold inQs2Lin
          refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
          exfalso
          rcases h with ⟨_, _, _, _, _, _, h7, h8, _⟩
          exact hL1_le ((hbq_iff L1).mpr ⟨by omega, by omega⟩)
      · have hEq : L1 = L0 := by omega
        rw [hEq]
        unfold inQs2Lin
        refine ⟨le_refl _, by omega, ?_⟩
        constructor
        · intro h; omega
        · intro hin
          have h3 := hL1_3eq ⟨hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hin.2.2.2.2.2.1⟩
          exact absurd (hdrop_iff.mpr ⟨hin.2.2.2.2.1, hin.2.2.2.2.2.1, h3⟩) hlt
  · have h2qA : ¬ (2 * q ≤ A) := by omega
    simp only [h2q, h2qA, false_and, ↓reduceIte, Nat.sub_zero]
    by_cases h2q1 : 2 * q ≤ B + 1
    · simp only [h2q1, hqs, and_self, ↓reduceIte]
      have hB1 : B + 1 - 2 * q = 0 := by omega
      have hLpos : 1 ≤ nextL 2 (s - q) 0 L := by
        by_contra h0
        have hle : nextL 2 (s - q) 0 L ≤ 0 := by omega
        have := (nextL_le_iff 2 (s - q) 0 L 0).mp hle
        omega
      rw [hB1, Nat.min_eq_right (Nat.zero_le _), ite_eq_right (by omega)]
      unfold inQs2Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩
    · simp only [h2q1, false_and, ↓reduceIte]
      unfold inQs2Lin
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => absurd h.2.1 h2q⟩⟩

private theorem bij_im1_mem (s A B L q : ℕ) (hAB : A ≤ B) (hq : inQs1Lin s A B L q) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    inVsetLin s A B L (q + sh) := by
  dsimp only [inQs1Lin, inVsetLin] at hq ⊢
  omega

private theorem bij_im2_mem (s A B L q : ℕ) (hq : inQs2Lin s A B L q) :
    inVsetLin s A B L ((2 * B + 2 - L - q) / 3) := by
  dsimp only [inQs2Lin, inVsetLin] at hq ⊢
  omega

private theorem bij_disjoint (s A B L q1 q2 : ℕ)
    (hq1 : inQs1Lin s A B L q1) (hq2 : inQs2Lin s A B L q2) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    q1 + sh ≠ (2 * B + 2 - L - q2) / 3 := by
  dsimp only [inQs1Lin, inQs2Lin] at hq1 hq2 ⊢
  omega

private theorem bij_surj_q1 (s A B L v0 : ℕ) (hAB : A ≤ B) (hL : 1 ≤ L) (hv : inVsetLin s A B L v0)
    (hnot2 : ¬ (2 * B + 2 - L - 3 * v0 ≤ s ∧
      2 * (2 * B + 2 - L - 3 * v0) ≤ B ∧
      inQs2Lin s A B L (2 * B + 2 - L - 3 * v0))) :
    let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
    let sh := lo - (B + 1 - s)
    sh ≤ v0 ∧ inQs1Lin s A B L (v0 - sh) := by
  dsimp only [inVsetLin, inQs2Lin, inQs1Lin] at hv hnot2 ⊢
  set q2 := 2 * B + 2 - L - 3 * v0
  have hauto : L + q2 ≤ 2 * B + 2 ∧ (2 * B + 2 - L - q2) % 3 = 0 ∧
      B < 2 * L + 2 * q2 ∧ L + B + q2 + 1 ≤ 3 * s := by
    dsimp only [q2]; omega
  have hfail : ¬ (q2 ≤ s ∧ 2 * q2 ≤ B ∧ 2 * L + 5 * q2 ≤ 3 * s + B + 1 ∧
      2 * L + 8 * q2 ≤ 4 * B + 4 ∧
      (A < 2 * q2 ∨ (A + 1 ≤ s + q2 ∧ 2 * L + 3 * A + 2 ≤ 3 * s + B + q2 ∧
        2 * L + 2 * q2 + 3 * A ≤ 4 * B + 1))) := by
    intro h
    exact hnot2 ⟨h.1, h.2.1, h.1, h.2.1, hauto.1, hauto.2.1, hauto.2.2.1, hauto.2.2.2,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsh_cases :
      let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
      let sh := lo - (B + 1 - s)
      (sh = 0 ∧ 2 * A + 2 + L ≤ 2 * (B + 1) + (B + 1 - s) ∧ 2 * A + 2 + L ≤ B + 1 + s + (B + 1 - s)) ∨
      (sh + (B + 1 - s) = 2 * A + 2 + L - 2 * (B + 1) ∧ 2 * (B + 1) + (B + 1 - s) ≤ 2 * A + 2 + L ∧ B + 1 ≤ s) ∨
      (sh + (B + 1 - s) = 2 * A + 2 + L - (B + 1 + s) ∧ B + 1 + s + (B + 1 - s) ≤ 2 * A + 2 + L ∧ s ≤ B + 1) := by
    omega
  rcases hsh_cases with ⟨hsh, h1, h2⟩ | ⟨hsh, h1, h2⟩ | ⟨hsh, h1, h2⟩
  · dsimp only [q2] at hfail; omega
  · dsimp only [q2] at hfail; omega
  · dsimp only [q2] at hfail; omega

/-- Exact `d = 2` `peelSlice` leading-set cardinality identity:
`(peelLeadSet2 s A (A + gap) L).card = peelRHS2 s A (A + gap) L`. -/
private theorem peelLeadSet2_card_eq_rhs (s A gap L : ℕ) :
    (peelLeadSet2 s A (A + gap) L).card = peelRHS2 s A (A + gap) L := by
  classical
  by_cases hL : L = 0
  · subst hL
    have hlead : peelLeadSet2 s A (A + gap) 0 = (peelT 2 s (A + gap) 0) \ (peelH 2 s A) := by
      ext v
      simp only [peelLeadSet2, Finset.mem_filter, Finset.mem_sdiff, mem_peelT, mem_peelH,
        vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
        zero_add, one_mul]
      have hval0 : v 0 + v 1 ≤ s → valClosedD2 s 0 (v 0) (v 1) = 2 * v 0 + v 1 := by
        intro hw; unfold valClosedD2; simp only [Nat.sub_zero]
        have h1 : 2 * v 0 + v 1 ≤ v 0 + v 1 + s := by omega
        have h2 : 2 * v 0 + v 1 ≤ (3 * v 0 + v 1 + s) / 2 := by omega
        have h3 : 2 * v 0 + v 1 ≤ 2 * v 0 + (v 0 + 2 * v 1) / 2 := by omega
        rw [min_eq_left (le_min h1 (le_min h2 h3))]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; rw [hval0 h1] at h3; exact ⟨⟨h1, h2, Nat.zero_le _⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; rw [hval0 h1]; exact ⟨⟨h1, h2, Nat.zero_le _⟩, by omega⟩
    have hsub : peelH 2 s A ⊆ peelT 2 s (A + gap) 0 := fun u hu => by
      rw [mem_peelH] at hu; rw [mem_peelT]; exact ⟨hu.1, by omega, Nat.zero_le _⟩
    have hcard := card_peelH_add_rhs_eq s A gap 0
    have hpd0 : peelDefect 2 s A gap 0 = 0 := by simp [peelDefect]
    rw [hpd0, add_zero] at hcard
    rw [hlead, Finset.card_sdiff_of_subset hsub]
    omega
  · have hL1 : 1 ≤ L := by omega
    induction gap with
    | zero =>
      rw [add_zero]
      have h0_l : (peelLeadSet2 s A A L).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hU := (mem_peelT.mp hv'.1).2.1
        simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at hU
        have hval : valClosedD2 s L (v 0) (v 1) ≤ 2 * v 0 + v 1 := min_le_left _ _
        omega
      have h0_r : peelRHS2 s A A L = 0 := by
        unfold peelRHS2
        refine Finset.sum_eq_zero fun q _ => ?_
        unfold tq2 hq2
        dsimp only
        split_ifs <;> omega
      rw [h0_l, h0_r]
    | succ gap ih =>
      set B := A + gap
      have hAB : A ≤ B := Nat.le_add_right A gap
      have hBsucc : A + (gap + 1) = B + 1 := by omega
      rw [hBsucc]
      let Vlayer : Finset (Fin 2 → ℕ) :=
        (peelLeadSet2 s A (B + 1) L).filter fun v => 2 * v 0 + v 1 = B + 1
      have hlead_split :
          (peelLeadSet2 s A (B + 1) L).card = (peelLeadSet2 s A B L).card + Vlayer.card := by
        have hsub : peelLeadSet2 s A B L ⊆ peelLeadSet2 s A (B + 1) L := by
          intro v hv
          simp only [peelLeadSet2, Finset.mem_filter, mem_peelT] at hv ⊢
          exact ⟨⟨hv.1.1, by omega, hv.1.2.2⟩, hv.2⟩
        have hsdiff : peelLeadSet2 s A (B + 1) L \ peelLeadSet2 s A B L = Vlayer := by
          ext v
          simp only [Vlayer, peelLeadSet2, Finset.mem_sdiff, Finset.mem_filter, mem_peelT,
            vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero]
          omega
        rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub; omega
      let Vset : Finset ℕ := (Finset.range (s + 1)).filter fun v0 => inVsetLin s A B L v0
      have hVcard : Vlayer.card = Vset.card := by
        refine Finset.card_bij (fun v _ => v 0) ?_ ?_ ?_
        · intro v hv
          have hv' := Finset.mem_filter.mp hv
          have hpl := Finset.mem_filter.mp hv'.1
          have hT := mem_peelT.mp hpl.1
          have hW : v 0 + v 1 ≤ s := by simpa [vecW, Fin.sum_univ_two] using hT.1
          have hU : 2 * v 0 + v 1 = B + 1 := hv'.2
          have hV : L ≤ v 0 + 2 * v 1 := by simpa [vecV, Fin.sum_univ_two] using hT.2.2
          have hval : A + 1 ≤ valClosedD2 s L (v 0) (v 1) := hpl.2
          unfold valClosedD2 at hval
          have hv1 : A + 1 ≤ v 0 + v 1 + s - L := (le_min_iff.mp (le_min_iff.mp hval).2).1
          have hv2 : A + 1 ≤ (3 * v 0 + v 1 + s - L) / 2 :=
            (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hval).2).2).1
          have hv3 : A + 1 ≤ 2 * v 0 + (v 0 + 2 * v 1 - L) / 2 :=
            (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hval).2).2).2
          have hd2 := Nat.mul_div_le (3 * v 0 + v 1 + s - L) 2
          have hd3 := Nat.mul_div_le (v 0 + 2 * v 1 - L) 2
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          unfold inVsetLin
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · intro v1 hv1 v2 hv2 h0
          have hU1 := (Finset.mem_filter.mp hv1).2
          have hU2 := (Finset.mem_filter.mp hv2).2
          funext i; fin_cases i
          · exact h0
          · change v1 1 = v2 1; omega
        · intro v0 hv0
          obtain ⟨_, hv0_in⟩ := Finset.mem_filter.mp hv0
          unfold inVsetLin at hv0_in
          refine ⟨![v0, B + 1 - 2 * v0], ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨mem_peelT.mpr ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
          · simp only [vecW, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
              Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]; omega
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            unfold valClosedD2
            exact le_min (by omega) (le_min (by omega) (le_min (by omega) (by omega)))
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
      let qs1 : Finset ℕ := (Finset.range (s + 1)).filter fun q => inQs1Lin s A B L q
      let qs2 : Finset ℕ := (Finset.range (s + 1)).filter fun q => inQs2Lin s A B L q
      have hrhs_split : peelRHS2 s A (B + 1) L = peelRHS2 s A B L + qs1.card + qs2.card := by
        unfold peelRHS2
        dsimp only [qs1, qs2]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqs : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        obtain ⟨h1a, h1b, h1c⟩ := d1_step_iff s A B L q hAB hqs
        obtain ⟨h2a, h2b, h2c⟩ := d2_step_iff s A B L q hAB hL1 hqs
        by_cases c1 : inQs1Lin s A B L q <;> by_cases c2 : inQs2Lin s A B L q <;>
          simp only [c1, c2, ↓reduceIte]
        · have := h1c.mpr c1; have := h2c.mpr c2; omega
        · have := h1c.mpr c1; have := mt h2c.mp c2; omega
        · have := mt h1c.mp c1; have := h2c.mpr c2; omega
        · have := mt h1c.mp c1; have := mt h2c.mp c2; omega
      let lo := max (B + 1 - s) (max (2 * A + 2 + L - 2 * (B + 1)) (2 * A + 2 + L - (B + 1 + s)))
      let sh := lo - (B + 1 - s)
      have hbij : (qs1.disjSum qs2).card = Vset.card := by
        refine Finset.card_bij
          (fun x _ => Sum.elim (fun q => q + sh) (fun q => (2 * B + 2 - L - q) / 3) x)
          ?_ ?_ ?_
        · intro x hx
          rcases x with q | q
          · have hq := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx)
            have hv := bij_im1_mem s A B L q hAB hq.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1), hv⟩
          · have hq := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)
            have hv := bij_im2_mem s A B L q hq.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1), hv⟩
        · intro x1 hx1 x2 hx2 heq
          rcases x1 with q1 | q1 <;> rcases x2 with q2 | q2
          · simp only [Sum.elim_inl] at heq; congr 1; omega
          · exfalso
            have h1 := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx2)).2
            exact bij_disjoint s A B L q1 q2 h1 h2 heq
          · exfalso
            have h1 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx2)).2
            exact bij_disjoint s A B L q2 q1 h2 h1 heq.symm
          · simp only [Sum.elim_inr] at heq
            have h1 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx1)).2
            have h2 := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx2)).2
            dsimp only [inQs2Lin] at h1 h2
            congr 1; omega
        · intro v0 hv0
          have hv := (Finset.mem_filter.mp hv0).2
          let q2 := 2 * B + 2 - L - 3 * v0
          by_cases h2 : q2 ≤ s ∧ 2 * q2 ≤ B ∧ inQs2Lin s A B L q2
          · refine ⟨Sum.inr q2, Finset.inr_mem_disjSum.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2.1), h2.2.2⟩), ?_⟩
            simp only [Sum.elim_inr]
            dsimp only [q2, inVsetLin] at hv ⊢; omega
          · obtain ⟨hsh_le, hq1⟩ := bij_surj_q1 s A B L v0 hAB hL1 hv h2
            refine ⟨Sum.inl (v0 - sh), Finset.inl_mem_disjSum.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq1.1), hq1⟩), ?_⟩
            simp only [Sum.elim_inl]; omega
      rw [Finset.card_disjSum] at hbij
      rw [hlead_split, ih, hVcard, ← hbij, hrhs_split]
      omega

/-- **Public Export for `ExactPeelRankD3` (`peelLeadSet2_card_add_peelH_eq`):**
For EVERY `s, A, gap, L : ℕ`:
`(peelH 2 s A).card + (peelLeadSet2 s A (A + gap) L).card = (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L`. -/
theorem peelLeadSet2_card_add_peelH_eq (s A gap L : ℕ) :
    (peelH 2 s A).card + (peelLeadSet2 s A (A + gap) L).card =
      (peelT 2 s (A + gap) L).card + peelDefect 2 s A gap L := by
  rw [peelLeadSet2_card_eq_rhs]
  exact card_peelH_add_rhs_eq s A gap L

/-- **Exact `d = 2` `peelSlice` Rank Upper Bound (`peelSlice_d2_rank_le`):**
Characteristic-free over EVERY field `K` (including `ZMod 2` and `KoalaBear`). -/
theorem peelSlice_d2_rank_le (K : Type*) [Field K] (s A gap L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s (A + gap) L)).rank ≤
      (peelH 2 s A).card - peelDefect 2 s A gap L := by
  have h1 := peelSlice_d2_rank_add_lead_le K s A (A + gap) L
  have h2 := peelLeadSet2_card_eq_rhs s A gap L
  have h3 := card_peelH_add_rhs_eq s A gap L
  omega

/-- **Exact `d = 2` `peelSlice` Rank Equality (`peelSlice_d2_rank_eq`):**
For EVERY `s, A, gap, L : ℕ` and EVERY field `K` of EVERY characteristic:
`rank_K((P^{⊗ 2})_{peelH, peelT}) = |peelH| - peelDefect 2 s A gap L`. -/
theorem peelSlice_d2_rank_eq (K : Type*) [Field K] (s A gap L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s (A + gap) L)).rank =
      (peelH 2 s A).card - peelDefect 2 s A gap L :=
  le_antisymm (peelSlice_d2_rank_le K s A gap L) (peelSlice_rank_ge 2 K s A gap L)

end

end ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2
