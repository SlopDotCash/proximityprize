/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Soundness of tilted loss, prefix, and disjoint saving bounds

Formalizes `hilbert-slices.md` (1)-(4):
- `lossFn_eq_card`: `lossFn a c B` counts omitted triples with `w < a`, `r ≤ c`, `2i+5j+8r > B`.
- `prefixFn_eq_sum`: `prefixFn a c B = ∑_{y < a} lossFn y c B`.
- `discardedFn_card_le`: `discardedFn t m T c y ≤ (badSet t m T c y).card` for `y < T`.
- `omittedSumFn_eq_sum` / `discardedSumFn_eq_sum`: interval sums match pointwise formulas.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertSlices
open Finset ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval
open ProximityGap.TiltedHilbertCounts

/-- Triples in `triplesCap t y c` violating at least one cut in `hilbert-slices.md` (1). -/
def badSet (t m T c y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triplesCap t y c).filter fun x =>
    T ≤ y + x.2.2 ∨
    4 * t < m + y + 3 * x.1 + 2 * x.2.1 + x.2.2 ∨
    T + c ≤ y + x.2.1 + 2 * x.2.2

/-- Unrestricted triples of exact weight `w` and sum `≤ d`. -/
def sliceEq (d w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (w + 1) ×ˢ range (w + 1) ×ˢ range (w + 1)).filter fun x =>
    x.1 + x.2.1 + x.2.2 ≤ d ∧ x.1 + 2 * x.2.1 + 3 * x.2.2 = w

theorem countFn_Fz_diff_eq_slice (d w : ℕ) :
    countFn Fz d (w + 1 : ℕ) - countFn Fz d w = ((sliceEq d w).card : ℤ) := by
  rw [countFn_Fz_eq_card, countFn_Fz_eq_card]
  have hpart : (triples d (w + 1)).card = (triples d w).card + (sliceEq d w).card := by
    rw [← card_filter_add_card_filter_not (s := triples d (w + 1))
          (p := fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 < w)]
    congr 1
    · congr 1; ext ⟨i, j, r⟩; simp only [triples, mem_filter, mem_product, mem_range]; omega
    · congr 1; ext ⟨i, j, r⟩
      simp only [triples, sliceEq, mem_filter, mem_product, mem_range]; omega
  rw [hpart]; push_cast; ring

theorem slice_tilt_eq (w : ℕ) (B : ℤ) (hw : B < 3 * (w : ℤ)) :
    ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) =
      (Fz (w + 1 : ℕ) - Fz w)
        - (Fz (B + 1 - 2 * w) - Fz (B - 2 - 2 * w))
        + (Fz (2 * B - 5 * w) - Fz (2 * B - 3 - 5 * w))
        - (Fz (3 * B - 2 - 8 * w) - Fz (3 * B - 3 - 8 * w)) := by
  let d : ℕ := (3 * (w : ℤ) - B - 1).toNat
  have hdz : (d : ℤ) = 3 * (w : ℤ) - B - 1 := Int.toNat_of_nonneg (by omega)
  rw [← countFn_Fz_diff_eq_slice d w,
      countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by omega : (0 : ℤ) ≤ (d : ℤ)),
      countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by omega : (0 : ℤ) ≤ (d : ℤ))]
  rw [show ((w + 1 : ℕ) : ℤ) - d - 1 = B + 1 - 2 * w by push_cast; linarith,
      show (w : ℤ) - d - 3 = B - 2 - 2 * w by linarith,
      show ((w + 1 : ℕ) : ℤ) - d - 2 = (w : ℤ) - d - 1 by push_cast; ring,
      show ((w + 1 : ℕ) : ℤ) - d - 3 = (w : ℤ) - d - 2 by push_cast; ring,
      show ((w + 1 : ℕ) : ℤ) - 2 * d - 3 = 2 * B - 5 * w by push_cast; linarith,
      show (w : ℤ) - 2 * d - 5 = 2 * B - 3 - 5 * w by linarith,
      show ((w + 1 : ℕ) : ℤ) - 2 * d - 4 = (w : ℤ) - 2 * d - 3 by push_cast; ring,
      show ((w + 1 : ℕ) : ℤ) - 2 * d - 5 = (w : ℤ) - 2 * d - 4 by push_cast; ring,
      show ((w + 1 : ℕ) : ℤ) - 3 * d - 6 = 3 * B - 2 - 8 * w by push_cast; linarith,
      show (w : ℤ) - 3 * d - 6 = 3 * B - 3 - 8 * w by linarith]
  ring

theorem rawLoss_eq_sum (b : ℕ) (B : ℤ) :
    rawLoss b B = ∑ w ∈ range b,
      if B < 3 * (w : ℤ) then ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) else 0 := by
  unfold rawLoss
  let lo : ℕ := if B < 0 then 0 else (B / 3 + 1).toNat
  have hlo_iff : ∀ w : ℕ, B < 3 * (w : ℤ) ↔ lo ≤ w := fun w => by
    dsimp only [lo]; split_ifs with hB
    · omega
    · have hq := Int.mul_ediv_add_emod B 3
      have hr := Int.emod_nonneg B (by decide : (3 : ℤ) ≠ 0)
      have hru := Int.emod_lt_of_pos B (by decide : (0 : ℤ) < 3)
      omega
  have hsplit : ∑ w ∈ range b,
      (if B < 3 * (w : ℤ) then ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) else 0) =
      ∑ w ∈ Ico lo b, ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) := by
    rw [← sum_filter_add_sum_filter_not (s := range b) (p := fun w => lo ≤ w)]
    have h0 : ∑ w ∈ (range b).filter (fun w => ¬lo ≤ w),
        (if B < 3 * (w : ℤ) then ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) else 0) = 0 :=
      sum_eq_zero fun w hw => by
        simp only [mem_filter] at hw; exact ite_eq_right (fun h => hw.2 ((hlo_iff w).mp h))
    rw [h0, add_zero]
    have hf : (range b).filter (fun w => lo ≤ w) = Ico lo b := by
      ext w; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hf]; exact sum_congr rfl fun w hw => by
      simp only [mem_Ico] at hw; exact ite_eq_left ((hlo_iff w).mpr hw.1)
  rw [hsplit]
  change (if b ≤ lo then 0 else _) = _
  by_cases hbl : b ≤ lo
  · simp [hbl]
  · rw [ite_eq_right hbl]
    have heq : ∑ w ∈ Ico lo b, ((sliceEq ((3 * (w : ℤ) - B - 1).toNat) w).card : ℤ) =
        ∑ w ∈ Ico lo b, ((Fz (w + 1 : ℕ) - Fz w)
          - (Fz (B + 1 - 2 * w) - Fz (B - 2 - 2 * w))
          + (Fz (2 * B - 5 * w) - Fz (2 * B - 3 - 5 * w))
          - (Fz (3 * B - 2 - 8 * w) - Fz (3 * B - 3 - 8 * w))) :=
      sum_congr rfl fun w hw => by
        simp only [mem_Ico] at hw; exact slice_tilt_eq w B ((hlo_iff w).mpr hw.1)
    rw [heq]
    have htele : ∑ w ∈ Ico lo b, (Fz ((w + 1 : ℕ) : ℤ) - Fz (w : ℤ)) = Fz b - Fz lo := by
      clear heq hsplit
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = lo
        · subst hk; simp [Nat.Ico_succ_singleton]
        · rw [sum_Ico_succ_top (by omega : lo ≤ k), ih (by omega)]; ring
    simp only [sum_sub_distrib, sum_add_distrib, htele]
    rw [dprogF_eq_sum 2 (B + 1) lo b (by decide), dprogF_eq_sum 2 (B - 2) lo b (by decide),
        dprogF_eq_sum 5 (2 * B) lo b (by decide), dprogF_eq_sum 5 (2 * B - 3) lo b (by decide),
        dprogF_eq_sum 8 (3 * B - 2) lo b (by decide), dprogF_eq_sum 8 (3 * B - 3) lo b (by decide)]
    simp only [Nat.cast_ofNat]
    rfl

theorem lossFn_eq_card (a c : ℕ) (B : ℤ) :
    lossFn a c B = (((range a ×ˢ range a ×ˢ range a).filter fun x =>
      x.1 + 2 * x.2.1 + 3 * x.2.2 < a ∧ x.2.2 ≤ c ∧
      B < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2).card : ℤ) := by
  let U := (range a ×ˢ range a ×ˢ range a).filter fun x =>
    x.1 + 2 * x.2.1 + 3 * x.2.2 < a ∧ B < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2
  have hraw : ∀ (a' : ℕ) (B' : ℤ),
      rawLoss a' B' = (((range a' ×ˢ range a' ×ˢ range a').filter fun x =>
        x.1 + 2 * x.2.1 + 3 * x.2.2 < a' ∧
          B' < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2).card : ℤ) := by
    intro a' B'; rw [rawLoss_eq_sum]
    let S' := (range a' ×ˢ range a' ×ˢ range a').filter fun x =>
      x.1 + 2 * x.2.1 + 3 * x.2.2 < a' ∧ B' < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2
    have hfib : S'.card = ∑ w ∈ range a',
        (S'.filter fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 = w).card := by
      rw [← card_biUnion]
      · congr 1; ext x; simp only [mem_biUnion, mem_range, mem_filter, S']; constructor
        · intro hx; exact ⟨_, hx.2.1, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro w1 _ w2 _ hne; exact Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]; push_cast; refine sum_congr rfl fun w hw => ?_
    simp only [mem_range] at hw; split_ifs with hlt
    · congr 1; congr 1; ext ⟨i, j, r⟩
      simp only [S', sliceEq, mem_filter, mem_product, mem_range]
      exact ⟨fun ⟨⟨hi, hj, hr⟩, hsum, heq⟩ =>
          ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, heq⟩,
        fun ⟨⟨⟨hi, hj, hr⟩, h1, h2⟩, heq⟩ =>
          ⟨⟨by omega, by omega, by omega⟩, by omega, heq⟩⟩
    · have he : S'.filter (fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 = w) = ∅ := by
        ext ⟨i, j, r⟩; simp only [S', mem_filter, mem_product, mem_range, notMem_empty, iff_false]
        omega
      simp [he]
  have hpart : U.card =
      (U.filter fun x => x.2.2 ≤ c).card + (U.filter fun x => c < x.2.2).card := by
    rw [← card_filter_add_card_filter_not (s := U) (p := fun x => x.2.2 ≤ c)]
    congr 1; apply congrArg Finset.card; ext x; simp only [mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hcap : U.filter (fun x => x.2.2 ≤ c) =
      (range a ×ˢ range a ×ˢ range a).filter fun x =>
        x.1 + 2 * x.2.1 + 3 * x.2.2 < a ∧ x.2.2 ≤ c ∧
        B < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2 := by
    ext x; simp only [U, mem_filter]; tauto
  have hbig : (U.filter fun x => c < x.2.2).card =
      if 3 * (c + 1) < a then
        ((range (a - 3 * (c + 1)) ×ˢ range (a - 3 * (c + 1)) ×ˢ range (a - 3 * (c + 1))).filter
          fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 < a - 3 * (c + 1) ∧
            B - 8 * (c + 1 : ℤ) < 2 * (x.1 : ℤ) + 5 * x.2.1 + 8 * x.2.2).card
      else 0 := by
    split_ifs with ha
    · refine card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - (c + 1))) ?_ ?_ ?_
      · rintro ⟨i, j, r⟩ hx; simp only [U, mem_filter, mem_product, mem_range] at hx ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
        simp only [U, mem_filter] at h1 h2; simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, hr⟩
        rcases h1 with ⟨_, hp1⟩; rcases h2 with ⟨_, hp2⟩
        change c < r1 at hp1; change c < r2 at hp2; change r1 - (c + 1) = r2 - (c + 1) at hr
        exact Prod.ext rfl (Prod.ext rfl (show r1 = r2 by omega))
      · rintro ⟨i, j, r⟩ hx; simp only [U, mem_filter, mem_product, mem_range] at hx ⊢
        refine ⟨(i, j, r + (c + 1)), ?_, by simp⟩
        dsimp only
        exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩
    · have he : U.filter (fun x => c < x.2.2) = ∅ := by
        ext ⟨i, j, r⟩; simp only [U, mem_filter, mem_product, mem_range, notMem_empty, iff_false]
        omega
      simp [he]
  unfold lossFn; rw [hraw a B, hpart, hcap, hbig]
  split_ifs with ha
  · rw [hraw (a - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ))]; push_cast; ring
  · push_cast; ring

theorem rawPrefix_eq_sum (b : ℕ) (B : ℤ) :
    rawPrefix b B = ∑ y ∈ range b, rawLoss y B := by
  let lo : ℕ := if B < 0 then 0 else (B / 3 + 1).toNat
  have hsum : ∑ y ∈ range b, rawLoss y B = ∑ y ∈ Ico (lo + 1) b, rawLoss y B := by
    rw [← sum_filter_add_sum_filter_not (s := range b) (p := fun y => lo + 1 ≤ y)]
    have h0 : ∑ y ∈ (range b).filter (fun y => ¬lo + 1 ≤ y), rawLoss y B = 0 :=
      sum_eq_zero fun y hy => by
        simp only [mem_filter] at hy; unfold rawLoss; dsimp only
        exact ite_eq_left (by omega)
    rw [h0, add_zero]; congr 1; ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hsum]; unfold rawPrefix
  change (if b ≤ lo + 1 then 0 else _) = _
  by_cases h : b ≤ lo + 1
  · simp [h]
  · rw [ite_eq_right h]
    have hswap : ∀ (s : ℕ) (off : ℤ), 0 < s →
        ∑ y ∈ Ico (lo + 1) b, dprogF s off lo y = dwprogF s off lo (b - 1) := fun s off hs => by
      have h1 : ∀ y ∈ Ico (lo + 1) b, dprogF s off lo y =
          ∑ w ∈ Ico lo y, Fz (off - (s : ℤ) * w) := fun y _ => dprogF_eq_sum s off lo y hs
      rw [sum_congr rfl h1, dwprogF_eq_sum s off lo (b - 1) hs]
      have hpair : ∑ y ∈ Ico (lo + 1) b, ∑ w ∈ Ico lo y, Fz (off - (s : ℤ) * w) =
          ∑ w ∈ Ico lo (b - 1), ∑ _y ∈ Ico (w + 1) b, Fz (off - (s : ℤ) * w) := by
        rw [sum_sigma', sum_sigma']
        refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
        · rintro ⟨y, w⟩ hp; simp only [mem_sigma, mem_Ico] at hp ⊢; omega
        · rintro ⟨y1, w1⟩ _ ⟨y2, w2⟩ _ he; cases he; rfl
        · rintro ⟨w, y⟩ hp; simp only [mem_sigma, mem_Ico] at hp
          rcases hp with ⟨⟨hw1, hw2⟩, ⟨hy1, hy2⟩⟩
          exact ⟨⟨y, w⟩, mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
            mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, rfl⟩
      rw [hpair]; refine sum_congr rfl fun w hw => ?_
      simp only [mem_Ico] at hw; rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; congr 1; congr 1; omega
    have hbase : ∑ y ∈ Ico (lo + 1) b, (Fz y - Fz lo) =
        (Pz b - Pz (lo + 1 : ℕ)) - ((b - 1 - lo : ℕ) : ℤ) * Fz lo := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hP : ∑ y ∈ Ico (lo + 1) b, Fz y = Pz b - Pz (lo + 1 : ℕ) := by
        rw [Pz_nat, Pz_nat, P_eq_sum, P_eq_sum]
        rw [sum_congr rfl fun y _ => Fz_nat y]
        have : ∑ y ∈ range b, F y = ∑ y ∈ range (lo + 1), F y + ∑ y ∈ Ico (lo + 1) b, F y := by
          rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_range, mem_Ico] at h1 h2; omega)]
          congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
        push_cast at this ⊢; linarith
      rw [hP, show b - (lo + 1) = b - 1 - lo by omega]
    have hraw_eq : ∑ y ∈ Ico (lo + 1) b, rawLoss y B =
        ∑ y ∈ Ico (lo + 1) b, ((Fz y - Fz lo)
          - (dprogF 2 (B + 1) lo y - dprogF 2 (B - 2) lo y)
          + (dprogF 5 (2 * B) lo y - dprogF 5 (2 * B - 3) lo y)
          - (dprogF 8 (3 * B - 2) lo y - dprogF 8 (3 * B - 3) lo y)) :=
      sum_congr rfl fun y hy => by
        simp only [mem_Ico] at hy; unfold rawLoss; dsimp only
        exact ite_eq_right (by omega)
    rw [hraw_eq]
    simp only [sum_sub_distrib, sum_add_distrib, hbase]
    rw [hswap 2 (B + 1) (by decide), hswap 2 (B - 2) (by decide),
        hswap 5 (2 * B) (by decide), hswap 5 (2 * B - 3) (by decide),
        hswap 8 (3 * B - 2) (by decide), hswap 8 (3 * B - 3) (by decide)]

theorem prefixFn_eq_sum (b c : ℕ) (B : ℤ) :
    prefixFn b c B = ∑ y ∈ range b, lossFn y c B := by
  unfold prefixFn
  have h1 : ∑ y ∈ range b, lossFn y c B = ∑ y ∈ range b, rawLoss y B -
      ∑ y ∈ range b, (if 3 * (c + 1) < y then rawLoss (y - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ))
        else 0) := by rw [← sum_sub_distrib]; rfl
  rw [h1, rawPrefix_eq_sum b B]; congr 1
  split_ifs with hb
  · rw [rawPrefix_eq_sum]
    have hflt : ∑ y ∈ range b,
        (if 3 * (c + 1) < y then rawLoss (y - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) =
        ∑ y ∈ Ico (3 * (c + 1) + 1) b, rawLoss (y - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) := by
      rw [← sum_filter_add_sum_filter_not (s := range b) (p := fun y => 3 * (c + 1) < y)]
      have h0 : ∑ y ∈ (range b).filter (fun y => ¬3 * (c + 1) < y),
          (if 3 * (c + 1) < y then rawLoss (y - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) = 0 :=
        sum_eq_zero fun y hy => by simp only [mem_filter] at hy; exact ite_eq_right hy.2
      rw [h0, add_zero]
      have hf : (range b).filter (fun y => 3 * (c + 1) < y) = Ico (3 * (c + 1) + 1) b := by
        ext y; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [hf]; exact sum_congr rfl fun y hy => by
        simp only [mem_Ico] at hy; exact ite_eq_left (by omega)
    rw [hflt]
    have hsh : ∑ y ∈ Ico (3 * (c + 1) + 1) b, rawLoss (y - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) =
        ∑ u ∈ Ico 1 (b - 3 * (c + 1)), rawLoss u (B - 8 * (c + 1 : ℤ)) := by
      refine sum_bij (fun y _ => y - 3 * (c + 1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro y hy; simp only [mem_Ico] at hy ⊢; omega
      · intro y1 h1 y2 h2 he; simp only [mem_Ico] at h1 h2; omega
      · intro u hu; simp only [mem_Ico] at hu ⊢; exact ⟨u + 3 * (c + 1), by omega, by omega⟩
    rw [hsh]
    have hzero : rawLoss 0 (B - 8 * (c + 1 : ℤ)) = 0 := by unfold rawLoss; simp
    have hsp : ∑ u ∈ range (b - 3 * (c + 1)), rawLoss u (B - 8 * (c + 1 : ℤ)) =
        rawLoss 0 (B - 8 * (c + 1 : ℤ)) +
        ∑ u ∈ Ico 1 (b - 3 * (c + 1)), rawLoss u (B - 8 * (c + 1 : ℤ)) := by
      conv_lhs => rw [show b - 3 * (c + 1) = (b - 3 * (c + 1) - 1) + 1 by omega, sum_range_succ']
      rw [add_comm]; congr 1
      refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
      · intro k1 _ k2 _ he; omega
      · intro u hu; simp only [mem_Ico, mem_range] at hu ⊢; exact ⟨u - 1, by omega, by omega⟩
    rw [hsp, hzero, zero_add]
  · exact (sum_eq_zero fun y hy => by
      simp only [mem_range] at hy; exact ite_eq_right (by omega)).symm

/-- **Soundness of the three disjoint savings (`hilbert-slices.md` (1)-(2)):**
`discardedFn t m T c y ≤ (badSet t m T c y).card` for every `y < T`. -/
theorem discardedFn_card_le (t m T c y : ℕ) (hyT : y < T) :
    discardedFn t m T c y ≤ ((badSet t m T c y).card : ℤ) := by
  let z : ℤ := (T : ℤ) - y
  let zn : ℕ := T - y
  have hzn : (zn : ℤ) = z := by omega
  let qn : ℕ := min (zn - 1) c
  have hqz : (qn : ℤ) = min (z - 1) c := by omega
  let S1 := (triplesCap t y c).filter fun x => T ≤ y + x.2.2
  let S2 := (triplesCap t y c).filter fun x =>
    y + x.2.2 < T ∧ 4 * t < m + y + 3 * x.1 + 2 * x.2.1 + x.2.2
  let S3 := (triplesCap t y c).filter fun x =>
    y + x.2.2 < T ∧ T + c ≤ y + x.2.1 + 2 * x.2.2
  have hS1_card :
      (if z ≤ c then
        (if z ≤ t then countFn Fz (t - z) (y - 3 * z) else 0)
        - (if c < t then countFn Fz (t - c - 1) (y - 3 * (c + 1)) else 0)
      else 0) = (S1.card : ℤ) := by
    by_cases hzc : z ≤ c
    · rw [ite_eq_left hzc]
      by_cases hzt : z ≤ (t : ℤ)
      · rw [ite_eq_left hzt]
        have hS1_eq : (S1.card : ℤ) =
            ((triples (t - zn) (y - 3 * zn)).card : ℤ) -
            (if c < t then ((triples (t - c - 1) (y - 3 * (c + 1))).card : ℤ) else 0) := by
          by_cases h3z : y ≤ 3 * zn
          · have he : S1 = ∅ := by
              ext ⟨i, j, r⟩; simp only [S1, triplesCap, triples, mem_filter, mem_product,
                mem_range, notMem_empty, iff_false]; omega
            rw [he, show y - 3 * zn = 0 by omega]; simp only [card_empty, Nat.cast_zero, triples,
              range_zero, empty_product, filter_empty]
            split_ifs with hct
            · rw [show y - 3 * (c + 1) = 0 by omega]; simp
            · simp
          · have hS1_bij : S1.card = (triplesCap (t - zn) (y - 3 * zn) (c - zn)).card := by
              refine card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - zn)) ?_ ?_ ?_
              · rintro ⟨i, j, r⟩ hx
                simp only [S1, triplesCap, triples, mem_filter, mem_product, mem_range] at hx ⊢
                omega
              · rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
                simp only [S1, triplesCap, triples, mem_filter] at h1 h2
                simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, hr⟩
                rcases h1 with ⟨_, h1r⟩; rcases h2 with ⟨_, h2r⟩
                change T ≤ y + r1 at h1r; change T ≤ y + r2 at h2r
                change r1 - zn = r2 - zn at hr
                exact Prod.ext rfl (Prod.ext rfl (show r1 = r2 by omega))
              · rintro ⟨i, j, r⟩ hx
                simp only [triplesCap, triples, mem_filter, mem_product, mem_range] at hx
                exact ⟨(i, j, r + zn),
                  by simp only [S1, triplesCap, triples, mem_filter, mem_product, mem_range]; omega,
                  by simp⟩
            rw [hS1_bij, ← cappedFn_Fz_eq_card]; unfold cappedFn
            have hzn_t : zn ≤ t := by omega
            have hzn_c : zn ≤ c := by omega
            have hsub_t : ((t - zn : ℕ) : ℤ) - (c - zn : ℕ) - 1 = (t : ℤ) - c - 1 := by omega
            have hsub_y : ((y - 3 * zn : ℕ) : ℤ) - 3 * ((c - zn : ℕ) + 1) =
                (y : ℤ) - 3 * (c + 1) := by omega
            rw [countFn_Fz_eq_card]
            by_cases hct : c < t
            · rw [ite_eq_left hct]
              by_cases h3c : y ≤ 3 * (c + 1)
              · rw [ite_eq_left (Or.inr (by omega) :
                  ((t - zn : ℕ) : ℤ) ≤ (c - zn : ℕ) ∨
                    ((y - 3 * zn : ℕ) : ℤ) ≤ 3 * ((c - zn : ℕ) + 1))]
                have h0 : triples (t - c - 1) (y - 3 * (c + 1)) = ∅ := by
                  rw [show y - 3 * (c + 1) = 0 by omega]; simp [triples]
                rw [h0]; simp
              · rw [ite_eq_right (by omega : ¬(((t - zn : ℕ) : ℤ) ≤ (c - zn : ℕ) ∨
                  ((y - 3 * zn : ℕ) : ℤ) ≤ 3 * ((c - zn : ℕ) + 1)))]
                rw [hsub_t, hsub_y,
                    show (t : ℤ) - c - 1 = ((t - c - 1 : ℕ) : ℤ) by omega,
                    show (y : ℤ) - 3 * (c + 1) = ((y - 3 * (c + 1) : ℕ) : ℤ) by omega,
                    countFn_Fz_eq_card]
            · rw [ite_eq_right hct, ite_eq_left (Or.inl (by omega) :
                ((t - zn : ℕ) : ℤ) ≤ (c - zn : ℕ) ∨
                  ((y - 3 * zn : ℕ) : ℤ) ≤ 3 * ((c - zn : ℕ) + 1))]; simp
        rw [hS1_eq]
        by_cases h3z : y ≤ 3 * zn
        · rw [show countFn Fz ((t : ℤ) - z) ((y : ℤ) - 3 * z) = 0 by
                unfold countFn; rw [ite_eq_left (by omega)],
              show y - 3 * zn = 0 by omega]
          simp only [triples, range_zero, empty_product, filter_empty, card_empty, Nat.cast_zero]
          split_ifs with hct
          · rw [show countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) = 0 by
                  unfold countFn; rw [ite_eq_left (by omega)],
                show y - 3 * (c + 1) = 0 by omega]; simp
          · simp
        · rw [show (t : ℤ) - z = ((t - zn : ℕ) : ℤ) by omega,
              show (y : ℤ) - 3 * z = ((y - 3 * zn : ℕ) : ℤ) by omega, countFn_Fz_eq_card]
          split_ifs with hct
          · by_cases h3c : y ≤ 3 * (c + 1)
            · rw [show countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) = 0 by
                    unfold countFn; rw [ite_eq_left (by omega)],
                  show y - 3 * (c + 1) = 0 by omega]; simp [triples]
            · rw [show (t : ℤ) - c - 1 = ((t - c - 1 : ℕ) : ℤ) by omega,
                  show (y : ℤ) - 3 * (c + 1) = ((y - 3 * (c + 1) : ℕ) : ℤ) by omega,
                  countFn_Fz_eq_card]
          · simp
      · rw [ite_eq_right hzt, ite_eq_right (by omega : ¬(c < t))]
        have he : S1 = ∅ := by
          ext ⟨i, j, r⟩; simp only [S1, triplesCap, triples, mem_filter, mem_product,
            mem_range, notMem_empty, iff_false]; omega
        simp [he]
    · rw [ite_eq_right hzc]
      have he : S1 = ∅ := by
        ext ⟨i, j, r⟩; simp only [S1, triplesCap, triples, mem_filter, mem_product,
          mem_range, notMem_empty, iff_false]; omega
      simp [he]
  have hGcap : ∀ (U : ℤ),
      Gz U - Gz (U - 8 * ((qn : ℤ) + 1)) =
        (((range U.toNat ×ˢ range U.toNat ×ˢ range U.toNat).filter fun x =>
          (3 * x.1 + 4 * x.2.1 + 8 * x.2.2 : ℤ) < U ∧ x.2.2 ≤ qn).card : ℤ) := fun U => by
    by_cases hU : U ≤ 0
    · rw [Gz_nonpos hU, Gz_nonpos (by omega), sub_self, show U.toNat = 0 by omega]; simp
    · let Un := U.toNat
      have hUn : (Un : ℤ) = U := Int.toNat_of_nonneg (by omega)
      let A := (range Un ×ˢ range Un ×ˢ range Un).filter fun x =>
        3 * x.1 + 4 * x.2.1 + 8 * x.2.2 < Un
      have hA : (A.card : ℤ) = Gz U := by rw [← hUn, Gz_nat, G_eq_card]
      have hpart : A.card = (A.filter fun x => x.2.2 ≤ qn).card +
          (A.filter fun x => qn < x.2.2).card := by
        rw [← card_filter_add_card_filter_not (s := A) (p := fun x => x.2.2 ≤ qn)]
        congr 1; apply congrArg Finset.card; ext x; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      have hbig : ((A.filter fun x => qn < x.2.2).card : ℤ) = Gz (U - 8 * ((qn : ℤ) + 1)) := by
        by_cases hs : U - 8 * ((qn : ℤ) + 1) ≤ 0
        · rw [Gz_nonpos hs]
          have he : A.filter (fun x => qn < x.2.2) = ∅ := by
            ext ⟨l, j, r⟩; simp only [A, mem_filter, mem_product, mem_range,
              notMem_empty, iff_false]; omega
          simp [he]
        · let V := Un - 8 * (qn + 1)
          rw [show U - 8 * ((qn : ℤ) + 1) = (V : ℤ) by omega, Gz_nat, G_eq_card]
          exact_mod_cast (card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - (qn + 1)))
            (by rintro ⟨l, j, r⟩ hx; simp only [A, mem_filter, mem_product, mem_range] at hx ⊢
                exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩)
            (by rintro ⟨l1, j1, r1⟩ h1 ⟨l2, j2, r2⟩ h2 he
                simp only [A, mem_filter] at h1 h2; simp only [Prod.mk.injEq] at he
                rcases he with ⟨rfl, rfl, hr⟩
                rcases h1 with ⟨_, hp1⟩; rcases h2 with ⟨_, hp2⟩
                change qn < r1 at hp1; change qn < r2 at hp2
                change r1 - (qn + 1) = r2 - (qn + 1) at hr
                exact Prod.ext rfl (Prod.ext rfl (show r1 = r2 by omega)))
            (by rintro ⟨l, j, r⟩ hx; simp only [mem_filter, mem_product, mem_range] at hx ⊢
                exact ⟨(l, j, r + (qn + 1)),
                  by simp only [A, mem_filter, mem_product, mem_range]
                     exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩, by simp⟩))
      have hfilt : A.filter (fun x => x.2.2 ≤ qn) =
          (range Un ×ˢ range Un ×ˢ range Un).filter fun x =>
            (3 * x.1 + 4 * x.2.1 + 8 * x.2.2 : ℤ) < U ∧ x.2.2 ≤ qn := by
        ext ⟨l, j, r⟩; simp only [A, mem_filter, mem_product, mem_range]; omega
      rw [← hA, hpart, hfilt]; push_cast; linarith [hbig]
  have hHcap : ∀ (V : ℤ),
      Hz V - Hz (V - 2 * ((qn : ℤ) + 1)) =
        (((range V.toNat ×ˢ range V.toNat ×ˢ range V.toNat).filter fun x =>
          (x.1 + x.2.1 + 2 * x.2.2 : ℤ) < V ∧ x.2.2 ≤ qn).card : ℤ) := fun V => by
    by_cases hV : V ≤ 0
    · rw [Hz_nonpos hV, Hz_nonpos (by omega), sub_self, show V.toNat = 0 by omega]; simp
    · let Vn := V.toNat
      have hVn : (Vn : ℤ) = V := Int.toNat_of_nonneg (by omega)
      let A := (range Vn ×ˢ range Vn ×ˢ range Vn).filter fun x =>
        x.1 + x.2.1 + 2 * x.2.2 < Vn
      have hA : (A.card : ℤ) = Hz V := by rw [← hVn, Hz_nat, H_eq_card]
      have hpart : A.card = (A.filter fun x => x.2.2 ≤ qn).card +
          (A.filter fun x => qn < x.2.2).card := by
        rw [← card_filter_add_card_filter_not (s := A) (p := fun x => x.2.2 ≤ qn)]
        congr 1; apply congrArg Finset.card; ext x; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      have hbig : ((A.filter fun x => qn < x.2.2).card : ℤ) = Hz (V - 2 * ((qn : ℤ) + 1)) := by
        by_cases hs : V - 2 * ((qn : ℤ) + 1) ≤ 0
        · rw [Hz_nonpos hs]
          have he : A.filter (fun x => qn < x.2.2) = ∅ := by
            ext ⟨l, j, r⟩; simp only [A, mem_filter, mem_product, mem_range,
              notMem_empty, iff_false]; omega
          simp [he]
        · let W := Vn - 2 * (qn + 1)
          rw [show V - 2 * ((qn : ℤ) + 1) = (W : ℤ) by omega, Hz_nat, H_eq_card]
          exact_mod_cast (card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - (qn + 1)))
            (by rintro ⟨l, j, r⟩ hx; simp only [A, mem_filter, mem_product, mem_range] at hx ⊢
                exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩)
            (by rintro ⟨l1, j1, r1⟩ h1 ⟨l2, j2, r2⟩ h2 he
                simp only [A, mem_filter] at h1 h2; simp only [Prod.mk.injEq] at he
                rcases he with ⟨rfl, rfl, hr⟩
                rcases h1 with ⟨_, hp1⟩; rcases h2 with ⟨_, hp2⟩
                change qn < r1 at hp1; change qn < r2 at hp2
                change r1 - (qn + 1) = r2 - (qn + 1) at hr
                exact Prod.ext rfl (Prod.ext rfl (show r1 = r2 by omega)))
            (by rintro ⟨l, j, r⟩ hx; simp only [mem_filter, mem_product, mem_range] at hx ⊢
                exact ⟨(l, j, r + (qn + 1)),
                  by simp only [A, mem_filter, mem_product, mem_range]
                     exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩, by simp⟩))
      have hfilt : A.filter (fun x => x.2.2 ≤ qn) =
          (range Vn ×ˢ range Vn ×ˢ range Vn).filter fun x =>
            (x.1 + x.2.1 + 2 * x.2.2 : ℤ) < V ∧ x.2.2 ≤ qn := by
        ext ⟨l, j, r⟩; simp only [A, mem_filter, mem_product, mem_range]; omega
      rw [← hA, hpart, hfilt]; push_cast; linarith [hbig]
  let U : ℤ := min ((m : ℤ) + 4 * ((y : ℤ) - t) - 3) (2 * y)
  let v : ℤ := (y : ℤ) - t - 1
  have hS2_card :
      Gz U - Gz (U - 8 * min (z - 1) c - 8) - Hz v + Hz (v - 2 * min (z - 1) c - 2) ≤
        (S2.card : ℤ) := by
    rw [show U - 8 * min (z - 1) c - 8 = U - 8 * ((qn : ℤ) + 1) by linarith [hqz],
        show v - 2 * min (z - 1) c - 2 = v - 2 * ((qn : ℤ) + 1) by linarith [hqz],
        show Gz U - Gz (U - 8 * ((qn : ℤ) + 1)) - Hz v + Hz (v - 2 * ((qn : ℤ) + 1)) =
          (Gz U - Gz (U - 8 * ((qn : ℤ) + 1))) - (Hz v - Hz (v - 2 * ((qn : ℤ) + 1))) by ring,
        hGcap U, hHcap v]
    let AG := (range U.toNat ×ˢ range U.toNat ×ˢ range U.toNat).filter fun x =>
      (3 * x.1 + 4 * x.2.1 + 8 * x.2.2 : ℤ) < U ∧ x.2.2 ≤ qn
    let AH := (range v.toNat ×ˢ range v.toNat ×ˢ range v.toNat).filter fun x =>
      (x.1 + x.2.1 + 2 * x.2.2 : ℤ) < v ∧ x.2.2 ≤ qn
    have hsub : AG.card ≤ S2.card + AH.card := by
      let AG_bad := AG.filter fun x => (x.1 + x.2.1 + 2 * x.2.2 : ℤ) < v
      let AG_ok := AG.filter fun x => v ≤ (x.1 + x.2.1 + 2 * x.2.2 : ℤ)
      have hsp : AG.card = AG_ok.card + AG_bad.card := by
        rw [← card_filter_add_card_filter_not (s := AG)
              (p := fun x => v ≤ (x.1 + x.2.1 + 2 * x.2.2 : ℤ))]
        congr 1; apply congrArg Finset.card; ext x; simp only [AG_bad, mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      have hbad_le : AG_bad.card ≤ AH.card := card_le_card fun ⟨l, j, r⟩ hx => by
        simp only [AG_bad, AG, AH, mem_filter, mem_product, mem_range] at hx ⊢
        exact ⟨⟨by omega, by omega, by omega⟩, hx.2, hx.1.2.2⟩
      have hok_le : AG_ok.card ≤ S2.card := by
        refine card_le_card_of_injOn
          (fun x : ℕ × ℕ × ℕ => (y - 1 - x.1 - 2 * x.2.1 - 3 * x.2.2, x.2.1, x.2.2)) ?_ ?_
        · rintro ⟨l, j, r⟩ hx
          simp only [mem_coe, AG_ok, AG, S2, triplesCap, triples,
            mem_filter, mem_product, mem_range] at hx ⊢
          have hU1 : (3 * l + 4 * j + 8 * r : ℤ) < (m : ℤ) + 4 * ((y : ℤ) - t) - 3 :=
            lt_of_lt_of_le hx.1.2.1 (min_le_left _ _)
          have hU2 : (3 * l + 4 * j + 8 * r : ℤ) < 2 * y :=
            lt_of_lt_of_le hx.1.2.1 (min_le_right _ _)
          exact ⟨⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, by omega⟩, by omega,
            by omega⟩
        · rintro ⟨l1, j1, r1⟩ h1 ⟨l2, j2, r2⟩ h2 he
          simp only [mem_coe, AG_ok, AG, mem_filter] at h1 h2
          simp only [Prod.mk.injEq] at he; rcases he with ⟨hi, rfl, rfl⟩
          have h1y : l1 + 2 * j1 + 3 * r1 < y := by
            have := lt_of_lt_of_le h1.1.2.1 (min_le_right _ _); omega
          have h2y : l2 + 2 * j1 + 3 * r1 < y := by
            have := lt_of_lt_of_le h2.1.2.1 (min_le_right _ _); omega
          exact Prod.ext (by omega) (Prod.ext rfl rfl)
      omega
    have hsubZ : (AG.card : ℤ) ≤ (S2.card : ℤ) + (AH.card : ℤ) := by exact_mod_cast hsub
    change (AG.card : ℤ) - (AH.card : ℤ) ≤ (S2.card : ℤ); linarith
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp only [S1, S2, mem_filter] at h1 h2; omega
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun x h1 h3 => by
    simp only [S1, S3, mem_filter] at h1 h3; omega
  have hS12_sub : S1 ∪ S2 ⊆ badSet t m T c y := fun x hx => by
    simp only [mem_union, S1, S2, badSet, mem_filter] at hx ⊢
    rcases hx with ⟨ht, h1⟩ | ⟨ht, _, h2⟩
    · exact ⟨ht, Or.inl h1⟩
    · exact ⟨ht, Or.inr (Or.inl h2)⟩
  unfold discardedFn; dsimp only
  have hd0_le :
      (if z ≤ c then
        (if z ≤ t then countFn Fz (t - z) (y - 3 * z) else 0)
          + Gz U - Gz (U - 8 * z) - Hz v + Hz (v - 2 * z)
          - (if c < t then countFn Fz (t - c - 1) (y - 3 * (c + 1)) else 0)
      else
        Gz U - Gz (U - 8 * (c + 1)) - Hz v + Hz (v - 2 * (c + 1))) ≤
      (S1.card : ℤ) + (S2.card : ℤ) := by
    by_cases hzc : z ≤ c
    · have hm : min (z - 1) c = z - 1 := min_eq_left (by omega)
      rw [ite_eq_left hzc]
      have h1 := hS1_card; rw [ite_eq_left hzc] at h1
      have h2 := hS2_card; rw [hm] at h2
      rw [show U - 8 * (z - 1) - 8 = U - 8 * z by ring,
          show v - 2 * (z - 1) - 2 = v - 2 * z by ring] at h2
      linarith
    · have hm : min (z - 1) c = c := min_eq_right (by omega)
      rw [ite_eq_right hzc]
      have h1 := hS1_card; rw [ite_eq_right hzc] at h1
      have h2 := hS2_card; rw [hm] at h2
      rw [show U - 8 * (c : ℤ) - 8 = U - 8 * ((c : ℤ) + 1) by ring,
          show v - 2 * (c : ℤ) - 2 = v - 2 * ((c : ℤ) + 1) by ring] at h2
      linarith
  by_cases hcond :
      ((y : ℤ) ≤ (t : ℤ) + (c : ℤ) + 2 ∧
        8 * (y : ℤ) ≤ 4 * (t : ℤ) + 4 * (T : ℤ) + 4 * (c : ℤ) + 3 - (m : ℤ))
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hyt, h8y⟩
    let d : ℕ := T + c - y
    have hd_eq : (d : ℤ) = z + c := by omega
    have h2q : 2 * qn < d := by omega
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun ⟨i, j, r⟩ h2 h3 => by
      simp only [S2, S3, triplesCap, triples, mem_filter, mem_product, mem_range] at h2 h3; omega
    have hS123_sub : (S1 ∪ S2) ∪ S3 ⊆ badSet t m T c y := fun x hx => by
      simp only [mem_union, S1, S2, S3, badSet, mem_filter] at hx ⊢
      rcases hx with (⟨ht, h1⟩ | ⟨ht, _, h2⟩) | ⟨ht, _, h3⟩
      · exact ⟨ht, Or.inl h1⟩
      · exact ⟨ht, Or.inr (Or.inl h2)⟩
      · exact ⟨ht, Or.inr (Or.inr h3)⟩
    have hS3_card : Hz ((y : ℤ) - 2 * (z + c) + min (z - 1) c) - Hz ((y : ℤ) - 2 * (z + c) - 1) =
        (S3.card : ℤ) := by
      rw [show (y : ℤ) - 2 * (z + c) + min (z - 1) c = (y : ℤ) - 2 * d + qn by linarith,
          show (y : ℤ) - 2 * (z + c) - 1 = ((y : ℤ) - 2 * d + qn) - ((qn : ℤ) + 1) by linarith]
      by_cases hV : (y : ℤ) - 2 * d + qn ≤ 0
      · rw [Hz_nonpos hV, Hz_nonpos (by omega), sub_self]
        have he : S3 = ∅ := by
          ext ⟨i, j, r⟩; simp only [S3, triplesCap, triples, mem_filter, mem_product,
            mem_range, notMem_empty, iff_false]; omega
        simp [he]
      · let V : ℕ := (y + qn) - 2 * d
        have hVeq : (y : ℤ) - 2 * d + qn = (V : ℤ) := by omega
        have hHdiff : Hz V - Hz ((V : ℤ) - (qn + 1 : ℕ)) =
            (((range V ×ˢ range V ×ˢ range V).filter fun x =>
              x.1 + x.2.2 + 2 * x.2.1 < V ∧ x.2.2 ≤ qn).card : ℤ) := by
          let A := (range V ×ˢ range V ×ˢ range V).filter fun x => x.1 + x.2.2 + 2 * x.2.1 < V
          have hA : (A.card : ℤ) = Hz V := by
            rw [Hz_nat, H_eq_card]
            exact_mod_cast (card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.2, x.2.1))
              (by rintro ⟨i, j', r'⟩ hx; simp only [A, mem_filter, mem_product, mem_range] at hx ⊢
                  exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, hx.2⟩)
              (by rintro ⟨i1, j1, r1⟩ _ ⟨i2, j2, r2⟩ _ he
                  simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl, rfl⟩; rfl)
              (by rintro ⟨i, r', j'⟩ hx; simp only [A, mem_filter, mem_product, mem_range] at hx ⊢
                  exact ⟨(i, j', r'), ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, hx.2⟩, rfl⟩))
          have hpart : A.card = (A.filter fun x => x.2.2 ≤ qn).card +
              (A.filter fun x => qn < x.2.2).card := by
            rw [← card_filter_add_card_filter_not (s := A) (p := fun x => x.2.2 ≤ qn)]
            congr 1; apply congrArg Finset.card; ext x; simp only [mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          have hbig : ((A.filter fun x => qn < x.2.2).card : ℤ) = Hz ((V : ℤ) - (qn + 1 : ℕ)) := by
            by_cases hs : (V : ℤ) - (qn + 1 : ℕ) ≤ 0
            · rw [Hz_nonpos hs]
              have he : A.filter (fun x => qn < x.2.2) = ∅ := by
                ext ⟨i, j', r'⟩; simp only [A, mem_filter, mem_product, mem_range,
                  notMem_empty, iff_false]; omega
              simp [he]
            · let W := V - (qn + 1)
              rw [show (V : ℤ) - (qn + 1 : ℕ) = (W : ℤ) by omega, Hz_nat, H_eq_card]
              exact_mod_cast (card_bij
                (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.2 - (qn + 1), x.2.1))
                (by rintro ⟨i, j', r'⟩ hx; simp only [A, mem_filter, mem_product, mem_range] at hx ⊢
                    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩)
                (by rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
                    simp only [A, mem_filter] at h1 h2; simp only [Prod.mk.injEq] at he
                    rcases he with ⟨rfl, hr, rfl⟩
                    rcases h1 with ⟨_, hp1⟩; rcases h2 with ⟨_, hp2⟩
                    change qn < r1 at hp1; change qn < r2 at hp2
                    change r1 - (qn + 1) = r2 - (qn + 1) at hr
                    exact Prod.ext rfl (Prod.ext rfl (show r1 = r2 by omega)))
                (by rintro ⟨i, r', j'⟩ hx; simp only [mem_filter, mem_product, mem_range] at hx ⊢
                    exact ⟨(i, j', r' + (qn + 1)),
                      by simp only [A, mem_filter, mem_product, mem_range]
                         exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩, by simp⟩))
          have hfilt : A.filter (fun x => x.2.2 ≤ qn) =
              (range V ×ˢ range V ×ˢ range V).filter fun x =>
                x.1 + x.2.2 + 2 * x.2.1 < V ∧ x.2.2 ≤ qn := by
            ext ⟨i, j', r'⟩; simp only [A, mem_filter, mem_product, mem_range]; omega
          rw [← hA, hpart, hfilt]; push_cast at hbig ⊢; linarith [hbig]
        rw [hVeq, show (qn : ℤ) + 1 = ((qn + 1 : ℕ) : ℤ) by push_cast; rfl, hHdiff]
        exact_mod_cast (card_bij
          (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1 + d - 2 * (qn - x.2.2), qn - x.2.2))
          (by rintro ⟨i, j', r'⟩ hx
              simp only [S3, triplesCap, triples, mem_filter, mem_product, mem_range] at hx ⊢
              exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega, by omega⟩)
          (by rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
              simp only [mem_filter, mem_product, mem_range] at h1 h2
              simp only [Prod.mk.injEq] at he
              rcases he with ⟨rfl, hj, hr⟩
              change qn - r1 = qn - r2 at hr
              change j1 + d - 2 * (qn - r1) = j2 + d - 2 * (qn - r2) at hj
              have hr1 : r1 ≤ qn := h1.2.2
              have hr2 : r2 ≤ qn := h2.2.2
              have hre : r1 = r2 := by omega
              subst hre
              have h1s : 2 * (qn - r1) ≤ j1 + d := by have hA := h1.2.1; omega
              have h2s : 2 * (qn - r1) ≤ j2 + d := by have hA := h2.2.1; omega
              have hjd : j1 + d = j2 + d := by
                rw [← Nat.sub_add_cancel h1s, ← Nat.sub_add_cancel h2s, hj]
              exact Prod.ext rfl (Prod.ext (Nat.add_right_cancel hjd) rfl))
          (by rintro ⟨i, j, r⟩ hx
              simp only [S3, triplesCap, triples, mem_filter, mem_product, mem_range] at hx ⊢
              have hdn : d = T + c - y := rfl
              refine ⟨(i, j + 2 * r - d, qn - r), ?_, ?_⟩
              · dsimp only; repeat' first | refine And.intro ?_ ?_ | omega
              · exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))))
    have hcard_le : (S1.card : ℤ) + (S2.card : ℤ) + (S3.card : ℤ) ≤
        ((badSet t m T c y).card : ℤ) := by
      have hu : ((S1 ∪ S2) ∪ S3).card = S1.card + S2.card + S3.card := by
        rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
            card_union_of_disjoint hd12]
      exact_mod_cast hu ▸ card_le_card hS123_sub
    dsimp only [z, U, v] at hd0_le hS3_card ⊢
    have hct_eq : (if c < t then countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) else 0) =
        (if (c : ℤ) < t then countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) else 0) :=
      if_congr (by exact_mod_cast Iff.rfl) rfl rfl
    rw [hct_eq] at hd0_le
    split_ifs at hd0_le ⊢ <;> linarith [hd0_le, hS3_card, hcard_le]
  · rw [ite_eq_right hcond]
    have hcard_le : (S1.card : ℤ) + (S2.card : ℤ) ≤ ((badSet t m T c y).card : ℤ) := by
      have hu : (S1 ∪ S2).card = S1.card + S2.card := card_union_of_disjoint hd12
      exact_mod_cast hu ▸ card_le_card hS12_sub
    dsimp only [z, U, v] at hd0_le ⊢
    have hct_eq : (if c < t then countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) else 0) =
        (if (c : ℤ) < t then countFn Fz ((t : ℤ) - c - 1) ((y : ℤ) - 3 * (c + 1)) else 0) :=
      if_congr (by exact_mod_cast Iff.rfl) rfl rfl
    rw [hct_eq] at hd0_le
    split_ifs at hd0_le ⊢ <;> linarith [hd0_le, hcard_le]

/-- `Fz` is monotone nondecreasing over `ℤ`. -/
theorem Fz_mono {a b : ℤ} (h : a ≤ b) : Fz a ≤ Fz b := by
  by_cases ha : a ≤ 0
  · rw [Fz_nonpos ha]
    by_cases hb : b ≤ 0
    · rw [Fz_nonpos hb]
    · unfold Fz; rw [ite_eq_right hb]; exact Int.natCast_nonneg _
  · have hb : ¬(b ≤ 0) := by omega
    rw [show a = (a.toNat : ℤ) by omega, show b = (b.toNat : ℤ) by omega, Fz_nat, Fz_nat]
    rw [F_eq_card, F_eq_card]
    have hsub : ((range a.toNat ×ˢ range a.toNat ×ˢ range a.toNat).filter
        fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 < a.toNat) ⊆
      ((range b.toNat ×ˢ range b.toNat ×ˢ range b.toNat).filter
        fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 < b.toNat) := fun ⟨i, j, r⟩ hx => by
      simp only [mem_filter, mem_product, mem_range] at hx ⊢; omega
    exact_mod_cast card_le_card hsub

/-- Telescoping sum of `Fz (y + off)` over `Ico a hi` using `Pz`. -/
private theorem sum_Ico_Fz_eq_Pz (off : ℤ) (a hi : ℕ) (h : a ≤ hi) :
    ∑ y ∈ Ico a hi, Fz ((y : ℤ) + off) = Pz ((hi : ℤ) + off) - Pz ((a : ℤ) + off) := by
  induction hi with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hk : a ≤ k
    · rw [sum_Ico_succ_top hk, ih hk]
      have hs := Pz_sub_Pz (((k + 1 : ℕ) : ℤ) + off)
      rw [show ((k + 1 : ℕ) : ℤ) + off - 1 = (k : ℤ) + off by push_cast; ring] at hs
      linarith
    · have ha : a = k + 1 := by omega
      subst ha; simp

/-- Sound lower bound for `omittedSumFn` (`hilbert-slices.md` (1)) when `hi ≤ T`.
Note the `-5` in `Pz` yields a slightly smaller (sound) lower bound than `-6` via `Fz_mono`. -/
theorem omittedSumFn_le_sum (t m T : ℤ) (lo hi : ℕ) (hT : (hi : ℤ) ≤ T) :
    omittedSumFn t m T lo hi ≤
      ∑ y ∈ Ico lo hi,
        ((if T - y ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0)
          + Gz (min (m + 4 * (y - t) - 3) (2 * y))
          - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))
          - Hz (y - t - 1) + Hz (y - t - 1 - 2 * (T - y))) := by
  unfold omittedSumFn
  by_cases hle : hi ≤ lo
  · simp [hle]
  · rw [ite_eq_right hle]
    let a : ℕ := max lo (if T ≤ t then 0 else (T - t).toNat)
    let rawMid : ℤ := (4 * t + 3 - m) / 2 + 1
    let mid : ℕ := min hi (max lo (if rawMid ≤ 0 then 0 else rawMid.toNat))
    have hmid_lo : lo ≤ mid := le_min (by omega) (le_max_left _ _)
    have hmid_hi : mid ≤ hi := min_le_left _ _
    have ha_lo : lo ≤ a := le_max_left _ _
    have hfirst :
        (if hi ≤ a then 0
          else if (hi : ℤ) ≤ t + 1 then progF 4 (-3 * T) a hi
          else progF 4 (-3 * T) a hi
            - (progF 3 (-2 * T - t - 1) a hi + progF 3 (-2 * T - t - 2) a hi
              + progF 3 (-2 * T - t - 3) a hi)
            + (progF 2 (-T - 2 * t - 3) a hi + progF 2 (-T - 2 * t - 4) a hi
              + progF 2 (-T - 2 * t - 5) a hi)
            - (Pz ((hi : ℤ) - 3 * t - 5) - Pz ((a : ℤ) - 3 * t - 5))) ≤
        ∑ y ∈ Ico lo hi,
          if T - y ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0 := by
      have ha_iff : ∀ y : ℕ, lo ≤ y → (T - (y : ℤ) ≤ t ↔ a ≤ y) := fun y hy => by
        dsimp only [a]; split_ifs with hTt <;> omega
      have hsplit : ∑ y ∈ Ico lo hi,
          (if T - (y : ℤ) ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0) =
          ∑ y ∈ Ico a hi, countFn Fz (t - (T - y)) (y - 3 * (T - y)) := by
        rw [← sum_filter_add_sum_filter_not (s := Ico lo hi) (p := fun y => a ≤ y)]
        have h0 : ∑ y ∈ (Ico lo hi).filter (fun y => ¬a ≤ y),
            (if T - (y : ℤ) ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0) = 0 :=
          sum_eq_zero fun y hy => by
            simp only [mem_filter, mem_Ico] at hy
            exact ite_eq_right fun h => hy.2 ((ha_iff y hy.1.1).mp h)
        rw [h0, add_zero]
        have hf : (Ico lo hi).filter (fun y => a ≤ y) = Ico a hi := by
          ext y; simp only [mem_filter, mem_Ico]; omega
        rw [hf]; exact sum_congr rfl fun y hy => by
          simp only [mem_Ico] at hy; exact ite_eq_left ((ha_iff y (ha_lo.trans hy.1)).mpr hy.1)
      rw [hsplit]
      by_cases hha : hi ≤ a
      · rw [ite_eq_left hha, Ico_eq_empty_of_le hha, sum_empty]
      · rw [ite_eq_right hha]
        have hexp : ∀ y ∈ Ico a hi,
            countFn Fz (t - (T - (y : ℤ))) ((y : ℤ) - 3 * (T - y)) =
              Fz (4 * (y : ℤ) - 3 * T)
              - (Fz (3 * (y : ℤ) - 2 * T - t - 1) + Fz (3 * (y : ℤ) - 2 * T - t - 2)
                + Fz (3 * (y : ℤ) - 2 * T - t - 3))
              + (Fz (2 * (y : ℤ) - T - 2 * t - 3) + Fz (2 * (y : ℤ) - T - 2 * t - 4)
                + Fz (2 * (y : ℤ) - T - 2 * t - 5))
              - Fz ((y : ℤ) - 3 * t - 6) := fun y hy => by
          simp only [mem_Ico] at hy
          have hnn : 0 ≤ t - (T - (y : ℤ)) := by
            have := (ha_iff y (ha_lo.trans hy.1)).mpr hy.1; omega
          rw [countFn_eq_eight Fz (fun _ h => Fz_nonpos h) hnn]
          rw [show (y : ℤ) - 3 * (T - y) = 4 * y - 3 * T by ring,
              show 4 * (y : ℤ) - 3 * T - (t - (T - y)) - 1 = 3 * y - 2 * T - t - 1 by ring,
              show 4 * (y : ℤ) - 3 * T - (t - (T - y)) - 2 = 3 * y - 2 * T - t - 2 by ring,
              show 4 * (y : ℤ) - 3 * T - (t - (T - y)) - 3 = 3 * y - 2 * T - t - 3 by ring,
              show 4 * (y : ℤ) - 3 * T - 2 * (t - (T - y)) - 3 = 2 * y - T - 2 * t - 3 by ring,
              show 4 * (y : ℤ) - 3 * T - 2 * (t - (T - y)) - 4 = 2 * y - T - 2 * t - 4 by ring,
              show 4 * (y : ℤ) - 3 * T - 2 * (t - (T - y)) - 5 = 2 * y - T - 2 * t - 5 by ring,
              show 4 * (y : ℤ) - 3 * T - 3 * (t - (T - y)) - 6 = y - 3 * t - 6 by ring]
          ring
        split_ifs with hht
        · rw [sum_congr rfl hexp, progF_eq_sum 4 _ a hi (by decide)]
          refine le_of_eq (sum_congr rfl fun y hy => ?_)
          simp only [mem_Ico] at hy
          have h1 : 3 * (y : ℤ) - 2 * T - t - 1 ≤ 0 := by omega
          have h2 : 2 * (y : ℤ) - T - 2 * t - 3 ≤ 0 := by omega
          have h3 : (y : ℤ) - 3 * t - 6 ≤ 0 := by omega
          rw [Fz_nonpos h1, Fz_nonpos (by linarith : 3 * (y : ℤ) - 2 * T - t - 2 ≤ 0),
              Fz_nonpos (by linarith : 3 * (y : ℤ) - 2 * T - t - 3 ≤ 0),
              Fz_nonpos h2, Fz_nonpos (by linarith : 2 * (y : ℤ) - T - 2 * t - 4 ≤ 0),
              Fz_nonpos (by linarith : 2 * (y : ℤ) - T - 2 * t - 5 ≤ 0), Fz_nonpos h3]
          simp only [Nat.cast_ofNat]; ring
        · rw [sum_congr rfl hexp]
          have hP_le : ∑ y ∈ Ico a hi, Fz ((y : ℤ) - 3 * t - 6) ≤
              Pz ((hi : ℤ) - 3 * t - 5) - Pz ((a : ℤ) - 3 * t - 5) := by
            have he := sum_Ico_Fz_eq_Pz (-3 * t - 5) a hi (by omega)
            rw [show (hi : ℤ) + (-3 * t - 5) = (hi : ℤ) - 3 * t - 5 by ring,
                show (a : ℤ) + (-3 * t - 5) = (a : ℤ) - 3 * t - 5 by ring] at he
            rw [← he]
            have hmono : ∀ b : ℕ, a ≤ b →
                ∑ y ∈ Ico a b, Fz ((y : ℤ) - 3 * t - 6) ≤
                  ∑ y ∈ Ico a b, Fz ((y : ℤ) + (-3 * t - 5)) := fun b hb => by
              induction b with
              | zero => rw [show a = 0 by omega]; simp
              | succ k ih =>
                by_cases hk : a ≤ k
                · rw [sum_Ico_succ_top hk, sum_Ico_succ_top hk]
                  exact add_le_add (ih hk) (Fz_mono (by omega))
                · rw [show a = k + 1 by omega]; simp
            exact hmono hi (by omega)
          have hrest :
              progF 4 (-3 * T) a hi
                - (progF 3 (-2 * T - t - 1) a hi + progF 3 (-2 * T - t - 2) a hi
                  + progF 3 (-2 * T - t - 3) a hi)
                + (progF 2 (-T - 2 * t - 3) a hi + progF 2 (-T - 2 * t - 4) a hi
                  + progF 2 (-T - 2 * t - 5) a hi) =
              ∑ y ∈ Ico a hi, (Fz (4 * (y : ℤ) - 3 * T)
                - (Fz (3 * (y : ℤ) - 2 * T - t - 1) + Fz (3 * (y : ℤ) - 2 * T - t - 2)
                  + Fz (3 * (y : ℤ) - 2 * T - t - 3))
                + (Fz (2 * (y : ℤ) - T - 2 * t - 3) + Fz (2 * (y : ℤ) - T - 2 * t - 4)
                  + Fz (2 * (y : ℤ) - T - 2 * t - 5))) := by
            rw [progF_eq_sum 4 (-3 * T) a hi (by decide),
                progF_eq_sum 3 (-2 * T - t - 1) a hi (by decide),
                progF_eq_sum 3 (-2 * T - t - 2) a hi (by decide),
                progF_eq_sum 3 (-2 * T - t - 3) a hi (by decide),
                progF_eq_sum 2 (-T - 2 * t - 3) a hi (by decide),
                progF_eq_sum 2 (-T - 2 * t - 4) a hi (by decide),
                progF_eq_sum 2 (-T - 2 * t - 5) a hi (by decide)]
            simp only [sum_sub_distrib, sum_add_distrib, Nat.cast_ofNat]
            refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (sum_congr rfl fun y _ => by congr 1; ring)
              (congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun y _ => by congr 1; ring)
                (sum_congr rfl fun y _ => by congr 1; ring))
                (sum_congr rfl fun y _ => by congr 1; ring)))
              (congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun y _ => by congr 1; ring)
                (sum_congr rfl fun y _ => by congr 1; ring))
                (sum_congr rfl fun y _ => by congr 1; ring))
          simp only [sum_sub_distrib] at hrest ⊢
          linarith [hrest, hP_le]
    have hsplit_mid : ∀ f : ℕ → ℤ, ∑ y ∈ Ico lo hi, f y =
        ∑ y ∈ Ico lo mid, f y + ∑ y ∈ Ico mid hi, f y := fun f => by
      rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_Ico] at h1 h2; omega)]
      congr 1; ext x; simp only [mem_Ico, mem_union]; omega
    have hmid_le : ∀ y ∈ Ico lo mid, m + 4 * ((y : ℤ) - t) - 3 ≤ 2 * y := fun y hy => by
      simp only [mem_Ico] at hy
      have : y < max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) :=
        lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hraw : (y : ℤ) < rawMid := by split_ifs at this with hr <;> omega
      have hq := Int.mul_ediv_add_emod (4 * t + 3 - m) 2
      have hrem := Int.emod_lt_of_pos (4 * t + 3 - m) (by decide : (0 : ℤ) < 2)
      have hrem0 := Int.emod_nonneg (4 * t + 3 - m) (by decide : (2 : ℤ) ≠ 0)
      dsimp only [rawMid] at hraw; omega
    have hmid_gt : ∀ y ∈ Ico mid hi, 2 * (y : ℤ) ≤ m + 4 * ((y : ℤ) - t) - 3 := fun y hy => by
      simp only [mem_Ico] at hy
      have hge : max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) ≤ y := by
        have hlt : mid < hi := lt_of_le_of_lt hy.1 hy.2
        have : mid = max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) := by
          dsimp only [mid] at hlt ⊢; omega
        rw [← this]; exact hy.1
      have hraw : rawMid ≤ (y : ℤ) := by
        have : (if rawMid ≤ 0 then 0 else rawMid.toNat) ≤ y := (le_max_right _ _).trans hge
        split_ifs at this with hr <;> omega
      have hq := Int.mul_ediv_add_emod (4 * t + 3 - m) 2
      have hrem := Int.emod_lt_of_pos (4 * t + 3 - m) (by decide : (0 : ℤ) < 2)
      have hrem0 := Int.emod_nonneg (4 * t + 3 - m) (by decide : (2 : ℤ) ≠ 0)
      dsimp only [rawMid] at hraw; omega
    have hGsum : progG 4 (m - 4 * t - 3) lo mid - progG 12 (m - 4 * t - 3 - 8 * T) lo mid
        + progG 2 0 mid hi - progG 10 (-8 * T) mid hi =
        ∑ y ∈ Ico lo hi, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
          - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))) := by
      rw [hsplit_mid, progG_eq_sum 4 _ lo mid (by decide), progG_eq_sum 12 _ lo mid (by decide),
          progG_eq_sum 2 _ mid hi (by decide), progG_eq_sum 10 _ mid hi (by decide)]
      simp only [Nat.cast_ofNat]
      rw [show (∑ y ∈ Ico lo mid, Gz (4 * (y : ℤ) + (m - 4 * t - 3))) -
            (∑ y ∈ Ico lo mid, Gz (12 * (y : ℤ) + (m - 4 * t - 3 - 8 * T))) =
            ∑ y ∈ Ico lo mid, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))) by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy => ?_
            rw [min_eq_left (hmid_le y hy)]; congr 1 <;> (congr 1; ring)]
      rw [add_sub_assoc]
      rw [show (∑ y ∈ Ico mid hi, Gz (2 * (y : ℤ) + 0)) -
            (∑ y ∈ Ico mid hi, Gz (10 * (y : ℤ) + (-8 * T))) =
            ∑ y ∈ Ico mid hi, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))) by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy => ?_
            rw [min_eq_right (hmid_gt y hy), show 2 * (y : ℤ) + 0 = 2 * y by ring,
              show 10 * (y : ℤ) + (-8 * T) = 2 * y - 8 * (T - y) by ring]]
    have hHsum : -progH 1 (-t - 1) lo hi + progH 3 (-t - 1 - 2 * T) lo hi =
        ∑ y ∈ Ico lo hi, (-Hz ((y : ℤ) - t - 1) + Hz ((y : ℤ) - t - 1 - 2 * (T - y))) := by
      rw [progH_eq_sum 1 _ lo hi (by decide), progH_eq_sum 3 _ lo hi (by decide),
          sum_add_distrib, sum_neg_distrib]
      refine congrArg₂ (· + ·) (congrArg Neg.neg (sum_congr rfl fun y _ => by congr 1; ring))
        (sum_congr rfl fun y _ => by congr 1; ring)
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at hGsum hHsum ⊢
    linarith [hfirst, hGsum, hHsum]

/-- Telescoping sum of `countFn Fz t (y + off)` over `Ico a b` using `countFn Pz`. -/
private theorem sum_Ico_countFn_Fz (t : ℕ) (off : ℤ) (a b : ℕ) (h : a ≤ b) :
    ∑ y ∈ Ico a b, countFn Fz t ((y : ℤ) + off) =
      countFn Pz t ((b : ℤ) + off) - countFn Pz t ((a : ℤ) + off) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ k ih =>
    by_cases hk : a ≤ k
    · rw [sum_Ico_succ_top hk, ih hk,
          countFn_eq_eight Pz (fun _ h0 => Pz_nonpos h0) (by omega : (0 : ℤ) ≤ (t : ℤ)),
          countFn_eq_eight Pz (fun _ h0 => Pz_nonpos h0) (by omega : (0 : ℤ) ≤ (t : ℤ)),
          countFn_eq_eight Pz (fun _ h0 => Pz_nonpos h0) (by omega : (0 : ℤ) ≤ (t : ℤ)),
          countFn_eq_eight Fz (fun _ h0 => Fz_nonpos h0) (by omega : (0 : ℤ) ≤ (t : ℤ))]
      have hs : ∀ c : ℤ, Pz (((k + 1 : ℕ) : ℤ) + off - c) - Pz ((k : ℤ) + off - c) =
          Fz ((k : ℤ) + off - c) := fun c => by
        have := Pz_sub_Pz (((k + 1 : ℕ) : ℤ) + off - c)
        rwa [show ((k + 1 : ℕ) : ℤ) + off - c - 1 = (k : ℤ) + off - c by push_cast; ring] at this
      have e0 := hs 0
      have e1 := hs ((t : ℤ) + 1); have e2 := hs ((t : ℤ) + 2); have e3 := hs ((t : ℤ) + 3)
      have e4 := hs (2 * t + 3); have e5 := hs (2 * t + 4); have e6 := hs (2 * t + 5)
      have e7 := hs (3 * t + 6)
      simp only [sub_zero] at e0
      rw [show ((k + 1 : ℕ) : ℤ) + off - ((t : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) + off - t - 1 by ring,
          show (k : ℤ) + off - ((t : ℤ) + 1) = (k : ℤ) + off - t - 1 by ring] at e1
      rw [show ((k + 1 : ℕ) : ℤ) + off - ((t : ℤ) + 2) = ((k + 1 : ℕ) : ℤ) + off - t - 2 by ring,
          show (k : ℤ) + off - ((t : ℤ) + 2) = (k : ℤ) + off - t - 2 by ring] at e2
      rw [show ((k + 1 : ℕ) : ℤ) + off - ((t : ℤ) + 3) = ((k + 1 : ℕ) : ℤ) + off - t - 3 by ring,
          show (k : ℤ) + off - ((t : ℤ) + 3) = (k : ℤ) + off - t - 3 by ring] at e3
      rw [show ((k + 1 : ℕ) : ℤ) + off - (2 * t + 3) = ((k + 1 : ℕ) : ℤ) + off - 2 * t - 3 by ring,
          show (k : ℤ) + off - (2 * t + 3) = (k : ℤ) + off - 2 * t - 3 by ring] at e4
      rw [show ((k + 1 : ℕ) : ℤ) + off - (2 * t + 4) = ((k + 1 : ℕ) : ℤ) + off - 2 * t - 4 by ring,
          show (k : ℤ) + off - (2 * t + 4) = (k : ℤ) + off - 2 * t - 4 by ring] at e5
      rw [show ((k + 1 : ℕ) : ℤ) + off - (2 * t + 5) = ((k + 1 : ℕ) : ℤ) + off - 2 * t - 5 by ring,
          show (k : ℤ) + off - (2 * t + 5) = (k : ℤ) + off - 2 * t - 5 by ring] at e6
      rw [show ((k + 1 : ℕ) : ℤ) + off - (3 * t + 6) = ((k + 1 : ℕ) : ℤ) + off - 3 * t - 6 by ring,
          show (k : ℤ) + off - (3 * t + 6) = (k : ℤ) + off - 3 * t - 6 by ring] at e7
      linarith [e0, e1, e2, e3, e4, e5, e6, e7]
    · have ha : a = k + 1 := by omega
      subst ha; simp

/-- Sound lower bound for `discardedSumFn` (`hilbert-slices.md` (1)-(2)) when `hi ≤ T`. -/
theorem discardedSumFn_le_sum (t m T : ℤ) (c : ℕ) (lo hi : ℕ) (hT : (hi : ℤ) ≤ T) :
    discardedSumFn t m T c lo hi ≤ ∑ y ∈ Ico lo hi, discardedFn t m T c y := by
  unfold discardedSumFn
  by_cases hle : hi ≤ lo
  · simp [hle]
  · rw [ite_eq_right hle]
    let split : ℕ := min hi (max lo (if T ≤ c then 0 else (T - c).toNat))
    let rawMid : ℤ := (4 * t + 3 - m) / 2 + 1
    let mid : ℕ := min split (max lo (if rawMid ≤ 0 then 0 else rawMid.toNat))
    let rawTop : ℤ := (4 * t + 4 * T + 4 * c + 3 - m) / 8 + 1
    let top1 : ℕ := if t + (c : ℤ) + 3 ≤ 0 then 0 else (t + c + 3).toNat
    let top2 : ℕ := if rawTop ≤ 0 then 0 else rawTop.toNat
    let top : ℕ := min hi (min top1 top2)
    have hsp_lo : lo ≤ split := le_min (by omega) (le_max_left _ _)
    have hsp_hi : split ≤ hi := min_le_left _ _
    have hmid_lo : lo ≤ mid := le_min (by omega) (le_max_left _ _)
    have hmid_hi : mid ≤ split := min_le_left _ _
    have htop_hi : top ≤ hi := min_le_left _ _
    have hsp_part : ∀ f : ℕ → ℤ, ∑ y ∈ Ico lo hi, f y =
        ∑ y ∈ Ico lo split, f y + ∑ y ∈ Ico split hi, f y := fun f => by
      rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_Ico] at h1 h2; omega)]
      congr 1; ext x; simp only [mem_Ico, mem_union]; omega
    have hmid_part : ∀ f : ℕ → ℤ, ∑ y ∈ Ico lo split, f y =
        ∑ y ∈ Ico lo mid, f y + ∑ y ∈ Ico mid split, f y := fun f => by
      rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_Ico] at h1 h2; omega)]
      congr 1; ext x; simp only [mem_Ico, mem_union]; omega
    have hzc_gt : ∀ y ∈ Ico lo split, (c : ℤ) < T - y := fun y hy => by
      simp only [mem_Ico] at hy
      have : y < max lo (if T ≤ c then 0 else (T - c).toNat) :=
        lt_of_lt_of_le hy.2 (min_le_right _ _)
      split_ifs at this with hTc <;> omega
    have hzc_le : ∀ y ∈ Ico split hi, T - (y : ℤ) ≤ c := fun y hy => by
      simp only [mem_Ico] at hy
      have hge : max lo (if T ≤ c then 0 else (T - c).toNat) ≤ y := by
        have hlt : split < hi := lt_of_le_of_lt hy.1 hy.2
        have : split = max lo (if T ≤ c then 0 else (T - c).toNat) := by
          dsimp only [split] at hlt ⊢; omega
        rw [← this]; exact hy.1
      have : (if T ≤ c then 0 else (T - c).toNat) ≤ y := (le_max_right _ _).trans hge
      split_ifs at this with hTc <;> omega
    have hom := omittedSumFn_le_sum t m T split hi hT
    have hsub : (if (c : ℤ) < t then
        countFn Pz (t - c - 1) ((hi : ℤ) - 3 * (c + 1))
          - countFn Pz (t - c - 1) ((split : ℤ) - 3 * (c + 1))
        else 0) =
        ∑ y ∈ Ico split hi,
          if (c : ℤ) < t then countFn Fz (t - c - 1) ((y : ℤ) - 3 * (c + 1)) else 0 := by
      by_cases hct : (c : ℤ) < t
      · rw [ite_eq_left hct]; simp only [ite_eq_left hct]
        let tc : ℕ := (t - c - 1).toNat
        have htcz : (tc : ℤ) = t - c - 1 := by omega
        have he := sum_Ico_countFn_Fz tc (-3 * ((c : ℤ) + 1)) split hi hsp_hi
        rw [htcz] at he
        rw [show (hi : ℤ) + (-3 * ((c : ℤ) + 1)) = (hi : ℤ) - 3 * (c + 1) by ring,
            show (split : ℤ) + (-3 * ((c : ℤ) + 1)) = (split : ℤ) - 3 * (c + 1) by ring] at he
        rw [← he]; exact sum_congr rfl fun y _ => by
          rw [show (y : ℤ) + -3 * ((c : ℤ) + 1) = (y : ℤ) - 3 * (c + 1) by ring]
      · rw [ite_eq_right hct]; simp [hct]
    have hmid_le : ∀ y ∈ Ico lo mid, m + 4 * ((y : ℤ) - t) - 3 ≤ 2 * y := fun y hy => by
      simp only [mem_Ico] at hy
      have : y < max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) :=
        lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hraw : (y : ℤ) < rawMid := by split_ifs at this with hr <;> omega
      have hq := Int.mul_ediv_add_emod (4 * t + 3 - m) 2
      have hrem := Int.emod_lt_of_pos (4 * t + 3 - m) (by decide : (0 : ℤ) < 2)
      have hrem0 := Int.emod_nonneg (4 * t + 3 - m) (by decide : (2 : ℤ) ≠ 0)
      dsimp only [rawMid] at hraw; omega
    have hmid_gt : ∀ y ∈ Ico mid split, 2 * (y : ℤ) ≤ m + 4 * ((y : ℤ) - t) - 3 := fun y hy => by
      simp only [mem_Ico] at hy
      have hge : max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) ≤ y := by
        have hlt : mid < split := lt_of_le_of_lt hy.1 hy.2
        have : mid = max lo (if rawMid ≤ 0 then 0 else rawMid.toNat) := by
          dsimp only [mid] at hlt ⊢; omega
        rw [← this]; exact hy.1
      have hraw : rawMid ≤ (y : ℤ) := by
        have : (if rawMid ≤ 0 then 0 else rawMid.toNat) ≤ y := (le_max_right _ _).trans hge
        split_ifs at this with hr <;> omega
      have hq := Int.mul_ediv_add_emod (4 * t + 3 - m) 2
      have hrem := Int.emod_lt_of_pos (4 * t + 3 - m) (by decide : (0 : ℤ) < 2)
      have hrem0 := Int.emod_nonneg (4 * t + 3 - m) (by decide : (2 : ℤ) ≠ 0)
      dsimp only [rawMid] at hraw; omega
    have hG_lo : progG 4 (m - 4 * t - 3) lo mid - progG 4 (m - 4 * t - 3 - 8 * (c + 1)) lo mid
        + progG 2 0 mid split - progG 2 (-8 * (c + 1)) mid split =
        ∑ y ∈ Ico lo split, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
          - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (c + 1))) := by
      rw [hmid_part, progG_eq_sum 4 _ lo mid (by decide), progG_eq_sum 4 _ lo mid (by decide),
          progG_eq_sum 2 _ mid split (by decide), progG_eq_sum 2 _ mid split (by decide)]
      simp only [Nat.cast_ofNat]
      rw [show (∑ y ∈ Ico lo mid, Gz (4 * (y : ℤ) + (m - 4 * t - 3))) -
            (∑ y ∈ Ico lo mid, Gz (4 * (y : ℤ) + (m - 4 * t - 3 - 8 * (c + 1)))) =
            ∑ y ∈ Ico lo mid, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (c + 1))) by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy => ?_
            rw [min_eq_left (hmid_le y hy)]; congr 1 <;> (congr 1; ring)]
      rw [add_sub_assoc]
      rw [show (∑ y ∈ Ico mid split, Gz (2 * (y : ℤ) + 0)) -
            (∑ y ∈ Ico mid split, Gz (2 * (y : ℤ) + (-8 * (c + 1)))) =
            ∑ y ∈ Ico mid split, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (c + 1))) by
            rw [← sum_sub_distrib]; refine sum_congr rfl fun y hy => ?_
            rw [min_eq_right (hmid_gt y hy), show 2 * (y : ℤ) + 0 = 2 * y by ring,
              show 2 * (y : ℤ) + (-8 * ((c : ℤ) + 1)) = 2 * y - 8 * (c + 1) by ring]]
    have hH_lo : -progH 1 (-t - 1) lo split + progH 1 (-t - 1 - 2 * (c + 1)) lo split =
        ∑ y ∈ Ico lo split, (-Hz ((y : ℤ) - t - 1) + Hz ((y : ℤ) - t - 1 - 2 * (c + 1))) := by
      rw [progH_eq_sum 1 _ lo split (by decide), progH_eq_sum 1 _ lo split (by decide),
          sum_add_distrib, sum_neg_distrib]
      refine congrArg₂ (· + ·) (congrArg Neg.neg (sum_congr rfl fun y _ => by congr 1; ring))
        (sum_congr rfl fun y _ => by congr 1; ring)
    have htop_iff : ∀ y ∈ Ico lo hi,
        ((y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m) ↔ y < top :=
      fun y hy => by
      simp only [mem_Ico] at hy
      have hq := Int.mul_ediv_add_emod (4 * t + 4 * T + 4 * c + 3 - m) 8
      have hrem := Int.emod_lt_of_pos (4 * t + 4 * T + 4 * c + 3 - m) (by decide : (0 : ℤ) < 8)
      have hrem0 := Int.emod_nonneg (4 * t + 4 * T + 4 * c + 3 - m) (by decide : (8 : ℤ) ≠ 0)
      dsimp only [top, top1, top2, rawTop]
      split_ifs <;> omega
    have hH_top : progH 3 (-2 * T - c) lo (min top split)
        + progH 2 (-T - 2 * c - 1) split top
        - progH 3 (-2 * T - 2 * c - 1) lo top =
        ∑ y ∈ Ico lo hi,
          if (y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m then
            Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c) - Hz ((y : ℤ) - 2 * (T - y + c) - 1)
          else 0 := by
      have hflt : ∑ y ∈ Ico lo hi,
          (if (y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m then
            Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c) - Hz ((y : ℤ) - 2 * (T - y + c) - 1)
          else 0) =
          ∑ y ∈ Ico lo top,
            (Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c)
              - Hz ((y : ℤ) - 2 * (T - y + c) - 1)) := by
        rw [← sum_filter_add_sum_filter_not (s := Ico lo hi) (p := fun y => y < top)]
        have h0 : ∑ y ∈ (Ico lo hi).filter (fun y => ¬y < top),
            (if (y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m then
              Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c)
                - Hz ((y : ℤ) - 2 * (T - y + c) - 1) else 0) = 0 :=
          sum_eq_zero fun y hy => by
            simp only [mem_filter] at hy; exact ite_eq_right fun h => hy.2 ((htop_iff y hy.1).mp h)
        rw [h0, add_zero]
        have hf : (Ico lo hi).filter (fun y => y < top) = Ico lo top := by
          ext y; simp only [mem_filter, mem_Ico]; omega
        rw [hf]; exact sum_congr rfl fun y hy => by
          have hy' : y ∈ Ico lo hi := by simp only [mem_Ico] at hy ⊢; omega
          exact ite_eq_left ((htop_iff y hy').mpr (mem_Ico.mp hy).2)
      rw [hflt, progH_eq_sum 3 _ lo (min top split) (by decide),
          progH_eq_sum 2 _ split top (by decide), progH_eq_sum 3 _ lo top (by decide)]
      by_cases htl : top ≤ lo
      · rw [Ico_eq_empty_of_le htl, Ico_eq_empty_of_le (by omega : min top split ≤ lo),
            Ico_eq_empty_of_le (by omega : top ≤ split)]; simp
      · have hsplit_t : ∑ y ∈ Ico lo top,
            Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c) =
            ∑ y ∈ Ico lo (min top split), Hz (3 * (y : ℤ) + (-2 * T - c)) +
            ∑ y ∈ Ico split top, Hz (2 * (y : ℤ) + (-T - 2 * c - 1)) := by
          have hun : Ico lo top = Ico lo (min top split) ∪ Ico split top := by
            ext y; simp only [mem_Ico, mem_union]; omega
          rw [hun, sum_union (Finset.disjoint_left.mpr fun y h1 h2 => by
            simp only [mem_Ico] at h1 h2; omega)]
          congr 1
          · refine sum_congr rfl fun y hy => ?_
            have hy1 : y ∈ Ico lo split := by simp only [mem_Ico] at hy ⊢; omega
            have hgt := hzc_gt y hy1
            rw [min_eq_right (by omega : (c : ℤ) ≤ T - y - 1)]; congr 1; ring
          · refine sum_congr rfl fun y hy => ?_
            have hy1 : y ∈ Ico split hi := by simp only [mem_Ico] at hy ⊢; omega
            have hle_ := hzc_le y hy1
            rw [min_eq_left (by omega : T - (y : ℤ) - 1 ≤ c)]; congr 1; ring
        rw [sum_sub_distrib, hsplit_t]
        congr 1; refine sum_congr rfl fun y _ => by congr 1; ring
    have hd_split : ∑ y ∈ Ico lo hi, discardedFn t m T c y =
        (∑ y ∈ Ico lo split, (Gz (min (m + 4 * (y - t) - 3) (2 * y))
          - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (c + 1))
          - Hz (y - t - 1) + Hz (y - t - 1 - 2 * (c + 1))))
        + (∑ y ∈ Ico split hi,
            ((if T - y ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0)
              + Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))
              - Hz (y - t - 1) + Hz (y - t - 1 - 2 * (T - y))
              - (if (c : ℤ) < t then countFn Fz (t - c - 1) (y - 3 * (c + 1)) else 0)))
        + (∑ y ∈ Ico lo hi,
            if (y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m then
              Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c)
                - Hz ((y : ℤ) - 2 * (T - y + c) - 1)
            else 0) := by
      have hd0 : ∀ y : ℕ, discardedFn t m T c y =
          (if T - (y : ℤ) ≤ c then
            (if T - y ≤ t then countFn Fz (t - (T - y)) (y - 3 * (T - y)) else 0)
              + Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (T - y))
              - Hz (y - t - 1) + Hz (y - t - 1 - 2 * (T - y))
              - (if (c : ℤ) < t then countFn Fz (t - c - 1) (y - 3 * (c + 1)) else 0)
          else
            Gz (min (m + 4 * (y - t) - 3) (2 * y))
              - Gz (min (m + 4 * (y - t) - 3) (2 * y) - 8 * (c + 1))
              - Hz (y - t - 1) + Hz (y - t - 1 - 2 * (c + 1))) +
          (if (y : ℤ) ≤ t + c + 2 ∧ 8 * (y : ℤ) ≤ 4 * t + 4 * T + 4 * c + 3 - m then
            Hz ((y : ℤ) - 2 * (T - y + c) + min (T - y - 1) c)
              - Hz ((y : ℤ) - 2 * (T - y + c) - 1)
          else 0) := fun y => by
        unfold discardedFn; dsimp only; split_ifs <;> ring
      rw [sum_congr rfl fun y _ => hd0 y, sum_add_distrib, hsp_part]
      congr 1; congr 1
      · refine sum_congr rfl fun y hy => ite_eq_right (not_le_of_gt (hzc_gt y hy))
      · refine sum_congr rfl fun y hy => ite_eq_left (hzc_le y hy)
    rw [hd_split, ← hH_top]
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib] at hom hsub hG_lo hH_lo ⊢
    linarith [hom, hsub, hG_lo, hH_lo]

#print axioms lossFn_eq_card
#print axioms prefixFn_eq_sum
#print axioms discardedFn_card_le
#print axioms omittedSumFn_le_sum
#print axioms discardedSumFn_le_sum
end ProximityGap.TiltedHilbertSlices
