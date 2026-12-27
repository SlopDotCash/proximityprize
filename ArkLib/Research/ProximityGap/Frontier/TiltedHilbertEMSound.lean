/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEM
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertCounts

/-! # Soundness of the scaled-integer Euler-Maclaurin evaluators

Using a single sign-directed relation `cmp hi a b := if hi then a ≤ b else b ≤ a`, proves that
`sF`, `sP`, `sFS`, `sHS`, `sGS`, `sIprog{F,H,G}`, `sDprogF`, `sDwprogF`, `sRawLoss`, `sLoss`,
`sRawPrefix`, `sPrefix`, `sCount`, `sCapped`, `sOmitted`, `sDiscarded`, `sumPreEM`,
`sumLayerSegEM`, and `sumSourceEM` validly sandwich `D` times the exact `TiltedHilbertEval`
sums whenever interval weights are nonnegative and `hi ≤ T`.
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertEMSound
open Finset ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval
open ProximityGap.TiltedHilbertEM ProximityGap.TiltedHilbertCounts

/-- Sign-directed comparison: `a ≤ b` when `hi = true`, `b ≤ a` when `hi = false`. -/
@[inline] def cmp (hi : Bool) (a b : ℤ) : Prop := if hi then a ≤ b else b ≤ a

theorem cmp_add {hi : Bool} {a1 b1 a2 b2 : ℤ} (h1 : cmp hi a1 b1) (h2 : cmp hi a2 b2) :
    cmp hi (a1 + a2) (b1 + b2) := by
      cases hi <;> simp only [cmp, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem cmp_sub {hi : Bool} {a1 b1 a2 b2 : ℤ} (h1 : cmp hi a1 b1) (h2 : cmp (!hi) a2 b2) :
    cmp hi (a1 - a2) (b1 - b2) := by
  cases hi <;>
    simp only [cmp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

theorem cmp_neg {hi : Bool} {a b : ℤ} (h : cmp (!hi) a b) : cmp hi (-a) (-b) := by
  cases hi <;>
    simp only [cmp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

theorem cmp_mul_nonneg {hi : Bool} {w a b : ℤ} (hw : 0 ≤ w) (h : cmp hi a b) :
    cmp hi (w * a) (w * b) := by
  cases hi <;> simp only [cmp, Bool.false_eq_true, ↓reduceIte] at *
  · exact mul_le_mul_of_nonneg_left h hw
  · exact mul_le_mul_of_nonneg_left h hw

theorem cmp_sum {ι : Type*} {hi : Bool} (s : Finset ι) {f g : ι → ℤ}
    (h : ∀ x ∈ s, cmp hi (f x) (g x)) : cmp hi (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  cases hi <;> simp only [cmp, Bool.false_eq_true, ↓reduceIte] at *
  · exact Finset.sum_le_sum h
  · exact Finset.sum_le_sum h

theorem cmp_eq {hi : Bool} {a b : ℤ} (h : a = b) : cmp hi a b := by
  cases hi <;> simp [cmp, h]

theorem cmp_trans {hi : Bool} {a b c : ℤ} (h1 : cmp hi a b) (h2 : cmp hi b c) : cmp hi a c := by
  cases hi <;> simp only [cmp, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem split_Ico_sum (f : ℕ → ℤ) {t0 t1 : ℕ} (e0 e1 f0 f1 : ℤ) :
    let (p1, p2) := splitLe e0 e1 f0 f1 t0 t1
    ∑ t ∈ Ico t0 t1, f t = ∑ t ∈ Ico p1.1 p1.2, f t + ∑ t ∈ Ico p2.1 p2.2, f t := by
  dsimp only [splitLe, clipLe0]
  have h1 := clipPos_mem (1 - (e0 - f0)) (-(e1 - f1)) t0 t1
  have h2 := clipPos_mem (e0 - f0) (e1 - f1) t0 t1
  rcases hc1 : clipPos (1 - (e0 - f0)) (-(e1 - f1)) t0 t1 with ⟨a1, b1⟩
  rcases hc2 : clipPos (e0 - f0) (e1 - f1) t0 t1 with ⟨a2, b2⟩
  rw [hc1] at h1; rw [hc2] at h2
  by_cases hle : t1 ≤ t0
  · have e_a : clipPos (1 - (e0 - f0)) (-(e1 - f1)) t0 t1 = (t0, t0) := by simp [clipPos, hle]
    have e_b : clipPos (e0 - f0) (e1 - f1) t0 t1 = (t0, t0) := by simp [clipPos, hle]
    rw [hc1] at e_a; rw [hc2] at e_b; cases e_a; cases e_b
    simp [Ico_eq_empty_of_le hle]
  · have hb1 : b1 ≤ t1 := h1.2.1.resolve_left hle
    have hb2 : b2 ≤ t1 := h2.2.1.resolve_left hle
    rw [← sum_filter_add_sum_filter_not (s := Ico t0 t1)
          (p := fun t : ℕ => e0 + e1 * (t : ℤ) ≤ f0 + f1 * (t : ℤ))]
    congr 1
    · congr 1; ext t; simp only [mem_filter]; constructor
      · rintro ⟨ht, hp⟩; exact (h1.2.2 t ht).mp (by linarith)
      · intro ht
        have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; have := h1.1; omega
        exact ⟨ht0, by have := (h1.2.2 t ht0).mpr ht; linarith⟩
    · congr 1; ext t; simp only [mem_filter]; constructor
      · rintro ⟨ht, hp⟩; exact (h2.2.2 t ht).mp (by linarith)
      · intro ht
        have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; have := h2.1; omega
        exact ⟨ht0, by have := (h2.2.2 t ht0).mpr ht; linarith⟩

theorem splitLe_prop (e0 e1 f0 f1 : ℤ) (t0 t1 : ℕ) :
    let (p1, p2) := splitLe e0 e1 f0 f1 t0 t1
    (∀ t ∈ Ico p1.1 p1.2, e0 + e1 * (t : ℤ) ≤ f0 + f1 * (t : ℤ)) ∧
    (∀ t ∈ Ico p2.1 p2.2, f0 + f1 * (t : ℤ) < e0 + e1 * (t : ℤ)) ∧
    (∀ t ∈ Ico p1.1 p1.2, t ∈ Ico t0 t1) ∧
    (∀ t ∈ Ico p2.1 p2.2, t ∈ Ico t0 t1) := by
  dsimp only [splitLe, clipLe0]
  have h1 := clipPos_mem (1 - (e0 - f0)) (-(e1 - f1)) t0 t1
  have h2 := clipPos_mem (e0 - f0) (e1 - f1) t0 t1
  rcases hc1 : clipPos (1 - (e0 - f0)) (-(e1 - f1)) t0 t1 with ⟨a1, b1⟩
  rcases hc2 : clipPos (e0 - f0) (e1 - f1) t0 t1 with ⟨a2, b2⟩
  rw [hc1] at h1; rw [hc2] at h2
  by_cases hle : t1 ≤ t0
  · have e_a : clipPos (1 - (e0 - f0)) (-(e1 - f1)) t0 t1 = (t0, t0) := by simp [clipPos, hle]
    have e_b : clipPos (e0 - f0) (e1 - f1) t0 t1 = (t0, t0) := by simp [clipPos, hle]
    rw [hc1] at e_a; rw [hc2] at e_b; cases e_a; cases e_b
    exact ⟨by simp, by simp, by simp, by simp⟩
  · have hb1 : b1 ≤ t1 := h1.2.1.resolve_left hle
    have hb2 : b2 ≤ t1 := h2.2.1.resolve_left hle
    have hs1 : ∀ t ∈ Ico a1 b1, t ∈ Ico t0 t1 := fun t ht => by
      simp only [mem_Ico] at ht ⊢; have := h1.1; omega
    have hs2 : ∀ t ∈ Ico a2 b2, t ∈ Ico t0 t1 := fun t ht => by
      simp only [mem_Ico] at ht ⊢; have := h2.1; omega
    refine ⟨fun t ht => ?_, fun t ht => ?_, hs1, hs2⟩
    · have := (h1.2.2 t (hs1 t ht)).mpr ht; linarith
    · have := (h2.2.2 t (hs2 t ht)).mpr ht; linarith

theorem clipPos_subset_Ico {e0 e1 : ℤ} {t0 t1 : ℕ} :
    let (a, b) := clipPos e0 e1 t0 t1
    (∀ t ∈ Ico a b, t ∈ Ico t0 t1 ∧ 0 < e0 + e1 * (t : ℤ)) := by
  have hm := clipPos_mem e0 e1 t0 t1
  rcases hc : clipPos e0 e1 t0 t1 with ⟨a, b⟩
  rw [hc] at hm
  by_cases hle : t1 ≤ t0
  · have e0_ : clipPos e0 e1 t0 t1 = (t0, t0) := by simp [clipPos, hle]
    rw [hc] at e0_; cases e0_; simp
  · have hb : b ≤ t1 := hm.2.1.resolve_left hle
    intro t ht
    have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; have := hm.1; omega
    exact ⟨ht0, (hm.2.2 t ht0).mpr ht⟩

theorem clipPos_filter_sum (f : ℕ → ℤ) (e0 e1 : ℤ) (t0 t1 : ℕ)
    (h0 : ∀ t ∈ Ico t0 t1, e0 + e1 * (t : ℤ) ≤ 0 → f t = 0) :
    let (a, b) := clipPos e0 e1 t0 t1
    ∑ t ∈ Ico t0 t1, f t = ∑ t ∈ Ico a b, f t := by
  have hm := clipPos_mem e0 e1 t0 t1
  rcases hc : clipPos e0 e1 t0 t1 with ⟨a, b⟩
  rw [hc] at hm
  by_cases hle : t1 ≤ t0
  · have e0_ : clipPos e0 e1 t0 t1 = (t0, t0) := by simp [clipPos, hle]
    rw [hc] at e0_; cases e0_; simp [Ico_eq_empty_of_le hle]
  · have hb : b ≤ t1 := hm.2.1.resolve_left hle
    rw [← sum_filter_add_sum_filter_not (s := Ico t0 t1) (p := fun t : ℕ => 0 < e0 + e1 * (t : ℤ))]
    have hz : ∑ t ∈ (Ico t0 t1).filter (fun t : ℕ => ¬0 < e0 + e1 * (t : ℤ)), f t = 0 :=
      sum_eq_zero fun t ht => by
        simp only [mem_filter] at ht; exact h0 t ht.1 (by omega)
    rw [hz, add_zero]; congr 1; ext t; simp only [mem_filter]; constructor
    · rintro ⟨ht, hp⟩; exact (hm.2.2 t ht).mp hp
    · intro ht
      have ht0 : t ∈ Ico t0 t1 := by simp only [mem_Ico] at ht ⊢; have := hm.1; omega
      exact ⟨ht0, (hm.2.2 t ht0).mpr ht⟩

/-- Atomic comparison theorems for `sF`, `sP`, `sFS`, `sHS`, `sGS`. -/
theorem sF_cmp (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * Fz (a0 + a1 * (t : ℤ)))
      (sF a0 a1 t0 t1 wt0 wt1 hi) := by
  unfold sF; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * Fz (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * Fz (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  by_cases hn : a0 + a1 * (t : ℤ) ≤ 0
  · simp [Fz, hn, cmp]
  · simp only [Fz, ite_eq_right hn]
    have hnz : (((a0 + a1 * (t : ℤ)).toNat : ℕ) : ℤ) = a0 + a1 * (t : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have ⟨h1, h2⟩ := F_bounds (a0 + a1 * (t : ℤ)).toNat
    rw [hnz] at h1 h2
    cases hi <;> simp [cmp, h1, h2]

theorem sP_cmp (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * Pz (a0 + a1 * (t : ℤ)))
      (sP a0 a1 t0 t1 wt0 wt1 hi) := by
  unfold sP; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * Pz (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * Pz (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  by_cases hn : a0 + a1 * (t : ℤ) ≤ 0
  · simp [Pz, hn, cmp]
  · simp only [Pz, ite_eq_right hn]
    have hnz : (((a0 + a1 * (t : ℤ)).toNat : ℕ) : ℤ) = a0 + a1 * (t : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have ⟨h1, h2⟩ := P_bounds (a0 + a1 * (t : ℤ)).toNat
    rw [hnz] at h1 h2
    cases hi <;> simp [cmp, h1, h2]

theorem sFS_cmp (s : ℕ) (hs : s ∈ [2, 3, 4, 5, 8]) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ)
    (hi : Bool) (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * FsumZ s (a0 + a1 * (t : ℤ)))
      (sFS s a0 a1 t0 t1 wt0 wt1 hi false) := by
  unfold sFS; simp only [Bool.false_eq_true, ↓reduceIte]; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * FsumZ s (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * FsumZ s (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  have ⟨h1, h2⟩ := FsumZ_bounds s hs (a0 + a1 * (t : ℤ))
  cases hi <;> simp [cmp, h1, h2]

theorem sFw_cmp (s : ℕ) (hs : s ∈ [2, 5, 8]) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ)
    (hi : Bool) (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * FwsumZi s (a0 + a1 * (t : ℤ)))
      (sFS s a0 a1 t0 t1 wt0 wt1 hi true) := by
  unfold sFS; simp only [↓reduceIte]; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * FwsumZi s (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * FwsumZi s (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  have ⟨h1, h2⟩ := FwsumZi_bounds s hs (a0 + a1 * (t : ℤ))
  cases hi <;> simp [cmp, h1, h2]

theorem sHS_cmp (s : ℕ) (hs : s ∈ [1, 2, 3]) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ)
    (hi : Bool) (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * HsumZ s (a0 + a1 * (t : ℤ)))
      (sHS s a0 a1 t0 t1 wt0 wt1 hi) := by
  unfold sHS; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * HsumZ s (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * HsumZ s (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  have ⟨h1, h2⟩ := HsumZ_bounds s hs (a0 + a1 * (t : ℤ))
  cases hi <;> simp [cmp, h1, h2]

theorem sGS_cmp (s : ℕ) (hs : s ∈ [2, 4, 10, 12]) (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ)
    (hi : Bool) (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * GsumZ s (a0 + a1 * (t : ℤ)))
      (sGS s a0 a1 t0 t1 wt0 wt1 hi) := by
  unfold sGS; rw [polySumQ5_eq_sum, mul_sum]
  refine cmp_sum _ fun t ht => ?_
  rw [show D * ((wt0 + wt1 * (t : ℤ)) * GsumZ s (a0 + a1 * (t : ℤ))) =
      (wt0 + wt1 * (t : ℤ)) * (D * GsumZ s (a0 + a1 * (t : ℤ))) by ring]
  refine cmp_mul_nonneg (hw t ht) ?_
  have ⟨h1, h2⟩ := GsumZ_bounds s hs (a0 + a1 * (t : ℤ))
  cases hi <;> simp [cmp, h1, h2]

/-- Progression wrappers: `sIprogF`, `sIprogH`, `sIprogG`, `sDprogF`, `sDwprogF`. -/
theorem sIprogF_cmp_nn (s : ℕ) (hs : s ∈ [2, 3, 4, 5, 8]) (off0 off1 lo0 lo1 hi0 hi1 : ℤ)
    (t0 t1 : ℕ) (hi : Bool) (hlo : ∀ t ∈ Ico t0 t1, 0 ≤ lo0 + lo1 * t) :
    cmp hi (D * ∑ t ∈ Ico t0 t1,
        progF s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
      (sIprogF s off0 off1 lo0 lo1 hi0 hi1 t0 t1 hi) := by
  unfold sIprogF
  have hf := clipPos_filter_sum
    (fun t => progF s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
    (hi0 - lo0) (hi1 - lo1) t0 t1 (fun t _ hle => by
      unfold progF; exact ite_eq_left (by
        have : hi0 + hi1 * t ≤ lo0 + lo1 * t := by linarith
        omega))
  rcases hcl : clipPos (hi0 - lo0) (hi1 - lo1) t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := hi0 - lo0) (e1 := hi1 - lo1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq : ∑ t ∈ Ico a b,
        progF s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat =
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          FsumZ s (((s : ℤ) * (hi0 - 1) + off0) + ((s : ℤ) * hi1 + off1) * t)) -
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          FsumZ s (((s : ℤ) * (lo0 - 1) + off0) + ((s : ℤ) * lo1 + off1) * t)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
      obtain ⟨ht0, hpos⟩ := hsub t ht
      have hln := hlo t ht0
      have hlt_z : lo0 + lo1 * t < hi0 + hi1 * t := by linarith
      have hlt : (lo0 + lo1 * t).toNat < (hi0 + hi1 * t).toNat := by omega
      unfold progF; rw [ite_eq_right (not_le_of_gt hlt)]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi0 + hi1 * t),
          Int.toNat_of_nonneg hln]
      simp only [zero_mul, add_zero, one_mul]
      congr 1 <;> (congr 1; ring)
    rw [heq, mul_sub]
    exact cmp_sub
      (sFS_cmp s hs _ _ a b 1 0 hi (fun _ _ => by simp))
      (sFS_cmp s hs _ _ a b 1 0 (!hi) (fun _ _ => by simp))

theorem sIprogH_cmp_nn (s : ℕ) (hs : s ∈ [1, 2, 3]) (off0 off1 lo0 lo1 hi0 hi1 : ℤ)
    (t0 t1 : ℕ) (hi : Bool) (hlo : ∀ t ∈ Ico t0 t1, 0 ≤ lo0 + lo1 * t) :
    cmp hi (D * ∑ t ∈ Ico t0 t1,
        progH s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
      (sIprogH s off0 off1 lo0 lo1 hi0 hi1 t0 t1 hi) := by
  unfold sIprogH
  have hf := clipPos_filter_sum
    (fun t => progH s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
    (hi0 - lo0) (hi1 - lo1) t0 t1 (fun t _ hle => by
      unfold progH; exact ite_eq_left (by
        have : hi0 + hi1 * t ≤ lo0 + lo1 * t := by linarith
        omega))
  rcases hcl : clipPos (hi0 - lo0) (hi1 - lo1) t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := hi0 - lo0) (e1 := hi1 - lo1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq : ∑ t ∈ Ico a b,
        progH s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat =
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          HsumZ s (((s : ℤ) * (hi0 - 1) + off0) + ((s : ℤ) * hi1 + off1) * t)) -
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          HsumZ s (((s : ℤ) * (lo0 - 1) + off0) + ((s : ℤ) * lo1 + off1) * t)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
      obtain ⟨ht0, hpos⟩ := hsub t ht
      have hln := hlo t ht0
      have hlt_z : lo0 + lo1 * t < hi0 + hi1 * t := by linarith
      have hlt : (lo0 + lo1 * t).toNat < (hi0 + hi1 * t).toNat := by omega
      unfold progH; rw [ite_eq_right (not_le_of_gt hlt)]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi0 + hi1 * t),
          Int.toNat_of_nonneg hln]
      simp only [zero_mul, add_zero, one_mul]
      congr 1 <;> (congr 1; ring)
    rw [heq, mul_sub]
    exact cmp_sub
      (sHS_cmp s hs _ _ a b 1 0 hi (fun _ _ => by simp))
      (sHS_cmp s hs _ _ a b 1 0 (!hi) (fun _ _ => by simp))

theorem sIprogG_cmp_nn (s : ℕ) (hs : s ∈ [2, 4, 10, 12]) (off0 off1 lo0 lo1 hi0 hi1 : ℤ)
    (t0 t1 : ℕ) (hi : Bool) (hlo : ∀ t ∈ Ico t0 t1, 0 ≤ lo0 + lo1 * t) :
    cmp hi (D * ∑ t ∈ Ico t0 t1,
        progG s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
      (sIprogG s off0 off1 lo0 lo1 hi0 hi1 t0 t1 hi) := by
  unfold sIprogG
  have hf := clipPos_filter_sum
    (fun t => progG s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
    (hi0 - lo0) (hi1 - lo1) t0 t1 (fun t _ hle => by
      unfold progG; exact ite_eq_left (by
        have : hi0 + hi1 * t ≤ lo0 + lo1 * t := by linarith
        omega))
  rcases hcl : clipPos (hi0 - lo0) (hi1 - lo1) t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := hi0 - lo0) (e1 := hi1 - lo1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq : ∑ t ∈ Ico a b,
        progG s (off0 + off1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat =
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          GsumZ s (((s : ℤ) * (hi0 - 1) + off0) + ((s : ℤ) * hi1 + off1) * t)) -
        (∑ t ∈ Ico a b, (1 + 0 * (t : ℤ)) *
          GsumZ s (((s : ℤ) * (lo0 - 1) + off0) + ((s : ℤ) * lo1 + off1) * t)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
      obtain ⟨ht0, hpos⟩ := hsub t ht
      have hln := hlo t ht0
      have hlt_z : lo0 + lo1 * t < hi0 + hi1 * t := by linarith
      have hlt : (lo0 + lo1 * t).toNat < (hi0 + hi1 * t).toNat := by omega
      unfold progG; rw [ite_eq_right (not_le_of_gt hlt)]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ hi0 + hi1 * t),
          Int.toNat_of_nonneg hln]
      simp only [zero_mul, add_zero, one_mul]
      congr 1 <;> (congr 1; ring)
    rw [heq, mul_sub]
    exact cmp_sub
      (sGS_cmp s hs _ _ a b 1 0 hi (fun _ _ => by simp))
      (sGS_cmp s hs _ _ a b 1 0 (!hi) (fun _ _ => by simp))

theorem sDprogF_cmp (s : ℕ) (hs : s ∈ [2, 5, 8]) (off lo b0 b1 : ℤ) (t0 t1 : ℕ)
    (wt0 wt1 : ℤ) (hi : Bool) (hlo : 0 ≤ lo)
    (hb : ∀ t ∈ Ico t0 t1, lo < b0 + b1 * t)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        dprogF s off lo.toNat (b0 + b1 * t).toNat)
      (sDprogF s off lo b0 b1 t0 t1 wt0 wt1 hi) := by
  have heq : ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
      dprogF s off lo.toNat (b0 + b1 * t).toNat =
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * FsumZ s (off - s * lo + 0 * t)) -
      (∑ t ∈ Ico t0 t1,
        (wt0 + wt1 * (t : ℤ)) * FsumZ s ((off - s * b0) + (-(s : ℤ) * b1) * t)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
    have hlt := hb t ht
    unfold dprogF; rw [ite_eq_right (by omega : ¬((b0 + b1 * t).toNat ≤ lo.toNat))]
    rw [Int.toNat_of_nonneg hlo, Int.toNat_of_nonneg (by omega : 0 ≤ b0 + b1 * t)]
    ring_nf
  have hmem : s ∈ [2, 3, 4, 5, 8] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto
  rw [heq, mul_sub]; unfold sDprogF
  exact cmp_sub (sFS_cmp s hmem _ _ t0 t1 wt0 wt1 hi hw)
    (sFS_cmp s hmem _ _ t0 t1 wt0 wt1 (!hi) hw)

theorem sDwprogF_cmp (s : ℕ) (hs : s ∈ [2, 5, 8]) (off lo hi0 hi1 : ℤ) (t0 t1 : ℕ)
    (wt0 wt1 : ℤ) (hi : Bool) (hlo : 0 ≤ lo)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        dwprogF s off lo.toNat (hi0 + hi1 * t).toNat)
      (sDwprogF s off lo hi0 hi1 t0 t1 wt0 wt1 hi) := by
  unfold sDwprogF
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) * dwprogF s off lo.toNat (hi0 + hi1 * t).toNat)
    (hi0 - lo) hi1 t0 t1 (fun t _ hle => by
      unfold dwprogF; rw [ite_eq_left (by omega), mul_zero])
  rcases hcl : clipPos (hi0 - lo) hi1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := hi0 - lo) (e1 := hi1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    by_cases hn : off - (s : ℤ) * lo ≤ 0
    · rw [ite_eq_left hn]
      have hz : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
          dwprogF s off lo.toNat (hi0 + hi1 * t).toNat = 0 :=
        sum_eq_zero fun t ht => by
          obtain ⟨_, hpos⟩ := hsub t ht
          have hhi_nn : 0 ≤ hi0 + hi1 * t := by linarith
          have hlt : lo.toNat < (hi0 + hi1 * t).toNat := by omega
          unfold dwprogF; rw [ite_eq_right (not_le_of_gt hlt)]; dsimp only
          have hlz : (lo.toNat : ℤ) = lo := Int.toNat_of_nonneg hlo
          have hsub_le : off - (s : ℤ) * lo.toNat -
              (s : ℤ) * ((hi0 + hi1 * t).toNat - lo.toNat : ℕ) ≤ 0 := by
            rw [hlz]; have : (0 : ℤ) ≤ (s : ℤ) * ((hi0 + hi1 * t).toNat - lo.toNat : ℕ) :=
              mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg _)
            linarith
          simp only [hlz, FsumZ, FwsumZi, ite_eq_left hn,
            ite_eq_left (by rwa [hlz] at hsub_le)]
          ring
      rw [hz, mul_zero]; exact cmp_eq rfl
    · rw [ite_eq_right hn]
      have hmem : s ∈ [2, 3, 4, 5, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢; tauto
      let n : ℤ := off - (s : ℤ) * lo
      let m0 : ℤ := hi0 - lo
      let cnt : ℤ := (b - a : ℕ)
      have heq : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
          dwprogF s off lo.toNat (hi0 + hi1 * t).toNat =
          FsumZ s n * (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t)) -
          FwsumZi s n * (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) +
          ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
            FwsumZi s ((n - (s : ℤ) * m0) + (-(s : ℤ) * hi1) * t) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨_, hpos⟩ := hsub t ht
        unfold dwprogF; rw [ite_eq_right (by omega : ¬((hi0 + hi1 * t).toNat ≤ lo.toNat))]
        dsimp only
        have hlz : (lo.toNat : ℤ) = lo := Int.toNat_of_nonneg hlo
        have hhz : ((hi0 + hi1 * t).toNat : ℤ) = hi0 + hi1 * t := Int.toNat_of_nonneg (by linarith)
        have hmd : (((hi0 + hi1 * t).toNat - lo.toNat : ℕ) : ℤ) = m0 + hi1 * t := by
          dsimp only [m0]; omega
        rw [hlz, hmd]
        rw [show off - (s : ℤ) * lo - (s : ℤ) * (m0 + hi1 * t) =
            (n - (s : ℤ) * m0) + (-(s : ℤ) * hi1) * t by dsimp only [n]; ring]
        dsimp only [n, m0]; ring
      have hs1_id : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) =
          (wt0 + wt1 * (a : ℤ)) * cnt + wt1 * (cnt * (cnt - 1) / 2) := by
        have hbij : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) =
            ∑ k ∈ range (b - a), ((wt0 + wt1 * (a : ℤ)) + wt1 * (k : ℤ)) :=
          sum_bij (fun t _ => t - a) (fun t ht => by simp only [mem_Ico, mem_range] at ht ⊢; omega)
            (fun _ h1 _ h2 he => by simp only [mem_Ico] at h1 h2; omega)
            (fun k hk => ⟨a + k, mem_Ico.mpr (by simp only [mem_range] at hk; omega), by omega⟩)
            (fun t ht => by
        simp only [mem_Ico] at ht; rw [show (t : ℤ) = (a : ℤ) + (t - a : ℕ) by omega]; ring)
        have hsum1 : 2 * ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) := by
          dsimp only [cnt]; induction (b - a) with
          | zero => simp
          | succ k ih => rw [sum_range_succ]; push_cast; linarith
        have hq : ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) / 2 := by
          rw [← hsum1, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
        rw [hbij, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hq]; ring
      have hs2_id : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t) =
          (wt0 + wt1 * (a : ℤ)) * (m0 + hi1 * (a : ℤ)) * cnt +
          ((wt0 + wt1 * (a : ℤ)) * hi1 + wt1 * (m0 + hi1 * (a : ℤ))) * (cnt * (cnt - 1) / 2) +
          (wt1 * hi1) * (cnt * (cnt - 1) * (2 * cnt - 1) / 6) := by
        have hbij : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t) =
            ∑ k ∈ range (b - a),
              ((wt0 + wt1 * (a : ℤ)) * (m0 + hi1 * (a : ℤ)) +
               ((wt0 + wt1 * (a : ℤ)) * hi1 + wt1 * (m0 + hi1 * (a : ℤ))) * (k : ℤ) +
               (wt1 * hi1) * (k : ℤ) ^ 2) :=
          sum_bij (fun t _ => t - a) (fun t ht => by simp only [mem_Ico, mem_range] at ht ⊢; omega)
            (fun _ h1 _ h2 he => by simp only [mem_Ico] at h1 h2; omega)
            (fun k hk => ⟨a + k, mem_Ico.mpr (by simp only [mem_range] at hk; omega), by omega⟩)
            (fun t ht => by
        simp only [mem_Ico] at ht; rw [show (t : ℤ) = (a : ℤ) + (t - a : ℕ) by omega]; ring)
        have hsum1 : 2 * ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) := by
          dsimp only [cnt]; induction (b - a) with
          | zero => simp
          | succ k ih => rw [sum_range_succ]; push_cast; linarith
        have hsum2 : 6 * ∑ k ∈ range (b - a), (k : ℤ) ^ 2 = cnt * (cnt - 1) * (2 * cnt - 1) := by
          dsimp only [cnt]; induction (b - a) with
          | zero => simp
          | succ k ih => rw [sum_range_succ]; push_cast; linarith
        have hq1 : ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) / 2 := by
          rw [← hsum1, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
        have hq2 : ∑ k ∈ range (b - a), (k : ℤ) ^ 2 = cnt * (cnt - 1) * (2 * cnt - 1) / 6 := by
          rw [← hsum2, Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
        rw [hbij]; simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
          hq1, hq2]; ring
      have hc1_nn : 0 ≤ ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) :=
        sum_nonneg fun t ht => hw t (hsub t ht).1
      have hc2_nn : 0 ≤ ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t) :=
        sum_nonneg fun t ht => mul_nonneg (hw t (hsub t ht).1) (by have := (hsub t ht).2; omega)
      have hb1 := FsumZ_bounds s hmem n; simp only [show ¬(n ≤ 0) from hn, ↓reduceIte] at hb1
      have hb2 := FwsumZi_bounds s hs n; simp only [show ¬(n ≤ 0) from hn, ↓reduceIte] at hb2
      have hf1 : cmp hi (D * FsumZ s n) (evalQ5 (if hi then qFsumHi s else qFsumLo s) n) := by
        cases hi <;> simp [cmp, hb1.1, hb1.2]
      have hf2 : cmp (!hi) (D * FwsumZi s n) (evalQ5 (if hi then qFwLo s else qFwHi s) n) := by
        cases hi <;> simp [cmp, hb2.1, hb2.2]
      have hstep := cmp_add
        (cmp_sub (cmp_mul_nonneg hc2_nn hf1) (cmp_mul_nonneg hc1_nn hf2))
        (sFw_cmp s hs (n - (s : ℤ) * m0) (-(s : ℤ) * hi1) a b wt0 wt1 hi
          fun t ht => hw t (hsub t ht).1)
      rw [hs1_id, hs2_id] at hstep
      rw [heq, mul_add, mul_sub]
      rw [show D * (FsumZ s n * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t)) =
            (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + hi1 * t)) * (D * FsumZ s n) by ring,
          show D * (FwsumZi s n * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) =
            (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) * (D * FwsumZi s n) by ring,
          hs1_id, hs2_id]
      dsimp only [n, m0, cnt] at hstep; simpa only [mul_comm (evalQ5 _ _)] using hstep

private theorem sum_Ico_lin_eq (wt0 wt1 : ℤ) (a b : ℕ) :
    let cnt : ℤ := (b - a : ℕ)
    ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) =
      (wt0 + wt1 * (a : ℤ)) * cnt + wt1 * (cnt * (cnt - 1) / 2) := by
  intro cnt
  by_cases hba : b ≤ a
  · simp [Ico_eq_empty_of_le hba, cnt, show b - a = 0 by omega]
  have hbij : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) =
      ∑ k ∈ range (b - a), ((wt0 + wt1 * (a : ℤ)) + wt1 * (k : ℤ)) :=
    sum_bij (fun t _ => t - a) (fun t ht => by simp only [mem_Ico, mem_range] at ht ⊢; omega)
      (fun _ h1 _ h2 he => by simp only [mem_Ico] at h1 h2; omega)
      (fun k hk => ⟨a + k, mem_Ico.mpr (by simp only [mem_range] at hk; omega), by omega⟩)
      (fun t ht => by
        simp only [mem_Ico] at ht; rw [show (t : ℤ) = (a : ℤ) + (t - a : ℕ) by omega]; ring)
  have hsum1 : 2 * ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) := by
    dsimp only [cnt]; induction (b - a) with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have hq : ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) / 2 := by
    rw [← hsum1, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  rw [hbij, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hq]; ring

private theorem sum_Ico_quad_eq (wt0 wt1 m0 m1 : ℤ) (a b : ℕ) :
    let cnt : ℤ := (b - a : ℕ)
    ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + m1 * (t : ℤ)) =
      (wt0 + wt1 * (a : ℤ)) * (m0 + m1 * (a : ℤ)) * cnt +
      ((wt0 + wt1 * (a : ℤ)) * m1 + wt1 * (m0 + m1 * (a : ℤ))) * (cnt * (cnt - 1) / 2) +
      (wt1 * m1) * (cnt * (cnt - 1) * (2 * cnt - 1) / 6) := by
  intro cnt
  by_cases hba : b ≤ a
  · simp [Ico_eq_empty_of_le hba, cnt, show b - a = 0 by omega]
  have hbij : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * (m0 + m1 * (t : ℤ)) =
      ∑ k ∈ range (b - a),
        ((wt0 + wt1 * (a : ℤ)) * (m0 + m1 * (a : ℤ)) +
         ((wt0 + wt1 * (a : ℤ)) * m1 + wt1 * (m0 + m1 * (a : ℤ))) * (k : ℤ) +
         (wt1 * m1) * (k : ℤ) ^ 2) :=
    sum_bij (fun t _ => t - a) (fun t ht => by simp only [mem_Ico, mem_range] at ht ⊢; omega)
      (fun _ h1 _ h2 he => by simp only [mem_Ico] at h1 h2; omega)
      (fun k hk => ⟨a + k, mem_Ico.mpr (by simp only [mem_range] at hk; omega), by omega⟩)
      (fun t ht => by
        simp only [mem_Ico] at ht; rw [show (t : ℤ) = (a : ℤ) + (t - a : ℕ) by omega]; ring)
  have hsum1 : 2 * ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) := by
    dsimp only [cnt]; induction (b - a) with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have hsum2 : 6 * ∑ k ∈ range (b - a), (k : ℤ) ^ 2 = cnt * (cnt - 1) * (2 * cnt - 1) := by
    dsimp only [cnt]; induction (b - a) with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; push_cast; linarith
  have hq1 : ∑ k ∈ range (b - a), (k : ℤ) = cnt * (cnt - 1) / 2 := by
    rw [← hsum1, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hq2 : ∑ k ∈ range (b - a), (k : ℤ) ^ 2 = cnt * (cnt - 1) * (2 * cnt - 1) / 6 := by
    rw [← hsum2, Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  rw [hbij]; simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    hq1, hq2]; ring

theorem sRawLoss_cmp (b0 b1 B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * rawLoss (b0 + b1 * t).toNat B)
      (sRawLoss b0 b1 B t0 t1 wt0 wt1 hi) := by
  unfold sRawLoss
  let lo : ℤ := if B < 0 then 0 else B / 3 + 1
  have hlo_nn : 0 ≤ lo := by
    dsimp only [lo]; split_ifs with hB
    · exact le_rfl
    · have := Int.ediv_nonneg (show 0 ≤ B by omega) (by decide : (0 : ℤ) ≤ 3); omega
  have hlo_eq : lo.toNat = (if B < 0 then 0 else (B / 3 + 1).toNat) := by
    dsimp only [lo]; split_ifs <;> rfl
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) * rawLoss (b0 + b1 * t).toNat B)
    (b0 - lo) b1 t0 t1 (fun t _ hle => by
      unfold rawLoss; dsimp only; rw [← hlo_eq, ite_eq_left (by omega), mul_zero])
  rcases hcl : clipPos (b0 - lo) b1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  have hcl' : clipPos (b0 - (if B < 0 then 0 else B / 3 + 1)) b1 t0 t1 = (a, b) := hcl
  rw [hcl']
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := b0 - lo) (e1 := b1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have hwa : ∀ t ∈ Ico a b, 0 ≤ wt0 + wt1 * (t : ℤ) := fun t ht => hw t (hsub t ht).1
    have hbl : ∀ t ∈ Ico a b, lo < b0 + b1 * (t : ℤ) := fun t ht => by
      have := (hsub t ht).2; linarith
    have heq : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * rawLoss (b0 + b1 * t).toNat B =
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * Fz (b0 + b1 * t)) -
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * Fz (lo + 0 * t))) -
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * dprogF 2 (B + 1) lo.toNat (b0 + b1 * t).toNat) -
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * dprogF 2 (B - 2) lo.toNat (b0 + b1 * t).toNat)) +
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * dprogF 5 (2 * B) lo.toNat (b0 + b1 * t).toNat) -
          (∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dprogF 5 (2 * B - 3) lo.toNat (b0 + b1 * t).toNat)) -
        ((∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dprogF 8 (3 * B - 2) lo.toNat (b0 + b1 * t).toNat) -
          (∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dprogF 8 (3 * B - 3) lo.toNat (b0 + b1 * t).toNat)) := by
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hlt := hbl t ht
      unfold rawLoss; dsimp only; rw [← hlo_eq, ite_eq_right (by omega)]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ b0 + b1 * t), Int.toNat_of_nonneg hlo_nn]
      simp only [zero_mul, add_zero]; ring
    rw [heq]; simp only [mul_sub, mul_add]
    exact cmp_sub
      (cmp_add
        (cmp_sub
          (cmp_sub (sF_cmp b0 b1 a b wt0 wt1 hi hwa) (sF_cmp lo 0 a b wt0 wt1 (!hi) hwa))
          (cmp_sub (sDprogF_cmp 2 (by decide) (B + 1) lo b0 b1 a b wt0 wt1 (!hi) hlo_nn hbl hwa)
            (by simpa only [Bool.not_not] using
              sDprogF_cmp 2 (by decide) (B - 2) lo b0 b1 a b wt0 wt1 hi hlo_nn hbl hwa)))
        (cmp_sub (sDprogF_cmp 5 (by decide) (2 * B) lo b0 b1 a b wt0 wt1 hi hlo_nn hbl hwa)
          (sDprogF_cmp 5 (by decide) (2 * B - 3) lo b0 b1 a b wt0 wt1 (!hi) hlo_nn hbl hwa)))
      (cmp_sub (sDprogF_cmp 8 (by decide) (3 * B - 2) lo b0 b1 a b wt0 wt1 (!hi) hlo_nn hbl hwa)
        (by simpa only [Bool.not_not] using
          sDprogF_cmp 8 (by decide) (3 * B - 3) lo b0 b1 a b wt0 wt1 hi hlo_nn hbl hwa))

theorem sLoss_cmp (b0 b1 : ℤ) (c : ℕ) (B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * lossFn (b0 + b1 * t).toNat c B)
      (sLoss b0 b1 c B t0 t1 wt0 wt1 hi) := by
  unfold sLoss; dsimp only
  have hsp : ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * lossFn (b0 + b1 * t).toNat c B =
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * rawLoss (b0 + b1 * t).toNat B) -
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        if 3 * (c + 1) < (b0 + b1 * t).toNat then
          rawLoss ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun t _ => ?_; unfold lossFn; ring
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) *
      if 3 * (c + 1) < (b0 + b1 * t).toNat then
        rawLoss ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0)
    (b0 - 3 * (c + 1 : ℤ)) b1 t0 t1 (fun t _ hle => by
      rw [ite_eq_right (by omega), mul_zero])
  rcases hcl : clipPos (b0 - 3 * (c + 1 : ℤ)) b1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hsp, hf, mul_sub]
  by_cases hba : b ≤ a
  · simp only [ite_eq_left hba, Ico_eq_empty_of_le hba, sum_empty, mul_zero, sub_zero]
    exact sRawLoss_cmp b0 b1 B t0 t1 wt0 wt1 hi hw
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := b0 - 3 * (c + 1 : ℤ)) (e1 := b1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq2 : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
        (if 3 * (c + 1) < (b0 + b1 * t).toNat then
          rawLoss ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) =
        ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
          rawLoss (b0 - 3 * (c + 1 : ℤ) + b1 * t).toNat (B - 8 * (c + 1 : ℤ)) :=
      sum_congr rfl fun t ht => by
        have hpos := (hsub t ht).2
        rw [ite_eq_left (by omega)]
        congr 2; omega
    rw [heq2]
    exact cmp_sub (sRawLoss_cmp b0 b1 B t0 t1 wt0 wt1 hi hw)
      (sRawLoss_cmp (b0 - 3 * (c + 1 : ℤ)) b1 (B - 8 * (c + 1 : ℤ)) a b wt0 wt1 (!hi)
        fun t ht => hw t (hsub t ht).1)

theorem sRawPrefix_cmp (b0 b1 B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * rawPrefix (b0 + b1 * t).toNat B)
      (sRawPrefix b0 b1 B t0 t1 wt0 wt1 hi) := by
  unfold sRawPrefix
  let lo : ℤ := if B < 0 then 0 else B / 3 + 1
  have hlo_nn : 0 ≤ lo := by
    dsimp only [lo]; split_ifs with hB
    · exact le_rfl
    · have := Int.ediv_nonneg (show 0 ≤ B by omega) (by decide : (0 : ℤ) ≤ 3); omega
  have hlo_eq : lo.toNat = (if B < 0 then 0 else (B / 3 + 1).toNat) := by
    dsimp only [lo]; split_ifs <;> rfl
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) * rawPrefix (b0 + b1 * t).toNat B)
    (b0 - (lo + 1)) b1 t0 t1 (fun t _ hle => by
      unfold rawPrefix; dsimp only; rw [← hlo_eq, ite_eq_left (by omega), mul_zero])
  rcases hcl : clipPos (b0 - (lo + 1)) b1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  have hcl' : clipPos (b0 - ((if B < 0 then 0 else B / 3 + 1) + 1)) b1 t0 t1 = (a, b) := hcl
  rw [hcl']
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := b0 - (lo + 1)) (e1 := b1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have hwa : ∀ t ∈ Ico a b, 0 ≤ wt0 + wt1 * (t : ℤ) := fun t ht => hw t (hsub t ht).1
    have hbl : ∀ t ∈ Ico a b, lo + 1 < b0 + b1 * (t : ℤ) := fun t ht => by
      have := (hsub t ht).2; linarith
    have heq : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * rawPrefix (b0 + b1 * t).toNat B =
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * Pz (b0 + b1 * t)) -
          Pz (lo + 1) * (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) -
          Fz lo * (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * ((b0 - 1 - lo) + b1 * t))) -
        ((∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 2 (B + 1) lo.toNat (b0 - 1 + b1 * t).toNat) -
          (∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 2 (B - 2) lo.toNat (b0 - 1 + b1 * t).toNat)) +
        ((∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 5 (2 * B) lo.toNat (b0 - 1 + b1 * t).toNat) -
          (∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 5 (2 * B - 3) lo.toNat (b0 - 1 + b1 * t).toNat)) -
        ((∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 8 (3 * B - 2) lo.toNat (b0 - 1 + b1 * t).toNat) -
          (∑ t ∈ Ico a b,
            (wt0 + wt1 * (t : ℤ)) * dwprogF 8 (3 * B - 3) lo.toNat (b0 - 1 + b1 * t).toNat)) := by
      rw [mul_sum, mul_sum]; simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have hlt := hbl t ht
      unfold rawPrefix; dsimp only; rw [← hlo_eq, ite_eq_right (by omega)]
      rw [show (((b0 + b1 * t).toNat - 1 - lo.toNat : ℕ) : ℤ) = (b0 - 1 - lo) + b1 * t by omega,
          Int.toNat_of_nonneg (by omega : 0 ≤ b0 + b1 * t),
          Int.toNat_of_nonneg hlo_nn,
          show ((b0 + b1 * t).toNat - 1) = (b0 - 1 + b1 * t).toNat by omega,
          show ((lo.toNat + 1 : ℕ) : ℤ) = lo + 1 by omega]
      ring
    have hc1_nn : 0 ≤ ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) := sum_nonneg hwa
    have hc2_nn : 0 ≤ ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * ((b0 - 1 - lo) + b1 * t) :=
      sum_nonneg fun t ht => mul_nonneg (hwa t ht) (by have := hbl t ht; linarith)
    have hPb : cmp (!hi) (D * Pz (lo + 1))
        (if lo + 1 ≤ 0 then 0 else evalQ5 (if hi then qPlo else qPhi) (lo + 1)) := by
      rw [ite_eq_right (by omega : ¬(lo + 1 ≤ 0))]
      have hnz : ((lo + 1).toNat : ℤ) = lo + 1 := Int.toNat_of_nonneg (by omega)
      have ⟨h1, h2⟩ := P_bounds (lo + 1).toNat; rw [hnz] at h1 h2
      simp only [Pz, ite_eq_right (by omega : ¬(lo + 1 ≤ 0))]
      cases hi <;> simp [cmp, h1, h2]
    have hFb : cmp (!hi) (D * Fz lo)
        (if lo ≤ 0 then 0 else evalQ5 (if hi then qFlo else qFhi) lo) := by
      by_cases hl0 : lo ≤ 0
      · simp [Fz, hl0, cmp]
      · simp only [Fz, ite_eq_right hl0]
        have hnz : (lo.toNat : ℤ) = lo := Int.toNat_of_nonneg hlo_nn
        have ⟨h1, h2⟩ := F_bounds lo.toNat; rw [hnz] at h1 h2
        cases hi <;> simp [cmp, h1, h2]
    have hs1 := sum_Ico_lin_eq wt0 wt1 a b
    have hs2 := sum_Ico_quad_eq wt0 wt1 (b0 - 1 - lo) b1 a b
    have hPt := cmp_mul_nonneg hc1_nn hPb
    have hFt := cmp_mul_nonneg hc2_nn hFb
    rw [heq]; rw [mul_sub D, mul_add D, mul_sub D, mul_sub D, mul_sub D, mul_sub D]
    have hpart0 : cmp hi
        (D * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * Pz (b0 + b1 * t) -
          D * (Pz (lo + 1) * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) -
          D * (Fz lo * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * ((b0 - 1 - lo) + b1 * t)))
        (sP b0 b1 a b wt0 wt1 hi -
          (if lo + 1 ≤ 0 then 0 else evalQ5 (if hi then qPlo else qPhi) (lo + 1)) *
            ((wt0 + wt1 * (a : ℤ)) * (b - a : ℕ) +
              wt1 * ((b - a : ℕ) * ((b - a : ℕ) - 1) / 2)) -
          (if lo ≤ 0 then 0 else evalQ5 (if hi then qFlo else qFhi) lo) *
            ((wt0 + wt1 * (a : ℤ)) * (b0 - 1 - lo + b1 * (a : ℤ)) * (b - a : ℕ) +
              ((wt0 + wt1 * (a : ℤ)) * b1 + wt1 * (b0 - 1 - lo + b1 * (a : ℤ))) *
                ((b - a : ℕ) * ((b - a : ℕ) - 1) / 2) +
              wt1 * b1 * ((b - a : ℕ) * ((b - a : ℕ) - 1) * (2 * (b - a : ℕ) - 1) / 6))) := by
      have h1 := cmp_sub (cmp_sub (sP_cmp b0 b1 a b wt0 wt1 hi hwa) hPt) hFt
      dsimp only at hs1 hs2
      rw [show D * (Pz (lo + 1) * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) =
            (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ))) * (D * Pz (lo + 1)) by ring,
          show D * (Fz lo * ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * ((b0 - 1 - lo) + b1 * t)) =
            (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * ((b0 - 1 - lo) + b1 * t)) * (D * Fz lo) by ring,
          hs1, hs2]
      rw [hs1, hs2] at h1
      rw [mul_comm (if lo + 1 ≤ 0 then 0 else evalQ5 (if hi then qPlo else qPhi) (lo + 1)),
          mul_comm (if lo ≤ 0 then 0 else evalQ5 (if hi then qFlo else qFhi) lo)]
      exact h1
    refine cmp_sub (cmp_add (cmp_sub ?_ ?_) ?_) ?_
    · dsimp only [lo] at hpart0 ⊢; exact hpart0
    · exact cmp_sub
        (sDwprogF_cmp 2 (by decide) (B + 1) lo (b0 - 1) b1 a b wt0 wt1 (!hi) hlo_nn hwa)
        (by simpa only [Bool.not_not] using
          sDwprogF_cmp 2 (by decide) (B - 2) lo (b0 - 1) b1 a b wt0 wt1 hi hlo_nn hwa)
    · rw [mul_sub D]
      exact cmp_sub
        (sDwprogF_cmp 5 (by decide) (2 * B) lo (b0 - 1) b1 a b wt0 wt1 hi hlo_nn hwa)
        (sDwprogF_cmp 5 (by decide) (2 * B - 3) lo (b0 - 1) b1 a b wt0 wt1 (!hi) hlo_nn hwa)
    · rw [mul_sub D]
      exact cmp_sub
        (sDwprogF_cmp 8 (by decide) (3 * B - 2) lo (b0 - 1) b1 a b wt0 wt1 (!hi) hlo_nn hwa)
        (by simpa only [Bool.not_not] using
          sDwprogF_cmp 8 (by decide) (3 * B - 3) lo (b0 - 1) b1 a b wt0 wt1 hi hlo_nn hwa)

theorem sPrefix_cmp (b0 b1 : ℤ) (c : ℕ) (B : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * prefixFn (b0 + b1 * t).toNat c B)
      (sPrefix b0 b1 c B t0 t1 wt0 wt1 hi) := by
  unfold sPrefix; dsimp only
  have hsp : ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * prefixFn (b0 + b1 * t).toNat c B =
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * rawPrefix (b0 + b1 * t).toNat B) -
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        if 3 * (c + 1) < (b0 + b1 * t).toNat then
          rawPrefix ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun t _ => ?_; unfold prefixFn; ring
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) *
      if 3 * (c + 1) < (b0 + b1 * t).toNat then
        rawPrefix ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0)
    (b0 - 3 * (c + 1 : ℤ)) b1 t0 t1 (fun t _ hle => by
      rw [ite_eq_right (by omega), mul_zero])
  rcases hcl : clipPos (b0 - 3 * (c + 1 : ℤ)) b1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hsp, hf, mul_sub]
  by_cases hba : b ≤ a
  · simp only [ite_eq_left hba, Ico_eq_empty_of_le hba, sum_empty, mul_zero, sub_zero]
    exact sRawPrefix_cmp b0 b1 B t0 t1 wt0 wt1 hi hw
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := b0 - 3 * (c + 1 : ℤ)) (e1 := b1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq2 : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
        (if 3 * (c + 1) < (b0 + b1 * t).toNat then
          rawPrefix ((b0 + b1 * t).toNat - 3 * (c + 1)) (B - 8 * (c + 1 : ℤ)) else 0) =
        ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
          rawPrefix (b0 - 3 * (c + 1 : ℤ) + b1 * t).toNat (B - 8 * (c + 1 : ℤ)) :=
      sum_congr rfl fun t ht => by
        have hpos := (hsub t ht).2
        rw [ite_eq_left (by omega)]
        congr 2; omega
    rw [heq2]
    exact cmp_sub (sRawPrefix_cmp b0 b1 B t0 t1 wt0 wt1 hi hw)
      (sRawPrefix_cmp (b0 - 3 * (c + 1 : ℤ)) b1 (B - 8 * (c + 1 : ℤ)) a b wt0 wt1 (!hi)
        fun t ht => hw t (hsub t ht).1)

theorem sCount_cmp (fn : ℤ → ℤ → ℕ → ℕ → ℤ → ℤ → Bool → ℤ) (f : ℤ → ℤ)
    (hfn : ∀ (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool),
      (∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) →
      cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * f (a0 + a1 * t))
        (fn a0 a1 t0 t1 wt0 wt1 hi))
    (hf_np : ∀ x : ℤ, x ≤ 0 → f x = 0)
    (tc0 tc1 j0 j1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (htc : ∀ t ∈ Ico t0 t1, 0 ≤ tc0 + tc1 * t)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        countFn f (tc0 + tc1 * t) (j0 + j1 * t))
      (sCount fn tc0 tc1 j0 j1 t0 t1 wt0 wt1 hi) := by
  unfold sCount
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) * countFn f (tc0 + tc1 * t) (j0 + j1 * t))
    j0 j1 t0 t1 (fun t _ hle => by unfold countFn; rw [ite_eq_left hle, mul_zero])
  rcases hcl : clipPos j0 j1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := j0) (e1 := j1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have hwa : ∀ t ∈ Ico a b, 0 ≤ wt0 + wt1 * (t : ℤ) := fun t ht => hw t (hsub t ht).1
    let u0 := j0 - tc0 - 1; let u1 := j1 - tc1
    let w0 := u0 - tc0 - 2; let w1 := u1 - tc1
    have heq : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * countFn f (tc0 + tc1 * t) (j0 + j1 * t) =
        (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (j0 + j1 * t)) -
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (u0 + u1 * t)) +
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (u0 - 1 + u1 * t)) +
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (u0 - 2 + u1 * t))) +
        ((∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (w0 + w1 * t)) +
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (w0 - 1 + w1 * t)) +
          (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (w0 - 2 + w1 * t))) -
        (∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) * f (w0 - tc0 - 3 + (w1 - tc1) * t)) := by
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [countFn_eq_eight f hf_np (htc t (hsub t ht).1)]
      have e1 : j0 + j1 * t - (tc0 + tc1 * t) - 1 = u0 + u1 * t := by dsimp only [u0, u1]; ring
      have e2 : j0 + j1 * t - (tc0 + tc1 * t) - 2 = u0 - 1 + u1 * t := by dsimp only [u0, u1]; ring
      have e3 : j0 + j1 * t - (tc0 + tc1 * t) - 3 = u0 - 2 + u1 * t := by dsimp only [u0, u1]; ring
      have e4 : j0 + j1 * t - 2 * (tc0 + tc1 * t) - 3 = w0 + w1 * t := by
        dsimp only [w0, w1, u0, u1]; ring
      have e5 : j0 + j1 * t - 2 * (tc0 + tc1 * t) - 4 = w0 - 1 + w1 * t := by
        dsimp only [w0, w1, u0, u1]; ring
      have e6 : j0 + j1 * t - 2 * (tc0 + tc1 * t) - 5 = w0 - 2 + w1 * t := by
        dsimp only [w0, w1, u0, u1]; ring
      have e7 : j0 + j1 * t - 3 * (tc0 + tc1 * t) - 6 = w0 - tc0 - 3 + (w1 - tc1) * t := by
        dsimp only [w0, w1, u0, u1]; ring
      rw [e1, e2, e3, e4, e5, e6, e7]; ring
    rw [heq]; simp only [mul_sub, mul_add]
    exact cmp_sub
      (cmp_add
        (cmp_sub (hfn j0 j1 a b wt0 wt1 hi hwa)
          (cmp_add (cmp_add (hfn u0 u1 a b wt0 wt1 (!hi) hwa)
            (hfn (u0 - 1) u1 a b wt0 wt1 (!hi) hwa))
            (hfn (u0 - 2) u1 a b wt0 wt1 (!hi) hwa)))
        (cmp_add (cmp_add (hfn w0 w1 a b wt0 wt1 hi hwa)
          (hfn (w0 - 1) w1 a b wt0 wt1 hi hwa))
          (hfn (w0 - 2) w1 a b wt0 wt1 hi hwa)))
      (hfn (w0 - tc0 - 3) (w1 - tc1) a b wt0 wt1 (!hi) hwa)

theorem sCapped_cmp (fn : ℤ → ℤ → ℕ → ℕ → ℤ → ℤ → Bool → ℤ) (f : ℤ → ℤ)
    (hfn : ∀ (a0 a1 : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool),
      (∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) →
      cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * f (a0 + a1 * t))
        (fn a0 a1 t0 t1 wt0 wt1 hi))
    (hf_np : ∀ x : ℤ, x ≤ 0 → f x = 0)
    (tc0 tc1 j0 j1 c : ℤ) (t0 t1 : ℕ) (wt0 wt1 : ℤ) (hi : Bool)
    (htc : ∀ t ∈ Ico t0 t1, 0 ≤ tc0 + tc1 * t)
    (hw : ∀ t ∈ Ico t0 t1, 0 ≤ wt0 + wt1 * (t : ℤ)) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        cappedFn f (tc0 + tc1 * t) (j0 + j1 * t) c)
      (sCapped fn tc0 tc1 j0 j1 c t0 t1 wt0 wt1 hi) := by
  unfold sCapped; dsimp only
  have hsp : ∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
      cappedFn f (tc0 + tc1 * t) (j0 + j1 * t) c =
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) * countFn f (tc0 + tc1 * t) (j0 + j1 * t)) -
      (∑ t ∈ Ico t0 t1, (wt0 + wt1 * (t : ℤ)) *
        if tc0 + tc1 * t ≤ c then
          0 else countFn f (tc0 - c - 1 + tc1 * t) (j0 - 3 * (c + 1) + j1 * t)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun t _ => ?_
    unfold cappedFn
    by_cases h1 : tc0 + tc1 * t ≤ c
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]; ring
    · rw [ite_eq_right h1]
      by_cases h2 : j0 + j1 * t ≤ 3 * (c + 1)
      · rw [ite_eq_left (Or.inr h2), show countFn f (tc0 - c - 1 + tc1 * t)
            (j0 - 3 * (c + 1) + j1 * t) = 0 by unfold countFn; rw [ite_eq_left (by omega)]]; ring
      · rw [ite_eq_right (by omega : ¬(tc0 + tc1 * t ≤ c ∨ j0 + j1 * t ≤ 3 * (c + 1)))]
        rw [show tc0 + tc1 * t - c - 1 = tc0 - c - 1 + tc1 * t by ring,
            show j0 + j1 * t - 3 * (c + 1) = j0 - 3 * (c + 1) + j1 * t by ring]; ring
  have hf := clipPos_filter_sum
    (fun t => (wt0 + wt1 * (t : ℤ)) *
      if tc0 + tc1 * t ≤ c then
        0 else countFn f (tc0 - c - 1 + tc1 * t) (j0 - 3 * (c + 1) + j1 * t))
    (tc0 - c) tc1 t0 t1 (fun t _ hle => by rw [ite_eq_left (by linarith), mul_zero])
  rcases hcl : clipPos (tc0 - c) tc1 t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hsp, hf, mul_sub]
  by_cases hba : b ≤ a
  · simp only [ite_eq_left hba, Ico_eq_empty_of_le hba, sum_empty, mul_zero, sub_zero]
    exact sCount_cmp fn f hfn hf_np tc0 tc1 j0 j1 t0 t1 wt0 wt1 hi htc hw
  · rw [ite_eq_right hba]
    have hsub := clipPos_subset_Ico (e0 := tc0 - c) (e1 := tc1) (t0 := t0) (t1 := t1)
    rw [hcl] at hsub
    have heq2 : ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
        (if tc0 + tc1 * t ≤ c then
          0 else countFn f (tc0 - c - 1 + tc1 * t) (j0 - 3 * (c + 1) + j1 * t)) =
        ∑ t ∈ Ico a b, (wt0 + wt1 * (t : ℤ)) *
          countFn f (tc0 - c - 1 + tc1 * t) (j0 - 3 * (c + 1) + j1 * t) :=
      sum_congr rfl fun t ht => by
        rw [ite_eq_right (by have := (hsub t ht).2; linarith)]
    rw [heq2]
    exact cmp_sub (sCount_cmp fn f hfn hf_np tc0 tc1 j0 j1 t0 t1 wt0 wt1 hi htc hw)
      (sCount_cmp fn f hfn hf_np (tc0 - c - 1) tc1 (j0 - 3 * (c + 1)) j1 a b wt0 wt1 (!hi)
        (fun t ht => by have := (hsub t ht).2; linarith) (fun t ht => hw t (hsub t ht).1))

private theorem sP_cmp_one (a0 a1 : ℤ) (t0 t1 : ℕ) (hi : Bool) :
    cmp hi (D * ∑ t ∈ Ico t0 t1, Pz (a0 + a1 * t)) (sP a0 a1 t0 t1 1 0 hi) := by
  have := sP_cmp a0 a1 t0 t1 1 0 hi (fun _ _ => by simp)
  simpa only [one_mul, zero_mul, add_zero] using this

private theorem splitLe_sum_eq (f : ℕ → ℤ) (a0 a1 b0 b1 : ℤ) (t0 t1 : ℕ)
    (p1 p2 : ℕ × ℕ) (hs : splitLe a0 a1 b0 b1 t0 t1 = (p1, p2)) :
    ∑ t ∈ Ico t0 t1, f t = ∑ t ∈ Ico p1.1 p1.2, f t + ∑ t ∈ Ico p2.1 p2.2, f t := by
  have h := split_Ico_sum f a0 a1 b0 b1 (t0 := t0) (t1 := t1)
  unfold splitLe at hs h; dsimp only at h
  rcases Prod.mk.inj hs with ⟨h1, h2⟩
  rw [h1, h2] at h; exact h

theorem sOmitted_cmp (tc0 tc1 m T0 T1 lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool)
    (hlo : ∀ t ∈ Ico t0 t1, 0 ≤ lo0 + lo1 * t)
    (hhi : ∀ t ∈ Ico t0 t1, lo0 + lo1 * t ≤ hi0 + hi1 * t) :
    cmp hi (D * ∑ t ∈ Ico t0 t1,
        omittedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
      (sOmitted tc0 tc1 m T0 T1 lo0 lo1 hi0 hi1 t0 t1 hi) := by
  unfold sOmitted
  by_cases hle : t1 ≤ t0
  · simp [hle, cmp]
  rw [ite_eq_right hle]; dsimp only
  -- First term
  have hfirst_eq : ∀ (u0 u1 : ℕ) (a0 a1 : ℤ),
      (∀ t ∈ Ico u0 u1, t ∈ Ico t0 t1 ∧ 0 ≤ a0 + a1 * t ∧ lo0 + lo1 * t ≤ a0 + a1 * t ∧
        (a0 + a1 * t).toNat = max (lo0 + lo1 * t).toNat
          (if T0 + T1 * t ≤ tc0 + tc1 * t then 0 else ((T0 + T1 * t) - (tc0 + tc1 * t)).toNat)) →
      cmp hi (D * ∑ t ∈ Ico u0 u1,
        let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
        let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
        let av := max lv (if Tv ≤ tc then 0 else (Tv - tc).toNat)
        if hv ≤ lv then 0 else if hv ≤ av then 0 else if (hv : ℤ) ≤ tc + 1 then
          progF 4 (-3 * Tv) av hv
        else progF 4 (-3 * Tv) av hv
          - (progF 3 (-2 * Tv - tc - 1) av hv + progF 3 (-2 * Tv - tc - 2) av hv
            + progF 3 (-2 * Tv - tc - 3) av hv)
          + (progF 2 (-Tv - 2 * tc - 3) av hv + progF 2 (-Tv - 2 * tc - 4) av hv
            + progF 2 (-Tv - 2 * tc - 5) av hv)
          - (Pz ((hv : ℤ) - 3 * tc - 5) - Pz ((av : ℤ) - 3 * tc - 5)))
        (let (pa, pb) := clipPos (hi0 - a0) (hi1 - a1) u0 u1
         if pb ≤ pa then 0 else
           let (le, gt) := splitLe hi0 hi1 (tc0 + 1) tc1 pa pb
           (if le.2 ≤ le.1 then 0 else
             sIprogF 4 (-3 * T0) (-3 * T1) a0 a1 hi0 hi1 le.1 le.2 hi) +
           (if gt.2 ≤ gt.1 then 0 else
             sIprogF 4 (-3 * T0) (-3 * T1) a0 a1 hi0 hi1 gt.1 gt.2 hi
             - (sIprogF 3 (-2 * T0 - tc0 - 1) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi)
              + sIprogF 3 (-2 * T0 - tc0 - 2) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi)
              + sIprogF 3 (-2 * T0 - tc0 - 3) (-2 * T1 - tc1) a0 a1 hi0 hi1 gt.1 gt.2 (!hi))
             + (sIprogF 2 (-T0 - 2 * tc0 - 3) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi
              + sIprogF 2 (-T0 - 2 * tc0 - 4) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi
              + sIprogF 2 (-T0 - 2 * tc0 - 5) (-T1 - 2 * tc1) a0 a1 hi0 hi1 gt.1 gt.2 hi)
             - (sP (hi0 - 3 * tc0 - 5) (hi1 - 3 * tc1) gt.1 gt.2 1 0 (!hi)
              - sP (a0 - 3 * tc0 - 5) (a1 - 3 * tc1) gt.1 gt.2 1 0 hi))) := by
    intro u0 u1 a0 a1 hcond
    let fOm : ℕ → ℤ := fun t =>
      let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
      let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
      let av := max lv (if Tv ≤ tc then 0 else (Tv - tc).toNat)
      if hv ≤ lv then 0 else if hv ≤ av then 0 else if (hv : ℤ) ≤ tc + 1 then
        progF 4 (-3 * Tv) av hv
      else progF 4 (-3 * Tv) av hv
        - (progF 3 (-2 * Tv - tc - 1) av hv + progF 3 (-2 * Tv - tc - 2) av hv
          + progF 3 (-2 * Tv - tc - 3) av hv)
        + (progF 2 (-Tv - 2 * tc - 3) av hv + progF 2 (-Tv - 2 * tc - 4) av hv
          + progF 2 (-Tv - 2 * tc - 5) av hv)
        - (Pz ((hv : ℤ) - 3 * tc - 5) - Pz ((av : ℤ) - 3 * tc - 5))
    have hf := clipPos_filter_sum fOm (hi0 - a0) (hi1 - a1) u0 u1 (fun t ht hle => by
      obtain ⟨ht0, ha_nn, hlo_a, ha_eq⟩ := hcond t ht
      have hln := hlo t ht0
      have hhv : (hi0 + hi1 * t).toNat ≤ (a0 + a1 * t).toNat := by
        have : hi0 + hi1 * t ≤ a0 + a1 * t := by linarith
        omega
      dsimp only [fOm]
      rw [← ha_eq]
      by_cases h1 : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_left hhv])
    rcases hcl : clipPos (hi0 - a0) (hi1 - a1) u0 u1 with ⟨pa, pb⟩
    rw [hcl] at hf; dsimp only at hf ⊢; rw [show (∑ t ∈ Ico u0 u1, _) = ∑ t ∈ Ico pa pb, _ from hf]
    by_cases hpb : pb ≤ pa
    · simp only [ite_eq_left hpb, Ico_eq_empty_of_le hpb, sum_empty, mul_zero]
      cases hi <;> simp [cmp]
    rw [ite_eq_right hpb]
    have hsub := clipPos_subset_Ico (e0 := hi0 - a0) (e1 := hi1 - a1) (t0 := u0) (t1 := u1)
    rw [hcl] at hsub
    rcases hs : splitLe hi0 hi1 (tc0 + 1) tc1 pa pb with ⟨le, gt⟩
    have hsp := splitLe_prop hi0 hi1 (tc0 + 1) tc1 pa pb
    rw [hs] at hsp
    rw [splitLe_sum_eq _ hi0 hi1 (tc0 + 1) tc1 pa pb le gt hs, mul_add]
    refine cmp_add ?_ ?_
    · by_cases hle2 : le.2 ≤ le.1
      · simp [hle2, cmp]
      rw [ite_eq_right hle2]
      have hsum : ∑ t ∈ Ico le.1 le.2, fOm t = ∑ t ∈ Ico le.1 le.2,
          progF 4 (-3 * T0 + (-3 * T1) * t) (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat :=
        sum_congr rfl fun t ht => by
          obtain ⟨hu, hpos⟩ := hsub t (hsp.2.2.1 t ht)
          obtain ⟨ht0, ha_nn, hlo_a, ha_eq⟩ := hcond t hu
          have hln := hlo t ht0; have hh_le := hsp.1 t ht
          have hhi_gt : a0 + a1 * t < hi0 + hi1 * t := by linarith
          dsimp only [fOm]; rw [← ha_eq, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega : ((hi0 + hi1 * t).toNat : ℤ) ≤ tc0 + tc1 * t + 1)]
          congr 1; ring
      rw [hsum]; exact sIprogF_cmp_nn 4 (by decide) _ _ _ _ _ _ _ _ hi fun t ht =>
        (hcond t (hsub t (hsp.2.2.1 t ht)).1).2.1
    · by_cases hgt2 : gt.2 ≤ gt.1
      · simp [hgt2, cmp]
      rw [ite_eq_right hgt2]
      have ha_nn_gt : ∀ t ∈ Ico gt.1 gt.2, 0 ≤ a0 + a1 * t := fun t ht =>
        (hcond t (hsub t (hsp.2.2.2 t ht)).1).2.1
      have hsum : ∑ t ∈ Ico gt.1 gt.2, fOm t =
          (∑ t ∈ Ico gt.1 gt.2,
            progF 4 (-3 * T0 + (-3 * T1) * t) (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat) -
          ((∑ t ∈ Ico gt.1 gt.2,
            progF 3 (-2 * T0 - tc0 - 1 + (-2 * T1 - tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat) +
           (∑ t ∈ Ico gt.1 gt.2,
            progF 3 (-2 * T0 - tc0 - 2 + (-2 * T1 - tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat) +
           (∑ t ∈ Ico gt.1 gt.2,
            progF 3 (-2 * T0 - tc0 - 3 + (-2 * T1 - tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat)) +
          ((∑ t ∈ Ico gt.1 gt.2,
            progF 2 (-T0 - 2 * tc0 - 3 + (-T1 - 2 * tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat) +
           (∑ t ∈ Ico gt.1 gt.2,
            progF 2 (-T0 - 2 * tc0 - 4 + (-T1 - 2 * tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat) +
           (∑ t ∈ Ico gt.1 gt.2,
            progF 2 (-T0 - 2 * tc0 - 5 + (-T1 - 2 * tc1) * t)
              (a0 + a1 * t).toNat (hi0 + hi1 * t).toNat)) -
          ((∑ t ∈ Ico gt.1 gt.2, Pz ((hi0 - 3 * tc0 - 5) + (hi1 - 3 * tc1) * t)) -
           (∑ t ∈ Ico gt.1 gt.2, Pz ((a0 - 3 * tc0 - 5) + (a1 - 3 * tc1) * t))) := by
        simp only [← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨hu, hpos⟩ := hsub t (hsp.2.2.2 t ht)
        obtain ⟨ht0, ha_nn, hlo_a, ha_eq⟩ := hcond t hu
        have hln := hlo t ht0; have hh_gt := hsp.2.1 t ht
        have hhi_gt : a0 + a1 * t < hi0 + hi1 * t := by linarith
        dsimp only [fOm]; rw [← ha_eq, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega : ¬(((hi0 + hi1 * t).toNat : ℤ) ≤ tc0 + tc1 * t + 1)),
          Int.toNat_of_nonneg (by omega : 0 ≤ hi0 + hi1 * t), Int.toNat_of_nonneg ha_nn]
        have r1 : -3 * (T0 + T1 * t) = -3 * T0 + (-3 * T1) * t := by ring
        have r2 : -2 * (T0 + T1 * t) - (tc0 + tc1 * t) - 1 =
            -2 * T0 - tc0 - 1 + (-2 * T1 - tc1) * t := by ring
        have r3 : -2 * (T0 + T1 * t) - (tc0 + tc1 * t) - 2 =
            -2 * T0 - tc0 - 2 + (-2 * T1 - tc1) * t := by ring
        have r4 : -2 * (T0 + T1 * t) - (tc0 + tc1 * t) - 3 =
            -2 * T0 - tc0 - 3 + (-2 * T1 - tc1) * t := by ring
        have r5 : -(T0 + T1 * t) - 2 * (tc0 + tc1 * t) - 3 =
            -T0 - 2 * tc0 - 3 + (-T1 - 2 * tc1) * t := by ring
        have r6 : -(T0 + T1 * t) - 2 * (tc0 + tc1 * t) - 4 =
            -T0 - 2 * tc0 - 4 + (-T1 - 2 * tc1) * t := by ring
        have r7 : -(T0 + T1 * t) - 2 * (tc0 + tc1 * t) - 5 =
            -T0 - 2 * tc0 - 5 + (-T1 - 2 * tc1) * t := by ring
        have r8 : hi0 + hi1 * t - 3 * (tc0 + tc1 * t) - 5 =
            hi0 - 3 * tc0 - 5 + (hi1 - 3 * tc1) * t := by ring
        have r9 : a0 + a1 * t - 3 * (tc0 + tc1 * t) - 5 =
            a0 - 3 * tc0 - 5 + (a1 - 3 * tc1) * t := by ring
        rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]
      rw [hsum]; simp only [mul_sub, mul_add]
      exact cmp_sub
        (cmp_add
          (cmp_sub (sIprogF_cmp_nn 4 (by decide) _ _ _ _ _ _ _ _ hi ha_nn_gt)
            (cmp_add (cmp_add
              (sIprogF_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ (!hi) ha_nn_gt)
              (sIprogF_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ (!hi) ha_nn_gt))
              (sIprogF_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ (!hi) ha_nn_gt)))
          (cmp_add (cmp_add
            (sIprogF_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi ha_nn_gt)
            (sIprogF_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi ha_nn_gt))
            (sIprogF_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi ha_nn_gt)))
        (cmp_sub (sP_cmp_one (hi0 - 3 * tc0 - 5) (hi1 - 3 * tc1) gt.1 gt.2 (!hi))
          (by simpa only [Bool.not_not] using
            sP_cmp_one (a0 - 3 * tc0 - 5) (a1 - 3 * tc1) gt.1 gt.2 hi))
  -- Split exact omittedSumFn into first + G + H
  have hdecom : ∑ t ∈ Ico t0 t1,
      omittedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat =
      (∑ t ∈ Ico t0 t1,
        let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
        let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
        let av := max lv (if Tv ≤ tc then 0 else (Tv - tc).toNat)
        if hv ≤ lv then 0 else if hv ≤ av then 0 else if (hv : ℤ) ≤ tc + 1 then
          progF 4 (-3 * Tv) av hv
        else progF 4 (-3 * Tv) av hv
          - (progF 3 (-2 * Tv - tc - 1) av hv + progF 3 (-2 * Tv - tc - 2) av hv
            + progF 3 (-2 * Tv - tc - 3) av hv)
          + (progF 2 (-Tv - 2 * tc - 3) av hv + progF 2 (-Tv - 2 * tc - 4) av hv
            + progF 2 (-Tv - 2 * tc - 5) av hv)
          - (Pz ((hv : ℤ) - 3 * tc - 5) - Pz ((av : ℤ) - 3 * tc - 5))) +
      (∑ t ∈ Ico t0 t1,
        let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
        let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
        let rm := (4 * tc + 3 - m) / 2 + 1
        let mv := min hv (max lv (if rm ≤ 0 then 0 else rm.toNat))
        let cc := m - 4 * tc - 3
        if hv ≤ lv then 0 else
          progG 4 cc lv mv - progG 12 (cc - 8 * Tv) lv mv
          + progG 2 0 mv hv - progG 10 (-8 * Tv) mv hv) +
      (∑ t ∈ Ico t0 t1,
        let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
        let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
        if hv ≤ lv then 0 else -progH 1 (-tc - 1) lv hv + progH 3 (-tc - 1 - 2 * Tv) lv hv) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold omittedSumFn; dsimp only; split_ifs <;> ring
  rw [hdecom, mul_add, mul_add]
  refine cmp_add (cmp_add ?_ ?_) ?_
  · -- tFirst
    rcases hs : splitLe lo0 lo1 (T0 - tc0) (T1 - tc1) t0 t1 with ⟨p1, p2⟩
    have hsp := splitLe_prop lo0 lo1 (T0 - tc0) (T1 - tc1) t0 t1
    rw [hs] at hsp
    rw [splitLe_sum_eq _ lo0 lo1 (T0 - tc0) (T1 - tc1) t0 t1 p1 p2 hs, mul_add]
    refine cmp_add (hfirst_eq p1.1 p1.2 (T0 - tc0) (T1 - tc1) fun t ht => ?_)
      (hfirst_eq p2.1 p2.2 lo0 lo1 fun t ht => ?_)
    · have ht0 := hsp.2.2.1 t ht; have hle_ := hsp.1 t ht; have hln := hlo t ht0
      have hlin : lo0 + lo1 * t ≤ T0 + T1 * t - (tc0 + tc1 * t) := by linarith
      refine ⟨ht0, by linarith, by linarith, ?_⟩
      by_cases hT : T0 + T1 * t ≤ tc0 + tc1 * t
      · rw [ite_eq_left hT]; have : lo0 + lo1 * t = 0 := by linarith
        have : T0 - tc0 + (T1 - tc1) * t = 0 := by linarith
        omega
      · rw [ite_eq_right hT]
        have : (lo0 + lo1 * t).toNat ≤ (T0 + T1 * t - (tc0 + tc1 * t)).toNat := by omega
        rw [max_eq_right this]; congr 1; ring
    · have ht0 := hsp.2.2.2 t ht; have hgt_ := hsp.2.1 t ht; have hln := hlo t ht0
      have hlin : T0 + T1 * t - (tc0 + tc1 * t) < lo0 + lo1 * t := by linarith
      refine ⟨ht0, hln, le_rfl, ?_⟩
      by_cases hT : T0 + T1 * t ≤ tc0 + tc1 * t
      · rw [ite_eq_left hT]; omega
      · rw [ite_eq_right hT]
        have : (T0 + T1 * t - (tc0 + tc1 * t)).toNat ≤ (lo0 + lo1 * t).toNat := by omega
        exact (max_eq_left this).symm
  · -- tG
    let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
    have hrm_eq : ∀ t : ℕ, (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 = rm0 + rm1 * t := fun t => by
      dsimp only [rm0, rm1]
      rw [show 4 * (tc0 + tc1 * t) + 3 - m = (4 * tc0 + 3 - m) + 2 * (2 * tc1 * t) by ring,
          Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]; ring
    have hgOn : ∀ (u0 u1 : ℕ) (mx0 mx1 : ℤ),
        (∀ t ∈ Ico u0 u1, t ∈ Ico t0 t1 ∧ lo0 + lo1 * t ≤ mx0 + mx1 * t ∧
          (mx0 + mx1 * t).toNat = max (lo0 + lo1 * t).toNat
            (if (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 ≤ 0 then 0
             else ((4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1).toNat)) →
        cmp hi (D * ∑ t ∈ Ico u0 u1,
          let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
          let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
          let rm := (4 * tc + 3 - m) / 2 + 1
          let mv := min hv (max lv (if rm ≤ 0 then 0 else rm.toNat))
          let cc := m - 4 * tc - 3
          if hv ≤ lv then 0 else
            progG 4 cc lv mv - progG 12 (cc - 8 * Tv) lv mv
            + progG 2 0 mv hv - progG 10 (-8 * Tv) mv hv)
          (if u1 ≤ u0 then 0 else
            let (n1, n2) := splitLe hi0 hi1 mx0 mx1 u0 u1
            let go := fun (v0 v1 : ℕ) (md0 md1 : ℤ) =>
              if v1 ≤ v0 then 0 else
                let cc0 := m - 4 * tc0 - 3; let cc1 := -4 * tc1
                sIprogG 4 cc0 cc1 lo0 lo1 md0 md1 v0 v1 hi
                  - sIprogG 12 (cc0 - 8 * T0) (cc1 - 8 * T1) lo0 lo1 md0 md1 v0 v1 (!hi)
                  + sIprogG 2 0 0 md0 md1 hi0 hi1 v0 v1 hi
                  - sIprogG 10 (-8 * T0) (-8 * T1) md0 md1 hi0 hi1 v0 v1 (!hi)
            go n1.1 n1.2 hi0 hi1 + go n2.1 n2.2 mx0 mx1) := by
      intro u0 u1 mx0 mx1 hcond
      by_cases hu : u1 ≤ u0
      · simp [hu, cmp]
      rw [ite_eq_right hu]; dsimp only
      rcases hs : splitLe hi0 hi1 mx0 mx1 u0 u1 with ⟨n1, n2⟩
      have hsp := splitLe_prop hi0 hi1 mx0 mx1 u0 u1
      rw [hs] at hsp
      rw [splitLe_sum_eq _ hi0 hi1 mx0 mx1 u0 u1 n1 n2 hs, mul_add]
      have hgo : ∀ (v0 v1 : ℕ) (md0 md1 : ℤ),
          (∀ t ∈ Ico v0 v1, t ∈ Ico t0 t1 ∧ 0 ≤ md0 + md1 * t ∧
            (md0 + md1 * t).toNat = min (hi0 + hi1 * t).toNat
              (max (lo0 + lo1 * t).toNat
                (if (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 ≤ 0 then 0
                 else ((4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1).toNat))) →
          cmp hi (D * ∑ t ∈ Ico v0 v1,
            let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
            let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
            let rm := (4 * tc + 3 - m) / 2 + 1
            let mv := min hv (max lv (if rm ≤ 0 then 0 else rm.toNat))
            let cc := m - 4 * tc - 3
            if hv ≤ lv then 0 else
              progG 4 cc lv mv - progG 12 (cc - 8 * Tv) lv mv
              + progG 2 0 mv hv - progG 10 (-8 * Tv) mv hv)
            (if v1 ≤ v0 then 0 else
              let cc0 := m - 4 * tc0 - 3; let cc1 := -4 * tc1
              sIprogG 4 cc0 cc1 lo0 lo1 md0 md1 v0 v1 hi
                - sIprogG 12 (cc0 - 8 * T0) (cc1 - 8 * T1) lo0 lo1 md0 md1 v0 v1 (!hi)
                + sIprogG 2 0 0 md0 md1 hi0 hi1 v0 v1 hi
                - sIprogG 10 (-8 * T0) (-8 * T1) md0 md1 hi0 hi1 v0 v1 (!hi)) := by
        intro v0 v1 md0 md1 hvc
        by_cases hv : v1 ≤ v0
        · simp [hv, cmp]
        rw [ite_eq_right hv]; dsimp only
        have hsum : ∑ t ∈ Ico v0 v1,
            (let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
             let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
             let rm := (4 * tc + 3 - m) / 2 + 1
             let mv := min hv (max lv (if rm ≤ 0 then 0 else rm.toNat))
             let cc := m - 4 * tc - 3
             if hv ≤ lv then 0 else
               progG 4 cc lv mv - progG 12 (cc - 8 * Tv) lv mv
               + progG 2 0 mv hv - progG 10 (-8 * Tv) mv hv) =
            (∑ t ∈ Ico v0 v1, progG 4 ((m - 4 * tc0 - 3) + (-4 * tc1) * t)
              (lo0 + lo1 * t).toNat (md0 + md1 * t).toNat) -
            (∑ t ∈ Ico v0 v1, progG 12 ((m - 4 * tc0 - 3 - 8 * T0) + (-4 * tc1 - 8 * T1) * t)
              (lo0 + lo1 * t).toNat (md0 + md1 * t).toNat) +
            (∑ t ∈ Ico v0 v1, progG 2 (0 + 0 * t) (md0 + md1 * t).toNat (hi0 + hi1 * t).toNat) -
            (∑ t ∈ Ico v0 v1, progG 10 ((-8 * T0) + (-8 * T1) * t)
              (md0 + md1 * t).toNat (hi0 + hi1 * t).toNat) := by
          simp only [← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨ht0, hmd_nn, hmd_eq⟩ := hvc t ht
          rw [← hmd_eq]
          by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
          · rw [ite_eq_left hhl]
            have hle_eq : (hi0 + hi1 * t).toNat = (lo0 + lo1 * t).toNat := by
              have := hlo t ht0; have := hhi t ht0; omega
            have : (md0 + md1 * t).toNat = (lo0 + lo1 * t).toNat := by rw [hmd_eq]; omega
            simp [progG, this, hle_eq]
          · rw [ite_eq_right hhl]
            have r1 : m - 4 * (tc0 + tc1 * t) - 3 = m - 4 * tc0 - 3 + (-4 * tc1) * t := by ring
            have r2 : m - 4 * (tc0 + tc1 * t) - 3 - 8 * (T0 + T1 * t) =
                m - 4 * tc0 - 3 - 8 * T0 + (-4 * tc1 - 8 * T1) * t := by ring
            have r3 : -8 * (T0 + T1 * t) = -8 * T0 + (-8 * T1) * t := by ring
            simp only [zero_mul, add_zero, r1, r3]; ring
        rw [hsum]; simp only [mul_sub, mul_add]
        exact cmp_sub
          (cmp_add
            (cmp_sub
              (sIprogG_cmp_nn 4 (by decide) _ _ _ _ _ _ _ _ hi fun t ht => hlo t (hvc t ht).1)
              (sIprogG_cmp_nn 12 (by decide) _ _ _ _ _ _ _ _ (!hi) fun t ht => hlo t (hvc t ht).1))
            (sIprogG_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi fun t ht => (hvc t ht).2.1))
          (sIprogG_cmp_nn 10 (by decide) _ _ _ _ _ _ _ _ (!hi) fun t ht => (hvc t ht).2.1)
      refine cmp_add (hgo n1.1 n1.2 hi0 hi1 fun t ht => ?_) (hgo n2.1 n2.2 mx0 mx1 fun t ht => ?_)
      · obtain ⟨ht0, hlm, hmx⟩ := hcond t (hsp.2.2.1 t ht)
        have hln := hlo t ht0; have hh := hhi t ht0; have hhm := hsp.1 t ht
        exact ⟨ht0, by linarith, by rw [← hmx]; omega⟩
      · obtain ⟨ht0, hlm, hmx⟩ := hcond t (hsp.2.2.2 t ht)
        have hln := hlo t ht0; have hmh := hsp.2.1 t ht
        exact ⟨ht0, by linarith, by rw [← hmx]; omega⟩
    rcases hs : splitLe lo0 lo1 rm0 rm1 t0 t1 with ⟨m1, m2⟩
    have hsp := splitLe_prop lo0 lo1 rm0 rm1 t0 t1
    rw [hs] at hsp
    rw [splitLe_sum_eq _ lo0 lo1 rm0 rm1 t0 t1 m1 m2 hs, mul_add]
    refine cmp_add (hgOn m1.1 m1.2 rm0 rm1 fun t ht => ?_)
      (hgOn m2.1 m2.2 lo0 lo1 fun t ht => ?_)
    · have ht0 := hsp.2.2.1 t ht; have hlr := hsp.1 t ht; have hln := hlo t ht0
      have hre := hrm_eq t; exact ⟨ht0, by linarith, by rw [hre]; split_ifs <;> omega⟩
    · have ht0 := hsp.2.2.2 t ht; have hrl := hsp.2.1 t ht; have hln := hlo t ht0
      have hre := hrm_eq t; exact ⟨ht0, le_rfl, by rw [hre]; split_ifs <;> omega⟩
  · -- tH
    have hsum : ∑ t ∈ Ico t0 t1,
        (let lv := (lo0 + lo1 * t).toNat; let hv := (hi0 + hi1 * t).toNat
         let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
         if hv ≤ lv then 0 else -progH 1 (-tc - 1) lv hv + progH 3 (-tc - 1 - 2 * Tv) lv hv) =
        -(∑ t ∈ Ico t0 t1, progH 1 (-tc0 - 1 + (-tc1) * t)
            (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat) +
        (∑ t ∈ Ico t0 t1, progH 3 (-tc0 - 1 - 2 * T0 + (-tc1 - 2 * T1) * t)
            (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat) := by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      dsimp only
      by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
      · rw [ite_eq_left hhl]; simp [progH, hhl]
      · rw [ite_eq_right hhl]
        have r1 : -(tc0 + tc1 * t) - 1 = -tc0 - 1 + (-tc1) * t := by ring
        have r2 : -(tc0 + tc1 * t) - 1 - 2 * (T0 + T1 * t) =
            -tc0 - 1 - 2 * T0 + (-tc1 - 2 * T1) * t := by ring
        rw [r2, r1]
    rw [hsum, mul_add, mul_neg]
    exact cmp_add (cmp_neg (sIprogH_cmp_nn 1 (by decide) _ _ _ _ _ _ _ _ (!hi) hlo))
      (sIprogH_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ hi hlo)

set_option maxHeartbeats 2400000 in
theorem sDiscarded_cmp (tc0 tc1 m T0 T1 c lo0 lo1 hi0 hi1 : ℤ) (t0 t1 : ℕ) (hi : Bool)
    (htc : ∀ t ∈ Ico t0 t1, 0 ≤ tc0 + tc1 * t)
    (hlo : ∀ t ∈ Ico t0 t1, 0 ≤ lo0 + lo1 * t)
    (hc_nn : 0 ≤ c) (hdiv : (tc1 + T1) % 2 = 0) :
    cmp hi (D * ∑ t ∈ Ico t0 t1,
        discardedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) c
          (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
      (sDiscarded tc0 tc1 m T0 T1 c lo0 lo1 hi0 hi1 t0 t1 hi) := by
  unfold sDiscarded
  have hf := clipPos_filter_sum
    (fun t => discardedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) c
      (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
    (hi0 - lo0) (hi1 - lo1) t0 t1 (fun t ht hle => by
      have hln := hlo t ht
      have hle' : hi0 + hi1 * t ≤ lo0 + lo1 * t := by linarith
      unfold discardedSumFn; exact ite_eq_left (by omega))
  rcases hcl : clipPos (hi0 - lo0) (hi1 - lo1) t0 t1 with ⟨a, b⟩
  rw [hcl] at hf; dsimp only; rw [hf]
  by_cases hba : b ≤ a
  · simp [hba, cmp]
  rw [ite_eq_right hba]
  have hsub := clipPos_subset_Ico (e0 := hi0 - lo0) (e1 := hi1 - lo1) (t0 := t0) (t1 := t1)
  rw [hcl] at hsub
  have honSp : ∀ (v0 v1 : ℕ) (sp0 sp1 : ℤ),
      (∀ t ∈ Ico v0 v1, t ∈ Ico t0 t1 ∧ lo0 + lo1 * t ≤ sp0 + sp1 * t ∧
        sp0 + sp1 * t ≤ hi0 + hi1 * t ∧
        (sp0 + sp1 * t).toNat = min (hi0 + hi1 * t).toNat
          (max (lo0 + lo1 * t).toNat
            (if T0 + T1 * t ≤ c then 0 else ((T0 + T1 * t) - c).toNat))) →
      cmp hi (D * ∑ t ∈ Ico v0 v1,
        discardedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) c
          (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
        (if v1 ≤ v0 then 0 else
          let om := sOmitted tc0 tc1 m T0 T1 sp0 sp1 hi0 hi1 v0 v1 hi
          let (pa, pb) := clipPos (tc0 - c) tc1 v0 v1
          let sub := if pb ≤ pa then 0 else
            sCount sP (tc0 - c - 1) tc1 (hi0 - 3 * (c + 1)) hi1 pa pb 1 0 (!hi)
              - sCount sP (tc0 - c - 1) tc1 (sp0 - 3 * (c + 1)) sp1 pa pb 1 0 hi
          let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
          let (m1, m2) := splitLe lo0 lo1 rm0 rm1 v0 v1
          let gOn := fun (w0 w1 : ℕ) (mx20 mx21 : ℤ) =>
            if w1 ≤ w0 then 0 else
              let (n1, n2) := splitLe sp0 sp1 mx20 mx21 w0 w1
              let go := fun (q0 q1 : ℕ) (md0 md1 : ℤ) =>
                if q1 ≤ q0 then 0 else
                  let bb0 := m - 4 * tc0 - 3; let bb1 := -4 * tc1
                  sIprogG 4 bb0 bb1 lo0 lo1 md0 md1 q0 q1 hi
                    - sIprogG 4 (bb0 - 8 * (c + 1)) bb1 lo0 lo1 md0 md1 q0 q1 (!hi)
                    + sIprogG 2 0 0 md0 md1 sp0 sp1 q0 q1 hi
                    - sIprogG 2 (-8 * (c + 1)) 0 md0 md1 sp0 sp1 q0 q1 (!hi)
              go n1.1 n1.2 sp0 sp1 + go n2.1 n2.2 mx20 mx21
          let tG := gOn m1.1 m1.2 rm0 rm1 + gOn m2.1 m2.2 lo0 lo1
          let tH1 := -sIprogH 1 (-tc0 - 1) (-tc1) lo0 lo1 sp0 sp1 v0 v1 (!hi)
                     + sIprogH 1 (-tc0 - 1 - 2 * (c + 1)) (-tc1) lo0 lo1 sp0 sp1 v0 v1 hi
          let rt0 := (4 * tc0 + 4 * T0 + 4 * c + 3 - m) / 8 + 1
          let rt1 := (tc1 + T1) / 2
          let (w1, w2) := splitLe (tc0 + c + 3) tc1 rt0 rt1 v0 v1
          let hOn := fun (z0 z1 : ℕ) (mn0 mn1 : ℤ) =>
            if z1 ≤ z0 then 0 else
              let (y1, y2) := splitLe hi0 hi1 mn0 mn1 z0 z1
              let ho := fun (q0 q1 : ℕ) (tp0 tp1 : ℤ) =>
                if q1 ≤ q0 then 0 else
                  let (e1, e2) := splitLe tp0 tp1 sp0 sp1 q0 q1
                  let tTs := sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 tp0 tp1 e1.1 e1.2 hi
                           + sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 sp0 sp1 e2.1 e2.2 hi
                  tTs + sIprogH 2 (-T0 - 2 * c - 1) (-T1) sp0 sp1 tp0 tp1 q0 q1 hi
                      - sIprogH 3 (-2 * T0 - 2 * c - 1) (-2 * T1) lo0 lo1 tp0 tp1 q0 q1 (!hi)
              ho y1.1 y1.2 hi0 hi1 + ho y2.1 y2.2 mn0 mn1
          let tH2 := hOn w1.1 w1.2 (tc0 + c + 3) tc1 + hOn w2.1 w2.2 rt0 rt1
          om - sub + tG + tH1 + tH2) := by
    intro v0 v1 sp0 sp1 hvc
    by_cases hv : v1 ≤ v0
    · simp [hv, cmp]
    rw [ite_eq_right hv]; dsimp only
    have hsp_nn : ∀ t ∈ Ico v0 v1, 0 ≤ sp0 + sp1 * t := fun t ht => by
      have := hvc t ht; have := hlo t this.1; linarith
    have hlo_v : ∀ t ∈ Ico v0 v1, 0 ≤ lo0 + lo1 * t := fun t ht => hlo t (hvc t ht).1
    have hsp_hi : ∀ t ∈ Ico v0 v1, sp0 + sp1 * t ≤ hi0 + hi1 * t := fun t ht => (hvc t ht).2.2.1
    have hdec : ∑ t ∈ Ico v0 v1, discardedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) c
          (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat =
        (∑ t ∈ Ico v0 v1, omittedSumFn (tc0 + tc1 * t) m (T0 + T1 * t)
            (sp0 + sp1 * t).toNat (hi0 + hi1 * t).toNat) -
        (∑ t ∈ Ico v0 v1,
          let tc := tc0 + tc1 * t; let spv := (sp0 + sp1 * t).toNat
          let hv := (hi0 + hi1 * t).toNat
          if c < tc then
            countFn Pz (tc - c - 1) ((hv : ℤ) - 3 * (c + 1))
            - countFn Pz (tc - c - 1) ((spv : ℤ) - 3 * (c + 1))
          else 0) +
        (∑ t ∈ Ico v0 v1,
          let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
          let tc := tc0 + tc1 * t; let rm := (4 * tc + 3 - m) / 2 + 1
          let mv := min spv (max lv (if rm ≤ 0 then 0 else rm.toNat))
          let bb := m - 4 * tc - 3
          if (hi0 + hi1 * t).toNat ≤ lv then 0 else
            progG 4 bb lv mv - progG 4 (bb - 8 * (c + 1)) lv mv
            + progG 2 0 mv spv - progG 2 (-8 * (c + 1)) mv spv) +
        (∑ t ∈ Ico v0 v1,
          let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
          let tc := tc0 + tc1 * t
          if (hi0 + hi1 * t).toNat ≤ lv then 0 else
            -progH 1 (-tc - 1) lv spv + progH 1 (-tc - 1 - 2 * (c + 1)) lv spv) +
        (∑ t ∈ Ico v0 v1,
          let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
          let hv := (hi0 + hi1 * t).toNat; let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
          let rt := (4 * tc + 4 * Tv + 4 * c + 3 - m) / 8 + 1
          let tp1 := if tc + c + 3 ≤ 0 then 0 else (tc + c + 3).toNat
          let tp2 := if rt ≤ 0 then 0 else rt.toNat
          let tp := min hv (min tp1 tp2)
          if hv ≤ lv then 0 else
            progH 3 (-2 * Tv - c) lv (min tp spv)
            + progH 2 (-Tv - 2 * c - 1) spv tp
            - progH 3 (-2 * Tv - 2 * c - 1) lv tp) := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨ht0, hls, hsh, hspeq⟩ := hvc t ht
      unfold discardedSumFn; dsimp only; rw [← hspeq]
      by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
      · rw [ite_eq_left hhl]
        have hsp_eq : (sp0 + sp1 * t).toNat = (hi0 + hi1 * t).toNat := by
          have := hlo t ht0; have : sp0 + sp1 * t ≤ hi0 + hi1 * t := hsh; omega
        have hom0 : omittedSumFn (tc0 + tc1 * t) m (T0 + T1 * t)
            (sp0 + sp1 * t).toNat (hi0 + hi1 * t).toNat = 0 := by
          unfold omittedSumFn; simp [hsp_eq]
        rw [hom0, hsp_eq]; split_ifs <;> ring
      · rw [ite_eq_right hhl]; split_ifs <;> ring
    rw [hdec]; rw [mul_add D, mul_add D, mul_add D, mul_sub D]
    refine cmp_add (cmp_add (cmp_add (cmp_sub ?_ ?_) ?_) ?_) ?_
    · -- om
      exact sOmitted_cmp tc0 tc1 m T0 T1 sp0 sp1 hi0 hi1 v0 v1 hi hsp_nn hsp_hi
    · -- sub
      have hsf := clipPos_filter_sum
        (fun t =>
          if c < tc0 + tc1 * t then
            countFn Pz (tc0 + tc1 * t - c - 1) (((hi0 + hi1 * t).toNat : ℤ) - 3 * (c + 1))
            - countFn Pz (tc0 + tc1 * t - c - 1) (((sp0 + sp1 * t).toNat : ℤ) - 3 * (c + 1))
          else 0)
        (tc0 - c) tc1 v0 v1 (fun t _ hle => by
          exact ite_eq_right (by linarith))
      rcases hpc : clipPos (tc0 - c) tc1 v0 v1 with ⟨pa, pb⟩
      rw [hpc] at hsf; dsimp only; rw [hsf]
      by_cases hpb : pb ≤ pa
      · simp [hpb, cmp]
      rw [ite_eq_right hpb]
      have hps := clipPos_subset_Ico (e0 := tc0 - c) (e1 := tc1) (t0 := v0) (t1 := v1)
      rw [hpc] at hps
      have hsum : ∑ t ∈ Ico pa pb,
          (if c < tc0 + tc1 * t then
            countFn Pz (tc0 + tc1 * t - c - 1) (((hi0 + hi1 * t).toNat : ℤ) - 3 * (c + 1))
            - countFn Pz (tc0 + tc1 * t - c - 1) (((sp0 + sp1 * t).toNat : ℤ) - 3 * (c + 1))
          else 0) =
          (∑ t ∈ Ico pa pb, (1 + 0 * (t : ℤ)) *
            countFn Pz ((tc0 - c - 1) + tc1 * t) ((hi0 - 3 * (c + 1)) + hi1 * t)) -
          (∑ t ∈ Ico pa pb, (1 + 0 * (t : ℤ)) *
            countFn Pz ((tc0 - c - 1) + tc1 * t) ((sp0 - 3 * (c + 1)) + sp1 * t)) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
        obtain ⟨htv, hpos⟩ := hps t ht
        have hspt := hsp_nn t htv; have hht := hsp_hi t htv
        rw [ite_eq_left (by linarith)]
        rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg hspt]
        simp only [one_mul, zero_mul, add_zero]
        congr 1 <;> (congr 1 <;> ring)
      rw [hsum, mul_sub]
      have hsc2 := sCount_cmp sP Pz (fun _ _ _ _ _ _ _ hw => sP_cmp _ _ _ _ _ _ _ hw)
        (fun _ h => Pz_nonpos h) (tc0 - c - 1) tc1 (sp0 - 3 * (c + 1)) sp1 pa pb 1 0 hi
        (fun t ht => by have := (hps t ht).2; omega) (fun _ _ => by simp)
      exact cmp_sub
        (sCount_cmp sP Pz (fun _ _ _ _ _ _ _ hw => sP_cmp _ _ _ _ _ _ _ hw)
          (fun _ h => Pz_nonpos h) (tc0 - c - 1) tc1 (hi0 - 3 * (c + 1)) hi1 pa pb 1 0 (!hi)
          (fun t ht => by have := (hps t ht).2; omega) (fun _ _ => by simp))
        (by cases hi <;> exact hsc2)
    · -- tG
      let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
      have hrm_eq : ∀ t : ℕ, (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 = rm0 + rm1 * t := fun t => by
        dsimp only [rm0, rm1]
        rw [show 4 * (tc0 + tc1 * t) + 3 - m = (4 * tc0 + 3 - m) + 2 * (2 * tc1 * t) by ring,
            Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]; ring
      have hgOn : ∀ (w0 w1 : ℕ) (mx0 mx1 : ℤ),
          (∀ t ∈ Ico w0 w1, t ∈ Ico v0 v1 ∧ lo0 + lo1 * t ≤ mx0 + mx1 * t ∧
            (mx0 + mx1 * t).toNat = max (lo0 + lo1 * t).toNat
              (if (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 ≤ 0 then 0
               else ((4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1).toNat)) →
          cmp hi (D * ∑ t ∈ Ico w0 w1,
            let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
            let tc := tc0 + tc1 * t; let rm := (4 * tc + 3 - m) / 2 + 1
            let mv := min spv (max lv (if rm ≤ 0 then 0 else rm.toNat))
            let bb := m - 4 * tc - 3
            if (hi0 + hi1 * t).toNat ≤ lv then 0 else
              progG 4 bb lv mv - progG 4 (bb - 8 * (c + 1)) lv mv
              + progG 2 0 mv spv - progG 2 (-8 * (c + 1)) mv spv)
            (if w1 ≤ w0 then 0 else
              let (n1, n2) := splitLe sp0 sp1 mx0 mx1 w0 w1
              let go := fun (q0 q1 : ℕ) (md0 md1 : ℤ) =>
                if q1 ≤ q0 then 0 else
                  let bb0 := m - 4 * tc0 - 3; let bb1 := -4 * tc1
                  sIprogG 4 bb0 bb1 lo0 lo1 md0 md1 q0 q1 hi
                    - sIprogG 4 (bb0 - 8 * (c + 1)) bb1 lo0 lo1 md0 md1 q0 q1 (!hi)
                    + sIprogG 2 0 0 md0 md1 sp0 sp1 q0 q1 hi
                    - sIprogG 2 (-8 * (c + 1)) 0 md0 md1 sp0 sp1 q0 q1 (!hi)
              go n1.1 n1.2 sp0 sp1 + go n2.1 n2.2 mx0 mx1) := by
        intro w0 w1 mx0 mx1 hwc
        by_cases hw : w1 ≤ w0
        · simp [hw, cmp]
        rw [ite_eq_right hw]; dsimp only
        rcases hs : splitLe sp0 sp1 mx0 mx1 w0 w1 with ⟨n1, n2⟩
        have hsp := splitLe_prop sp0 sp1 mx0 mx1 w0 w1
        rw [hs] at hsp
        rw [splitLe_sum_eq _ sp0 sp1 mx0 mx1 w0 w1 n1 n2 hs, mul_add]
        have hgo : ∀ (q0 q1 : ℕ) (md0 md1 : ℤ),
            (∀ t ∈ Ico q0 q1, t ∈ Ico v0 v1 ∧ 0 ≤ md0 + md1 * t ∧
              (md0 + md1 * t).toNat = min (sp0 + sp1 * t).toNat
                (max (lo0 + lo1 * t).toNat
                  (if (4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1 ≤ 0 then 0
                   else ((4 * (tc0 + tc1 * t) + 3 - m) / 2 + 1).toNat))) →
            cmp hi (D * ∑ t ∈ Ico q0 q1,
              (let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
               let tc := tc0 + tc1 * t; let rm := (4 * tc + 3 - m) / 2 + 1
               let mv := min spv (max lv (if rm ≤ 0 then 0 else rm.toNat))
               let bb := m - 4 * tc - 3
               if (hi0 + hi1 * t).toNat ≤ lv then 0 else
                 progG 4 bb lv mv - progG 4 (bb - 8 * (c + 1)) lv mv
                 + progG 2 0 mv spv - progG 2 (-8 * (c + 1)) mv spv))
              (if q1 ≤ q0 then 0 else
                let bb0 := m - 4 * tc0 - 3; let bb1 := -4 * tc1
                sIprogG 4 bb0 bb1 lo0 lo1 md0 md1 q0 q1 hi
                  - sIprogG 4 (bb0 - 8 * (c + 1)) bb1 lo0 lo1 md0 md1 q0 q1 (!hi)
                  + sIprogG 2 0 0 md0 md1 sp0 sp1 q0 q1 hi
                  - sIprogG 2 (-8 * (c + 1)) 0 md0 md1 sp0 sp1 q0 q1 (!hi)) := by
          intro q0 q1 md0 md1 hqc
          by_cases hq : q1 ≤ q0
          · simp [hq, cmp]
          rw [ite_eq_right hq]; dsimp only
          have hsum : ∑ t ∈ Ico q0 q1,
              (let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
               let tc := tc0 + tc1 * t; let rm := (4 * tc + 3 - m) / 2 + 1
               let mv := min spv (max lv (if rm ≤ 0 then 0 else rm.toNat))
               let bb := m - 4 * tc - 3
               if (hi0 + hi1 * t).toNat ≤ lv then 0 else
                 progG 4 bb lv mv - progG 4 (bb - 8 * (c + 1)) lv mv
                 + progG 2 0 mv spv - progG 2 (-8 * (c + 1)) mv spv) =
              (∑ t ∈ Ico q0 q1, progG 4 ((m - 4 * tc0 - 3) + (-4 * tc1) * t)
                (lo0 + lo1 * t).toNat (md0 + md1 * t).toNat) -
              (∑ t ∈ Ico q0 q1, progG 4 ((m - 4 * tc0 - 3 - 8 * (c + 1)) + (-4 * tc1) * t)
                (lo0 + lo1 * t).toNat (md0 + md1 * t).toNat) +
              (∑ t ∈ Ico q0 q1, progG 2 (0 + 0 * t)
                (md0 + md1 * t).toNat (sp0 + sp1 * t).toNat) -
              (∑ t ∈ Ico q0 q1, progG 2 ((-8 * (c + 1)) + 0 * t)
                (md0 + md1 * t).toNat (sp0 + sp1 * t).toNat) := by
            simp only [← sum_sub_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun t ht => ?_
            obtain ⟨htv, hmd_nn, hmd_eq⟩ := hqc t ht
            rw [← hmd_eq]
            by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
            · rw [ite_eq_left hhl]
              have := hvc t htv; have := hlo_v t htv
              have heq1 : (sp0 + sp1 * t).toNat = (lo0 + lo1 * t).toNat := by omega
              have heq2 : (md0 + md1 * t).toNat = (lo0 + lo1 * t).toNat := by rw [hmd_eq]; omega
              simp [progG, heq1, heq2]
            · rw [ite_eq_right hhl]
              have r1 : m - 4 * (tc0 + tc1 * t) - 3 = m - 4 * tc0 - 3 + (-4 * tc1) * t := by ring
              have r2 : m - 4 * (tc0 + tc1 * t) - 3 - 8 * (c + 1) =
                  m - 4 * tc0 - 3 - 8 * (c + 1) + (-4 * tc1) * t := by ring
              simp only [zero_mul, add_zero]; rw [r2, r1]
          rw [hsum]; simp only [mul_sub, mul_add]
          exact cmp_sub
            (cmp_add
              (cmp_sub
                (sIprogG_cmp_nn 4 (by decide) _ _ _ _ _ _ _ _ hi fun t ht => hlo_v t (hqc t ht).1)
                (sIprogG_cmp_nn 4 (by decide) _ _ _ _ _ _ _ _ (!hi) fun t ht =>
                  hlo_v t (hqc t ht).1))
              (sIprogG_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi fun t ht => (hqc t ht).2.1))
            (sIprogG_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ (!hi) fun t ht => (hqc t ht).2.1)
        refine cmp_add (hgo n1.1 n1.2 sp0 sp1 fun t ht => ?_)
          (hgo n2.1 n2.2 mx0 mx1 fun t ht => ?_)
        · obtain ⟨htv, hlm, hmx⟩ := hwc t (hsp.2.2.1 t ht)
          have := hsp_nn t htv; have := hlo_v t htv; have := hsp.1 t ht
          exact ⟨htv, by linarith, by rw [← hmx]; omega⟩
        · obtain ⟨htv, hlm, hmx⟩ := hwc t (hsp.2.2.2 t ht)
          have := hlo_v t htv; have := hsp.2.1 t ht
          exact ⟨htv, by linarith, by rw [← hmx]; omega⟩
      rcases hs : splitLe lo0 lo1 rm0 rm1 v0 v1 with ⟨m1, m2⟩
      have hsp := splitLe_prop lo0 lo1 rm0 rm1 v0 v1
      rw [hs] at hsp
      rw [splitLe_sum_eq _ lo0 lo1 rm0 rm1 v0 v1 m1 m2 hs, mul_add]
      refine cmp_add (hgOn m1.1 m1.2 rm0 rm1 fun t ht => ?_)
        (hgOn m2.1 m2.2 lo0 lo1 fun t ht => ?_)
      · have htv := hsp.2.2.1 t ht; have hlr := hsp.1 t ht; have hlv := hlo_v t htv
        have hre := hrm_eq t
        refine ⟨htv, by linarith, ?_⟩
        rw [hre]; by_cases hpos : rm0 + rm1 * t ≤ 0
        · rw [ite_eq_left hpos]; omega
        · rw [ite_eq_right hpos]; omega
      · have htv := hsp.2.2.2 t ht; have hrl := hsp.2.1 t ht; have hlv := hlo_v t htv
        have hre := hrm_eq t
        refine ⟨htv, le_rfl, ?_⟩
        rw [hre]; by_cases hpos : rm0 + rm1 * t ≤ 0
        · rw [ite_eq_left hpos]; simp
        · rw [ite_eq_right hpos]; omega
    · -- tH1
      have hsum : ∑ t ∈ Ico v0 v1,
          (let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
           let tc := tc0 + tc1 * t
           if (hi0 + hi1 * t).toNat ≤ lv then 0 else
             -progH 1 (-tc - 1) lv spv + progH 1 (-tc - 1 - 2 * (c + 1)) lv spv) =
          -(∑ t ∈ Ico v0 v1, progH 1 (-tc0 - 1 + (-tc1) * t)
              (lo0 + lo1 * t).toNat (sp0 + sp1 * t).toNat) +
          (∑ t ∈ Ico v0 v1, progH 1 (-tc0 - 1 - 2 * (c + 1) + (-tc1) * t)
              (lo0 + lo1 * t).toNat (sp0 + sp1 * t).toNat) := by
        rw [← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        dsimp only
        by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
        · rw [ite_eq_left hhl]
          have := hvc t ht; have := hlo_v t ht
          simp [progH, show (sp0 + sp1 * t).toNat = (lo0 + lo1 * t).toNat by omega]
        · rw [ite_eq_right hhl]
          have r1 : -(tc0 + tc1 * t) - 1 = -tc0 - 1 + (-tc1) * t := by ring
          have r2 : -(tc0 + tc1 * t) - 1 - 2 * (c + 1) =
              -tc0 - 1 - 2 * (c + 1) + (-tc1) * t := by ring
          rw [r2, r1]
      rw [hsum, mul_add, mul_neg]
      exact cmp_add (cmp_neg (sIprogH_cmp_nn 1 (by decide) _ _ _ _ _ _ _ _ (!hi) hlo_v))
        (sIprogH_cmp_nn 1 (by decide) _ _ _ _ _ _ _ _ hi hlo_v)
    · -- tH2
      let rt0 := (4 * tc0 + 4 * T0 + 4 * c + 3 - m) / 8 + 1
      let rt1 := (tc1 + T1) / 2
      have hrt_eq : ∀ t : ℕ, (4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) + 4 * c + 3 - m) / 8 + 1 =
          rt0 + rt1 * t := fun t => by
        dsimp only [rt0, rt1]
        have hq : 4 * (tc1 + T1) = 8 * ((tc1 + T1) / 2) := by
          have := Int.mul_ediv_add_emod (tc1 + T1) 2; omega
        rw [show 4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) + 4 * c + 3 - m =
            (4 * tc0 + 4 * T0 + 4 * c + 3 - m) + 8 * (((tc1 + T1) / 2) * t) by
              have hqt : 4 * (tc1 + T1) * t = 8 * (((tc1 + T1) / 2) * t) := by
                rw [show 4 * (tc1 + T1) * t = (4 * (tc1 + T1)) * t by ring, hq]; ring
              linarith,
            Int.add_mul_ediv_left _ _ (by decide : (8 : ℤ) ≠ 0)]; ring
      have hOn : ∀ (z0 z1 : ℕ) (mn0 mn1 : ℤ),
          (∀ t ∈ Ico z0 z1, t ∈ Ico v0 v1 ∧
            (mn0 + mn1 * t).toNat = min
              (if tc0 + tc1 * t + c + 3 ≤ 0 then 0 else (tc0 + tc1 * t + c + 3).toNat)
              (if (4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) + 4 * c + 3 - m) / 8 + 1 ≤ 0 then 0
               else ((4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) + 4 * c + 3 - m) / 8 + 1).toNat)) →
          cmp hi (D * ∑ t ∈ Ico z0 z1,
            let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
            let hv := (hi0 + hi1 * t).toNat; let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
            let rt := (4 * tc + 4 * Tv + 4 * c + 3 - m) / 8 + 1
            let tp1 := if tc + c + 3 ≤ 0 then 0 else (tc + c + 3).toNat
            let tp2 := if rt ≤ 0 then 0 else rt.toNat
            let tp := min hv (min tp1 tp2)
            if hv ≤ lv then 0 else
              progH 3 (-2 * Tv - c) lv (min tp spv)
              + progH 2 (-Tv - 2 * c - 1) spv tp
              - progH 3 (-2 * Tv - 2 * c - 1) lv tp)
            (if z1 ≤ z0 then 0 else
              let (y1, y2) := splitLe hi0 hi1 mn0 mn1 z0 z1
              let ho := fun (q0 q1 : ℕ) (tp0 tp1 : ℤ) =>
                if q1 ≤ q0 then 0 else
                  let (e1, e2) := splitLe tp0 tp1 sp0 sp1 q0 q1
                  let tTs := sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 tp0 tp1 e1.1 e1.2 hi
                           + sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 sp0 sp1 e2.1 e2.2 hi
                  tTs + sIprogH 2 (-T0 - 2 * c - 1) (-T1) sp0 sp1 tp0 tp1 q0 q1 hi
                      - sIprogH 3 (-2 * T0 - 2 * c - 1) (-2 * T1) lo0 lo1 tp0 tp1 q0 q1 (!hi)
              ho y1.1 y1.2 hi0 hi1 + ho y2.1 y2.2 mn0 mn1) := by
        intro z0 z1 mn0 mn1 hzc
        by_cases hz : z1 ≤ z0
        · simp [hz, cmp]
        rw [ite_eq_right hz]; dsimp only
        rcases hs : splitLe hi0 hi1 mn0 mn1 z0 z1 with ⟨y1, y2⟩
        have hsp := splitLe_prop hi0 hi1 mn0 mn1 z0 z1
        rw [hs] at hsp
        rw [splitLe_sum_eq _ hi0 hi1 mn0 mn1 z0 z1 y1 y2 hs, mul_add]
        have ho : ∀ (q0 q1 : ℕ) (tp0 tp1 : ℤ),
            (∀ t ∈ Ico q0 q1, t ∈ Ico v0 v1 ∧
              (tp0 + tp1 * t).toNat = min (hi0 + hi1 * t).toNat
                (min (if tc0 + tc1 * t + c + 3 ≤ 0 then 0 else (tc0 + tc1 * t + c + 3).toNat)
                  (if (4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) + 4 * c + 3 - m) / 8 + 1 ≤ 0 then 0
                   else ((4 * (tc0 + tc1 * t) + 4 * (T0 + T1 * t) +
                     4 * c + 3 - m) / 8 + 1).toNat))) →
            cmp hi (D * ∑ t ∈ Ico q0 q1,
              (let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
               let hv := (hi0 + hi1 * t).toNat; let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
               let rt := (4 * tc + 4 * Tv + 4 * c + 3 - m) / 8 + 1
               let tp1 := if tc + c + 3 ≤ 0 then 0 else (tc + c + 3).toNat
               let tp2 := if rt ≤ 0 then 0 else rt.toNat
               let tp := min hv (min tp1 tp2)
               if hv ≤ lv then 0 else
                 progH 3 (-2 * Tv - c) lv (min tp spv)
                 + progH 2 (-Tv - 2 * c - 1) spv tp
                 - progH 3 (-2 * Tv - 2 * c - 1) lv tp))
              (if q1 ≤ q0 then 0 else
                let (e1, e2) := splitLe tp0 tp1 sp0 sp1 q0 q1
                let tTs := sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 tp0 tp1 e1.1 e1.2 hi
                         + sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 sp0 sp1 e2.1 e2.2 hi
                tTs + sIprogH 2 (-T0 - 2 * c - 1) (-T1) sp0 sp1 tp0 tp1 q0 q1 hi
                    - sIprogH 3 (-2 * T0 - 2 * c - 1) (-2 * T1) lo0 lo1 tp0 tp1 q0 q1 (!hi)) := by
          intro q0 q1 tp0 tp1 hqc
          by_cases hq : q1 ≤ q0
          · simp [hq, cmp]
          rw [ite_eq_right hq]; dsimp only
          have hsum : ∑ t ∈ Ico q0 q1,
              (let lv := (lo0 + lo1 * t).toNat; let spv := (sp0 + sp1 * t).toNat
               let hv := (hi0 + hi1 * t).toNat; let tc := tc0 + tc1 * t; let Tv := T0 + T1 * t
               let rt := (4 * tc + 4 * Tv + 4 * c + 3 - m) / 8 + 1
               let tp1 := if tc + c + 3 ≤ 0 then 0 else (tc + c + 3).toNat
               let tp2 := if rt ≤ 0 then 0 else rt.toNat
               let tp := min hv (min tp1 tp2)
               if hv ≤ lv then 0 else
                 progH 3 (-2 * Tv - c) lv (min tp spv)
                 + progH 2 (-Tv - 2 * c - 1) spv tp
                 - progH 3 (-2 * Tv - 2 * c - 1) lv tp) =
              (∑ t ∈ Ico q0 q1, progH 3 (-2 * T0 - c + (-2 * T1) * t)
                (lo0 + lo1 * t).toNat (min (tp0 + tp1 * t).toNat (sp0 + sp1 * t).toNat)) +
              (∑ t ∈ Ico q0 q1, progH 2 (-T0 - 2 * c - 1 + (-T1) * t)
                (sp0 + sp1 * t).toNat (tp0 + tp1 * t).toNat) -
              (∑ t ∈ Ico q0 q1, progH 3 (-2 * T0 - 2 * c - 1 + (-2 * T1) * t)
                (lo0 + lo1 * t).toNat (tp0 + tp1 * t).toNat) := by
            simp only [← sum_sub_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun t ht => ?_
            obtain ⟨htv, htp⟩ := hqc t ht
            rw [← htp]
            by_cases hhl : (hi0 + hi1 * t).toNat ≤ (lo0 + lo1 * t).toNat
            · rw [ite_eq_left hhl]
              have := hvc t htv; have := hlo_v t htv
              have heq1 : (sp0 + sp1 * t).toNat = (lo0 + lo1 * t).toNat := by omega
              have heq2 : (tp0 + tp1 * t).toNat ≤ (lo0 + lo1 * t).toNat := by rw [htp]; omega
              simp [progH, heq1, heq2]
            · rw [ite_eq_right hhl]
              have r1 : -2 * (T0 + T1 * t) - c = -2 * T0 - c + (-2 * T1) * t := by ring
              have r2 : -(T0 + T1 * t) - 2 * c - 1 = -T0 - 2 * c - 1 + (-T1) * t := by ring
              have r3 : -2 * (T0 + T1 * t) - 2 * c - 1 =
                  -2 * T0 - 2 * c - 1 + (-2 * T1) * t := by ring
              rw [r1, r2, r3]
          rw [hsum, mul_sub, mul_add]
          refine cmp_sub (cmp_add ?_ ?_) ?_
          · rw [split_Ico_sum _ tp0 tp1 sp0 sp1, mul_add]
            have hse := splitLe_prop tp0 tp1 sp0 sp1 q0 q1
            rcases he : splitLe tp0 tp1 sp0 sp1 q0 q1 with ⟨e1, e2⟩
            rw [he] at hse
            unfold splitLe at he; rcases Prod.mk.inj he with ⟨he1, he2⟩
            rw [he1, he2]
            refine cmp_add ?_ ?_
            · have hm : ∑ t ∈ Ico e1.1 e1.2, progH 3 (-2 * T0 - c + (-2 * T1) * t)
                  (lo0 + lo1 * t).toNat (min (tp0 + tp1 * t).toNat (sp0 + sp1 * t).toNat) =
                  ∑ t ∈ Ico e1.1 e1.2, progH 3 (-2 * T0 - c + (-2 * T1) * t)
                    (lo0 + lo1 * t).toNat (tp0 + tp1 * t).toNat :=
                sum_congr rfl fun t ht => by
                  have hle_ := hse.1 t ht
                  rw [min_eq_left (by omega)]
              rw [hm]; exact sIprogH_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ hi fun t ht =>
                hlo_v t (hqc t (hse.2.2.1 t ht)).1
            · have hm : ∑ t ∈ Ico e2.1 e2.2, progH 3 (-2 * T0 - c + (-2 * T1) * t)
                  (lo0 + lo1 * t).toNat (min (tp0 + tp1 * t).toNat (sp0 + sp1 * t).toNat) =
                  ∑ t ∈ Ico e2.1 e2.2, progH 3 (-2 * T0 - c + (-2 * T1) * t)
                    (lo0 + lo1 * t).toNat (sp0 + sp1 * t).toNat :=
                sum_congr rfl fun t ht => by
                  have hlt_ := hse.2.1 t ht
                  have hs_nn := hsp_nn t (hqc t (hse.2.2.2 t ht)).1
                  rw [min_eq_right (by omega)]
              rw [hm]; exact sIprogH_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ hi fun t ht =>
                hlo_v t (hqc t (hse.2.2.2 t ht)).1
          · exact sIprogH_cmp_nn 2 (by decide) _ _ _ _ _ _ _ _ hi fun t ht =>
              hsp_nn t (hqc t ht).1
          · exact sIprogH_cmp_nn 3 (by decide) _ _ _ _ _ _ _ _ (!hi) fun t ht =>
              hlo_v t (hqc t ht).1
        refine cmp_add (ho y1.1 y1.2 hi0 hi1 fun t ht => ?_)
          (ho y2.1 y2.2 mn0 mn1 fun t ht => ?_)
        · obtain ⟨htv, hmn⟩ := hzc t (hsp.2.2.1 t ht)
          have := hsp.1 t ht; have := hsp_nn t htv; have := hsp_hi t htv
          have hmn_nn : 0 ≤ mn0 + mn1 * t := by
            have : (0 : ℤ) ≤ (mn0 + mn1 * t).toNat := Int.natCast_nonneg _; omega
          exact ⟨htv, by rw [← hmn]; omega⟩
        · obtain ⟨htv, hmn⟩ := hzc t (hsp.2.2.2 t ht)
          have := hsp.2.1 t ht; exact ⟨htv, by rw [← hmn]; omega⟩
      rcases hs : splitLe (tc0 + c + 3) tc1 rt0 rt1 v0 v1 with ⟨w1, w2⟩
      have hsp := splitLe_prop (tc0 + c + 3) tc1 rt0 rt1 v0 v1
      rw [hs] at hsp
      rw [splitLe_sum_eq _ (tc0 + c + 3) tc1 rt0 rt1 v0 v1 w1 w2 hs, mul_add]
      refine cmp_add (hOn w1.1 w1.2 (tc0 + c + 3) tc1 fun t ht => ?_)
        (hOn w2.1 w2.2 rt0 rt1 fun t ht => ?_)
      · have htv := hsp.2.2.1 t ht; have hle_ := hsp.1 t ht
        have := htc t (hvc t htv).1; have hre := hrt_eq t
        exact ⟨htv, by rw [hre]; split_ifs <;> omega⟩
      · have htv := hsp.2.2.2 t ht; have hlt_ := hsp.2.1 t ht
        have := htc t (hvc t htv).1; have hre := hrt_eq t
        exact ⟨htv, by rw [hre]; split_ifs <;> omega⟩
  rcases hs : splitLe lo0 lo1 (T0 - c) T1 a b with ⟨x1, x2⟩
  have hsp := splitLe_prop lo0 lo1 (T0 - c) T1 a b
  rw [hs] at hsp
  rw [splitLe_sum_eq _ lo0 lo1 (T0 - c) T1 a b x1 x2 hs, mul_add]
  have honMx : ∀ (u0 u1 : ℕ) (mx0 mx1 : ℤ),
      (∀ t ∈ Ico u0 u1, t ∈ Ico t0 t1 ∧ lo0 + lo1 * t ≤ hi0 + hi1 * t ∧
        lo0 + lo1 * t ≤ mx0 + mx1 * t ∧
        (mx0 + mx1 * t).toNat = max (lo0 + lo1 * t).toNat
          (if T0 + T1 * t ≤ c then 0 else ((T0 + T1 * t) - c).toNat)) →
      cmp hi (D * ∑ t ∈ Ico u0 u1,
        discardedSumFn (tc0 + tc1 * t) m (T0 + T1 * t) c
          (lo0 + lo1 * t).toNat (hi0 + hi1 * t).toNat)
        (if u1 ≤ u0 then 0 else
          let (s1, s2) := splitLe hi0 hi1 mx0 mx1 u0 u1
          let onSp := fun (v0 v1 : ℕ) (sp0 sp1 : ℤ) =>
            if v1 ≤ v0 then 0
            else
              let om := sOmitted tc0 tc1 m T0 T1 sp0 sp1 hi0 hi1 v0 v1 hi
              let (pa, pb) := clipPos (tc0 - c) tc1 v0 v1
              let sub := if pb ≤ pa then 0 else
                sCount sP (tc0 - c - 1) tc1 (hi0 - 3 * (c + 1)) hi1 pa pb 1 0 (!hi)
                  - sCount sP (tc0 - c - 1) tc1 (sp0 - 3 * (c + 1)) sp1 pa pb 1 0 hi
              let rm0 := (4 * tc0 + 3 - m) / 2 + 1; let rm1 := 2 * tc1
              let (m1, m2) := splitLe lo0 lo1 rm0 rm1 v0 v1
              let gOn := fun (w0 w1 : ℕ) (mx20 mx21 : ℤ) =>
                if w1 ≤ w0 then 0
                else
                  let (n1, n2) := splitLe sp0 sp1 mx20 mx21 w0 w1
                  let go := fun (q0 q1 : ℕ) (md0 md1 : ℤ) =>
                    if q1 ≤ q0 then 0
                    else
                      let bb0 := m - 4 * tc0 - 3; let bb1 := -4 * tc1
                      sIprogG 4 bb0 bb1 lo0 lo1 md0 md1 q0 q1 hi
                        - sIprogG 4 (bb0 - 8 * (c + 1)) bb1 lo0 lo1 md0 md1 q0 q1 (!hi)
                        + sIprogG 2 0 0 md0 md1 sp0 sp1 q0 q1 hi
                        - sIprogG 2 (-8 * (c + 1)) 0 md0 md1 sp0 sp1 q0 q1 (!hi)
                  go n1.1 n1.2 sp0 sp1 + go n2.1 n2.2 mx20 mx21
              let tG := gOn m1.1 m1.2 rm0 rm1 + gOn m2.1 m2.2 lo0 lo1
              let tH1 := -sIprogH 1 (-tc0 - 1) (-tc1) lo0 lo1 sp0 sp1 v0 v1 (!hi)
                         + sIprogH 1 (-tc0 - 1 - 2 * (c + 1)) (-tc1) lo0 lo1 sp0 sp1 v0 v1 hi
              let rt0 := (4 * tc0 + 4 * T0 + 4 * c + 3 - m) / 8 + 1
              let rt1 := (tc1 + T1) / 2
              let (w1, w2) := splitLe (tc0 + c + 3) tc1 rt0 rt1 v0 v1
              let hOn := fun (z0 z1 : ℕ) (mn0 mn1 : ℤ) =>
                if z1 ≤ z0 then 0
                else
                  let (y1, y2) := splitLe hi0 hi1 mn0 mn1 z0 z1
                  let ho := fun (q0 q1 : ℕ) (tp0 tp1 : ℤ) =>
                    if q1 ≤ q0 then 0
                    else
                      let (e1, e2) := splitLe tp0 tp1 sp0 sp1 q0 q1
                      let tTs := sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 tp0 tp1 e1.1 e1.2 hi
                               + sIprogH 3 (-2 * T0 - c) (-2 * T1) lo0 lo1 sp0 sp1 e2.1 e2.2 hi
                      tTs + sIprogH 2 (-T0 - 2 * c - 1) (-T1) sp0 sp1 tp0 tp1 q0 q1 hi
                          - sIprogH 3 (-2 * T0 - 2 * c - 1) (-2 * T1) lo0 lo1 tp0 tp1 q0 q1 (!hi)
                  ho y1.1 y1.2 hi0 hi1 + ho y2.1 y2.2 mn0 mn1
              let tH2 := hOn w1.1 w1.2 (tc0 + c + 3) tc1 + hOn w2.1 w2.2 rt0 rt1
              om - sub + tG + tH1 + tH2
          onSp s1.1 s1.2 hi0 hi1 + onSp s2.1 s2.2 mx0 mx1) := by
    intro u0 u1 mx0 mx1 huc
    by_cases hu : u1 ≤ u0
    · simp [hu, cmp]
    rw [ite_eq_right hu]; dsimp only
    rw [split_Ico_sum _ hi0 hi1 mx0 mx1, mul_add]
    have hsp2 := splitLe_prop hi0 hi1 mx0 mx1 u0 u1
    rcases hs2 : splitLe hi0 hi1 mx0 mx1 u0 u1 with ⟨s1, s2⟩
    rw [hs2] at hsp2
    unfold splitLe at hs2; rcases Prod.mk.inj hs2 with ⟨hs2a, hs2b⟩
    rw [hs2a, hs2b]
    refine cmp_add (honSp s1.1 s1.2 hi0 hi1 fun t ht => ?_)
      (honSp s2.1 s2.2 mx0 mx1 fun t ht => ?_)
    · obtain ⟨ht0, hlh, hlm, hmx⟩ := huc t (hsp2.2.2.1 t ht)
      have := hlo t ht0; have := hsp2.1 t ht
      exact ⟨ht0, by linarith, le_rfl, by rw [← hmx]; omega⟩
    · obtain ⟨ht0, hlh, hlm, hmx⟩ := huc t (hsp2.2.2.2 t ht)
      have := hlo t ht0; have := hsp2.2.1 t ht
      exact ⟨ht0, hlm, le_of_lt (by linarith), by rw [← hmx]; omega⟩
  refine cmp_add (honMx x1.1 x1.2 (T0 - c) T1 fun t ht => ?_)
    (honMx x2.1 x2.2 lo0 lo1 fun t ht => ?_)
  · obtain ⟨ht0, hpos⟩ := hsub t (hsp.2.2.1 t ht); have hle_ := hsp.1 t ht; have := hlo t ht0
    exact ⟨ht0, by linarith, hle_, by split_ifs <;> omega⟩
  · obtain ⟨ht0, hpos⟩ := hsub t (hsp.2.2.2 t ht); have hlt_ := hsp.2.1 t ht; have := hlo t ht0
    exact ⟨ht0, by linarith, le_rfl, by split_ifs <;> omega⟩

/-- Exact layer-rank upper bound for any valid split `hi`. -/
def layerRankBound (m W c B t hi : ℕ) : ℤ :=
  let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
  let At : ℤ := cappedFn Fz t b c - lossFn b c B
  let T : ℤ := (b : ℤ) - (m : ℤ) + (t : ℤ)
  let first : ℕ := max 1 (if t + 1 ≤ m then 0 else t + 1 - m)
  let M : ℕ := (m + (hi : ℤ) - (t : ℤ)).toNat
  cappedFn Pz t M c - prefixFn M c B
    - discardedSumFn t m T c first hi
    + ((b - hi : ℕ) : ℤ) * At - cappedFn Pz t b c + prefixFn b c B
    - prefixFn first c B + cappedFn Pz t hi c

/-- Soundness of `sumLayerSegEM` over any residue-class progression `u + r + 24 * k`. -/
theorem sumLayerSegEM_ge (m W c B : ℕ) (bConst fstConst : Bool) (u w a0 p : ℕ)
    (hb : ∀ r ∈ range (min 24 (w - u)), ∀ k ∈ range ((w - 1 - (u + r)) / 24 + 1),
      (if bConst then W + 1 else (B + u + r) / 3 + 1 + 8 * k) =
        min (W + 1) ((B + (u + r + 24 * k)) / 3 + 1))
    (hfst : ∀ r ∈ range (min 24 (w - u)), ∀ k ∈ range ((w - 1 - (u + r)) / 24 + 1),
      (if fstConst then (1 : ℤ) else (u + r : ℤ) - m + 1 + 24 * k) =
        (max 1 (if u + r + 24 * k + 1 ≤ m then 0 else u + r + 24 * k + 1 - m) : ℕ))
    (hm_pos : ∀ r ∈ range (min 24 (w - u)), ∀ k ∈ range ((w - 1 - (u + r)) / 24 + 1),
      0 ≤ (m : ℤ) + (a0 + (p * r) / 24 : ℕ) + p * k - (u + r + 24 * k : ℕ))
    (hhi_le_b : ∀ r ∈ range (min 24 (w - u)), ∀ k ∈ range ((w - 1 - (u + r)) / 24 + 1),
      a0 + (p * r) / 24 + p * k ≤ min (W + 1) ((B + (u + r + 24 * k)) / 3 + 1)) :
    D * ∑ t ∈ Ico u w,
      layerRankBound m W c B t (a0 + (p * (t - u)) / 24) ≤
      sumLayerSegEM m W c B bConst fstConst u w a0 p := by
  unfold sumLayerSegEM
  by_cases hwu : w ≤ u
  · simp [hwu]
  rw [ite_eq_right hwu, sumRangeZ_eq, zero_add]
  have hpart : ∑ t ∈ Ico u w, layerRankBound m W c B t (a0 + (p * (t - u)) / 24) =
      ∑ r ∈ range (min 24 (w - u)),
        ∑ k ∈ range ((w - 1 - (u + r)) / 24 + 1),
          layerRankBound m W c B (u + r + 24 * k) (a0 + (p * r) / 24 + p * k) := by
    rw [sum_sigma']
    refine sum_nbij (fun t => ⟨(t - u) % 24, (t - u) / 24⟩) ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_Ico, mem_sigma, mem_range] at ht ⊢; omega
    · intro t1 h1 t2 h2 he
      simp only [mem_coe, mem_Ico] at h1 h2
      have h1' := congrArg Sigma.fst he; have h2' := congrArg Sigma.snd he
      dsimp only at h1' h2'; omega
    · rintro ⟨r, k⟩ hp; simp only [mem_coe, mem_sigma, mem_range] at hp
      have hur : u + r < w := by omega
      have hdiv := Nat.div_add_mod (w - 1 - (u + r)) 24
      refine ⟨u + r + 24 * k, ?_,
        Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩
      simp only [mem_coe, mem_Ico]; omega
    · intro t ht; simp only [mem_Ico] at ht
      have hdiv := Nat.div_add_mod (t - u) 24
      congr 1
      · dsimp only; omega
      · dsimp only
        have hp : p * (t - u) = p * ((t - u) % 24) + (p * ((t - u) / 24)) * 24 := by
          calc p * (t - u) = p * ((t - u) % 24 + 24 * ((t - u) / 24)) := by
                rw [Nat.mod_add_div (t - u) 24]
            _ = p * ((t - u) % 24) + (p * ((t - u) / 24)) * 24 := by ring
        rw [hp, Nat.add_mul_div_right _ _ (by decide : 0 < 24)]; ring
  rw [hpart, mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  dsimp only
  let ts : ℤ := (u + r : ℕ)
  let cnt := (w - 1 - (u + r)) / 24 + 1
  let b0 : ℤ := if bConst then (W + 1 : ℕ) else ((B + u + r) / 3 + 1 : ℕ)
  let b1 : ℤ := if bConst then 0 else 8
  let f0 : ℤ := if fstConst then 1 else ts - (m : ℤ) + 1
  let f1 : ℤ := if fstConst then 0 else 24
  let h0 : ℤ := (a0 + (p * r) / 24 : ℕ)
  let h1 : ℤ := p
  let T0 : ℤ := b0 - (m : ℤ) + ts
  let T1 : ℤ := b1 + 24
  let M0 : ℤ := (m : ℤ) + h0 - ts
  let M1 : ℤ := h1 - 24
  have hbe : ∀ k ∈ range cnt, b0 + b1 * k = (min (W + 1) ((B + (u + r + 24 * k)) / 3 + 1) : ℕ) := by
    intro k hk; have := hb r hr k hk
    dsimp only [b0, b1]
    cases bConst <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> omega
  have hfe : ∀ k ∈ range cnt, f0 + f1 * k =
      (max 1 (if u + r + 24 * k + 1 ≤ m then 0 else u + r + 24 * k + 1 - m) : ℕ) := by
    intro k hk; have := hfst r hr k hk
    dsimp only [f0, f1, ts]; cases fstConst <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · push_cast at this ⊢; linarith
    · simpa using this
  have hsum_eq : ∑ k ∈ range cnt,
        layerRankBound m W c B (u + r + 24 * k) (a0 + (p * r) / 24 + p * k) =
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * cappedFn Pz (ts + 24 * k) (M0 + M1 * k) c) -
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * prefixFn (M0 + M1 * k).toNat c B) -
      (∑ k ∈ Ico 0 cnt, discardedSumFn (ts + 24 * k) m (T0 + T1 * k) c
        (f0 + f1 * k).toNat (h0 + h1 * k).toNat) +
      ((∑ k ∈ Ico 0 cnt, ((b0 - h0) + (b1 - h1) * k) *
          cappedFn Fz (ts + 24 * k) (b0 + b1 * k) c) -
        (∑ k ∈ Ico 0 cnt, ((b0 - h0) + (b1 - h1) * k) *
          lossFn (b0 + b1 * k).toNat c B)) -
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * cappedFn Pz (ts + 24 * k) (b0 + b1 * k) c) +
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * prefixFn (b0 + b1 * k).toNat c B) -
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * prefixFn (f0 + f1 * k).toNat c B) +
      (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * cappedFn Pz (ts + 24 * k) (h0 + h1 * k) c) := by
    rw [Nat.Ico_zero_eq_range]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hb_k := hbe k hk; have hf_k := hfe k hk
    have hf_kn : (f0 + f1 * k).toNat =
        max 1 (if u + r + 24 * k + 1 ≤ m then 0 else u + r + 24 * k + 1 - m) := by omega
    have hm_k := hm_pos r hr k hk
    unfold layerRankBound; dsimp only
    rw [← hb_k, ← hf_kn]
    have htk : ((u + r + 24 * k : ℕ) : ℤ) = ts + 24 * k := by dsimp only [ts]; push_cast; ring
    have hhk : ((a0 + (p * r) / 24 + p * k : ℕ) : ℤ) = h0 + h1 * k := by
      dsimp only [h0, h1]; push_cast; ring
    have hMk : (m : ℤ) + (a0 + (p * r) / 24 + p * k : ℕ) - (u + r + 24 * k : ℕ) =
        M0 + M1 * k := by dsimp only [M0, M1]; rw [htk, hhk]; ring
    have hTk : (b0 + b1 * k) - (m : ℤ) + (ts + 24 * k) = T0 + T1 * k := by
      dsimp only [T0, T1]; ring
    have hle_bk : h0 + h1 * k ≤ b0 + b1 * k := by
      rw [hbe k hk]; have := hhi_le_b r hr k hk; dsimp only [h0, h1]; exact_mod_cast this
    have hb_nn : 0 ≤ b0 + b1 * k := by rw [hb_k]; exact Int.natCast_nonneg _
    have hh_nn : 0 ≤ h0 + h1 * k := by dsimp only [h0, h1]; omega
    rw [hMk, htk, hhk, hTk,
        show min (W + 1) ((B + (u + r + 24 * k)) / 3 + 1) = (b0 + b1 * k).toNat by omega,
        show a0 + (p * r) / 24 + p * k = (h0 + h1 * k).toNat by omega,
        Int.ofNat_sub (by omega : (h0 + h1 * k).toNat ≤ (b0 + b1 * k).toNat),
        Int.toNat_of_nonneg hb_nn, Int.toNat_of_nonneg hh_nn,
        show (b0 + b1 * k) - (h0 + h1 * k) = (b0 - h0) + (b1 - h1) * k by ring,
        Int.toNat_of_nonneg (by rw [← hMk]; linarith : 0 ≤ M0 + M1 * k)]
    simp only [one_mul, zero_mul, add_zero]; ring
  rw [hsum_eq]; simp only [mul_add, mul_sub]
  have hts_nn : ∀ k ∈ Ico 0 cnt, 0 ≤ ts + 24 * k := fun _ _ => by dsimp only [ts]; omega
  have hf_nn : ∀ k ∈ Ico 0 cnt, 0 ≤ f0 + f1 * k := fun k hk => by
    rw [hfe k (by rwa [Nat.Ico_zero_eq_range] at hk)]; exact Int.natCast_nonneg _
  have hdiv : (24 + T1) % 2 = 0 := by dsimp only [T1, b1]; cases bConst <;> decide
  have hw_bh : ∀ k ∈ Ico 0 cnt, 0 ≤ (b0 - h0) + (b1 - h1) * k := fun k hk => by
    have hk' : k ∈ range cnt := by rwa [Nat.Ico_zero_eq_range] at hk
    have hb_k := hbe k hk'; have hle_k := hhi_le_b r hr k hk'
    have h1 : h0 + h1 * k ≤ b0 + b1 * k := by
      rw [hb_k]; dsimp only [h0, h1]; exact_mod_cast hle_k
    linarith
  have hc1 := sCapped_cmp sP Pz (fun _ _ _ _ _ _ _ hw => sP_cmp _ _ _ _ _ _ _ hw)
    (fun _ h => Pz_nonpos h) ts 24 M0 M1 c 0 cnt 1 0 true hts_nn (fun _ _ => by simp)
  have hc2 := sPrefix_cmp M0 M1 c B 0 cnt 1 0 false (fun _ _ => by simp)
  have hc3 := sDiscarded_cmp ts 24 m T0 T1 c f0 f1 h0 h1 0 cnt false hts_nn hf_nn
    (Int.natCast_nonneg c) hdiv
  have hc4 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
    (fun _ h => Fz_nonpos h) ts 24 b0 b1 c 0 cnt (b0 - h0) (b1 - h1) true hts_nn hw_bh
  have hc5 := sLoss_cmp b0 b1 c B 0 cnt (b0 - h0) (b1 - h1) false hw_bh
  have hc6 := sCapped_cmp sP Pz (fun _ _ _ _ _ _ _ hw => sP_cmp _ _ _ _ _ _ _ hw)
    (fun _ h => Pz_nonpos h) ts 24 b0 b1 c 0 cnt 1 0 false hts_nn (fun _ _ => by simp)
  have hc7 := sPrefix_cmp b0 b1 c B 0 cnt 1 0 true (fun _ _ => by simp)
  have hc8 := sPrefix_cmp f0 f1 c B 0 cnt 1 0 false (fun _ _ => by simp)
  have hc9 := sCapped_cmp sP Pz (fun _ _ _ _ _ _ _ hw => sP_cmp _ _ _ _ _ _ _ hw)
    (fun _ h => Pz_nonpos h) ts 24 h0 h1 c 0 cnt 1 0 true hts_nn (fun _ _ => by simp)
  simp only [cmp, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9
  linarith

theorem sumPreEM_ge (m W c B tT : ℕ) (hB : B ≤ 3 * W + 3) (htT : tT ≤ m) :
    D * (∑ t ∈ range tT,
      (let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
       let At : ℤ := cappedFn Fz t b c - lossFn b c B
       ((m : ℤ) - t) * At)) ≤
      sumPreEM m W c B tT := by
  unfold sumPreEM
  by_cases ht0 : tT = 0
  · simp [ht0]
  rw [ite_eq_right ht0]; dsimp only
  let tB := min tT (3 * W + 3 - B)
  have hsp : ∀ f : ℕ → ℤ, ∑ t ∈ range tT, f t = ∑ t ∈ range tB, f t + ∑ t ∈ Ico tB tT, f t :=
    fun f => by
      rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_range, mem_Ico] at h1 h2; omega)]
      congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  rw [hsp, mul_add]; refine add_le_add ?_ ?_
  · rw [sumRangeZ_eq, zero_add]
    have hpart : ∑ t ∈ range tB,
          (let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
           let At : ℤ := cappedFn Fz t b c - lossFn b c B
           ((m : ℤ) - t) * At) =
        ∑ r ∈ range (min 3 tB),
          ∑ k ∈ range ((tB - 1 - r) / 3 + 1),
            (let t := r + 3 * k; let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
             let At : ℤ := cappedFn Fz t b c - lossFn b c B
             ((m : ℤ) - t) * At) := by
      rw [sum_sigma']
      refine sum_nbij (fun t => ⟨t % 3, t / 3⟩) ?_ ?_ ?_ ?_
      · intro t ht; simp only [mem_range, mem_sigma] at ht ⊢; omega
      · intro t1 h1 t2 h2 he
        have h1' := congrArg Sigma.fst he; have h2' := congrArg Sigma.snd he
        dsimp only at h1' h2'; omega
      · rintro ⟨r, k⟩ hp; simp only [mem_coe, mem_sigma, mem_range] at hp
        have hrt : r < tB := by omega
        have hdiv := Nat.div_add_mod (tB - 1 - r) 3
        exact ⟨r + 3 * k, by simp only [mem_coe, mem_range]; omega,
          Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩
      · intro t _; dsimp only; rw [Nat.mod_add_div t 3]
    rw [hpart, mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    let cnt := (tB - 1 - r) / 3 + 1
    let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
    have hsum_eq : ∑ k ∈ range cnt,
          (let t := r + 3 * k; let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
           let At : ℤ := cappedFn Fz t b c - lossFn b c B
           ((m : ℤ) - t) * At) =
        (∑ k ∈ Ico 0 cnt, (((m : ℤ) - r) + (-3) * k) * cappedFn Fz (r + 3 * k) (b0 + 1 * k) c) -
        (∑ k ∈ Ico 0 cnt, (((m : ℤ) - r) + (-3) * k) * lossFn (b0 + 1 * k).toNat c B) := by
      rw [Nat.Ico_zero_eq_range]; simp only [← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk hr
      have hb_eq : min (W + 1) ((B + (r + 3 * k)) / 3 + 1) = (b0 + 1 * k).toNat := by
        dsimp only [b0]; omega
      rw [hb_eq, Int.toNat_of_nonneg (by dsimp only [b0]; omega)]
      push_cast; ring
    have hw : ∀ k ∈ Ico 0 cnt, 0 ≤ ((m : ℤ) - r) + (-3) * (k : ℤ) := fun k hk => by
      simp only [mem_Ico] at hk; simp only [mem_range] at hr
      have hdiv := Nat.div_add_mod (tB - 1 - r) 3
      omega
    rw [hsum_eq, mul_sub]
    have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
      (fun _ h => Fz_nonpos h) r 3 b0 1 c 0 cnt ((m : ℤ) - r) (-3) true (fun _ _ => by omega) hw
    have h2 := sLoss_cmp b0 1 c B 0 cnt ((m : ℤ) - r) (-3) false hw
    simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
  · by_cases hle : tT ≤ tB
    · rw [ite_eq_left hle, Ico_eq_empty_of_le hle, sum_empty, mul_zero]
    rw [ite_eq_right hle]
    let b0 : ℤ := (W + 1 : ℕ)
    have hsum_eq : ∑ t ∈ Ico tB tT,
          (let b : ℕ := min (W + 1) ((B + t) / 3 + 1)
           let At : ℤ := cappedFn Fz t b c - lossFn b c B
           ((m : ℤ) - t) * At) =
        (∑ t ∈ Ico tB tT, ((m : ℤ) + (-1) * (t : ℤ)) * cappedFn Fz (0 + 1 * t) (b0 + 0 * t) c) -
        (∑ t ∈ Ico tB tT, ((m : ℤ) + (-1) * (t : ℤ)) * lossFn (b0 + 0 * t).toNat c B) := by
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      simp only [mem_Ico] at ht
      have hb_eq : min (W + 1) ((B + t) / 3 + 1) = W + 1 := by omega
      dsimp only [b0]; rw [hb_eq]; simp only [zero_mul, add_zero, one_mul, Int.toNat_natCast]; ring
    have hw : ∀ t ∈ Ico tB tT, 0 ≤ (m : ℤ) + (-1) * (t : ℤ) := fun t ht => by
      simp only [mem_Ico] at ht; omega
    rw [hsum_eq, mul_sub]
    have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
      (fun _ h => Fz_nonpos h) 0 1 b0 0 c tB tT (m : ℤ) (-1) true (fun _ _ => by omega) hw
    have h2 := sLoss_cmp b0 0 c B tB tT (m : ℤ) (-1) false hw
    simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith

theorem sumSourceEM_bounds (W v c B : ℕ) (hB : B ≤ 3 * W + 3) :
    let res := sumSourceEM W v c B
    res.1 ≤ D * ∑ t ∈ range (v + 1),
      (let b := min (W + 1) ((B + t) / 3 + 1); cappedFn Fz t b c - lossFn b c B) ∧
    D * ∑ t ∈ range (v + 1),
      (let b := min (W + 1) ((B + t) / 3 + 1); (t : ℤ) * (cappedFn Fz t b c - lossFn b c B)) ≤
      res.2 := by
  unfold sumSourceEM; dsimp only
  let tCut := min (v + 1) (3 * W + 3 - B)
  have hsp : ∀ f : ℕ → ℤ,
      ∑ t ∈ range (v + 1), f t = ∑ t ∈ range tCut, f t + ∑ t ∈ Ico tCut (v + 1), f t :=
    fun f => by
      rw [← sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_range, mem_Ico] at h1 h2; omega)]
      congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  have hmod : ∀ f : ℕ → ℤ, ∑ t ∈ range tCut, f t =
      ∑ r ∈ range (min 3 tCut), ∑ k ∈ range ((tCut - 1 - r) / 3 + 1), f (r + 3 * k) := fun f => by
    rw [sum_sigma']
    refine sum_nbij (fun t => ⟨t % 3, t / 3⟩) ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_range, mem_sigma] at ht ⊢; omega
    · intro t1 _ t2 _ he
      have h1' := congrArg Sigma.fst he; have h2' := congrArg Sigma.snd he
      dsimp only at h1' h2'; omega
    · rintro ⟨r, k⟩ hp; simp only [mem_coe, mem_sigma, mem_range] at hp
      have hrt : r < tCut := by omega
      have hdiv := Nat.div_add_mod (tCut - 1 - r) 3
      exact ⟨r + 3 * k, by simp only [mem_coe, mem_range]; omega,
        Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩
    · intro t _; congr 1; dsimp only; have := Nat.div_add_mod t 3; omega
  constructor
  · rw [hsp, mul_add]; refine add_le_add ?_ ?_
    · rw [sumRangeZ_eq, zero_add, hmod, mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
      let cnt := (tCut - 1 - r) / 3 + 1; let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
      have he : ∑ k ∈ range cnt,
            (let t := r + 3 * k; let b := min (W + 1) ((B + t) / 3 + 1)
             cappedFn Fz t b c - lossFn b c B) =
          (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * cappedFn Fz (r + 3 * k) (b0 + 1 * k) c) -
          (∑ k ∈ Ico 0 cnt, (1 + 0 * (k : ℤ)) * lossFn (b0 + 1 * k).toNat c B) := by
        rw [Nat.Ico_zero_eq_range, ← sum_sub_distrib]; refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk hr
        have hb_eq : min (W + 1) ((B + (r + 3 * k)) / 3 + 1) = (b0 + 1 * k).toNat := by
          dsimp only [b0]; omega
        dsimp only; rw [hb_eq, Int.toNat_of_nonneg (by dsimp only [b0]; omega),
          show ((r + 3 * k : ℕ) : ℤ) = (r : ℤ) + 3 * k by push_cast; ring]
        simp only [one_mul, zero_mul, add_zero]
      rw [he, mul_sub]
      have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
        (fun _ h => Fz_nonpos h) r 3 b0 1 c 0 cnt 1 0 false (fun _ _ => by omega)
        (fun _ _ => by simp)
      have h2 := sLoss_cmp b0 1 c B 0 cnt 1 0 true (fun _ _ => by simp)
      simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
    · by_cases hle : v + 1 ≤ tCut
      · rw [ite_eq_left hle, Ico_eq_empty_of_le hle, sum_empty, mul_zero]
      rw [ite_eq_right hle]
      have he : ∑ t ∈ Ico tCut (v + 1),
            (let b := min (W + 1) ((B + t) / 3 + 1); cappedFn Fz t b c - lossFn b c B) =
          (∑ t ∈ Ico tCut (v + 1),
            (1 + 0 * (t : ℤ)) * cappedFn Fz (0 + 1 * t) (((W + 1 : ℕ) : ℤ) + 0 * t) c) -
          (∑ t ∈ Ico tCut (v + 1),
            (1 + 0 * (t : ℤ)) * lossFn (((W + 1 : ℕ) : ℤ) + 0 * t).toNat c B) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
        simp only [mem_Ico] at ht
        rw [show min (W + 1) ((B + t) / 3 + 1) = W + 1 by omega]
        simp only [one_mul, zero_mul, add_zero, zero_add, Int.toNat_natCast]
      rw [he, mul_sub]
      have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
        (fun _ h => Fz_nonpos h) 0 1 (W + 1 : ℕ) 0 c tCut (v + 1) 1 0 false (fun _ _ => by omega)
        (fun _ _ => by simp)
      have h2 := sLoss_cmp (W + 1 : ℕ) 0 c B tCut (v + 1) 1 0 true (fun _ _ => by simp)
      simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
  · rw [hsp, mul_add]; refine add_le_add ?_ ?_
    · rw [sumRangeZ_eq, zero_add, hmod, mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
      let cnt := (tCut - 1 - r) / 3 + 1; let b0 : ℤ := ((B + r) / 3 + 1 : ℕ)
      have he : ∑ k ∈ range cnt,
            (let t := r + 3 * k; let b := min (W + 1) ((B + t) / 3 + 1)
             (t : ℤ) * (cappedFn Fz t b c - lossFn b c B)) =
          (∑ k ∈ Ico 0 cnt, ((r : ℤ) + 3 * k) * cappedFn Fz (r + 3 * k) (b0 + 1 * k) c) -
          (∑ k ∈ Ico 0 cnt, ((r : ℤ) + 3 * k) * lossFn (b0 + 1 * k).toNat c B) := by
        rw [Nat.Ico_zero_eq_range, ← sum_sub_distrib]; refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk hr
        have hb_eq : min (W + 1) ((B + (r + 3 * k)) / 3 + 1) = (b0 + 1 * k).toNat := by
          dsimp only [b0]; omega
        dsimp only; rw [hb_eq, Int.toNat_of_nonneg (by dsimp only [b0]; omega)]
        push_cast; ring
      rw [he, mul_sub]
      have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
        (fun _ h => Fz_nonpos h) r 3 b0 1 c 0 cnt r 3 true (fun _ _ => by omega)
        (fun _ _ => by omega)
      have h2 := sLoss_cmp b0 1 c B 0 cnt r 3 false (fun _ _ => by omega)
      simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith
    · by_cases hle : v + 1 ≤ tCut
      · rw [ite_eq_left hle, Ico_eq_empty_of_le hle, sum_empty, mul_zero]
      rw [ite_eq_right hle]
      have he : ∑ t ∈ Ico tCut (v + 1),
            (let b := min (W + 1) ((B + t) / 3 + 1); (t : ℤ) * (cappedFn Fz t b c - lossFn b c B)) =
          (∑ t ∈ Ico tCut (v + 1),
            (0 + 1 * (t : ℤ)) * cappedFn Fz (0 + 1 * t) (((W + 1 : ℕ) : ℤ) + 0 * t) c) -
          (∑ t ∈ Ico tCut (v + 1),
            (0 + 1 * (t : ℤ)) * lossFn (((W + 1 : ℕ) : ℤ) + 0 * t).toNat c B) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht => ?_
        simp only [mem_Ico] at ht
        rw [show min (W + 1) ((B + t) / 3 + 1) = W + 1 by omega]
        simp only [one_mul, zero_mul, add_zero, zero_add, Int.toNat_natCast]; ring
      rw [he, mul_sub]
      have h1 := sCapped_cmp sF Fz (fun _ _ _ _ _ _ _ hw => sF_cmp _ _ _ _ _ _ _ hw)
        (fun _ h => Fz_nonpos h) 0 1 (W + 1 : ℕ) 0 c tCut (v + 1) 0 1 true (fun _ _ => by omega)
        (fun _ _ => by omega)
      have h2 := sLoss_cmp (W + 1 : ℕ) 0 c B tCut (v + 1) 0 1 false (fun _ _ => by omega)
      simp only [cmp, Bool.false_eq_true, ↓reduceIte] at h1 h2; linarith

#print axioms sF_cmp
#print axioms sP_cmp
#print axioms sFS_cmp
#print axioms sFw_cmp
#print axioms sHS_cmp
#print axioms sGS_cmp
#print axioms sIprogF_cmp_nn
#print axioms sIprogH_cmp_nn
#print axioms sIprogG_cmp_nn
#print axioms sDprogF_cmp
#print axioms sDwprogF_cmp
#print axioms sRawLoss_cmp
#print axioms sLoss_cmp
#print axioms sRawPrefix_cmp
#print axioms sPrefix_cmp
#print axioms sCount_cmp
#print axioms sCapped_cmp
#print axioms sOmitted_cmp
#print axioms sDiscarded_cmp
#print axioms sumLayerSegEM_ge
#print axioms sumPreEM_ge
#print axioms sumSourceEM_bounds
end ProximityGap.TiltedHilbertEMSound
