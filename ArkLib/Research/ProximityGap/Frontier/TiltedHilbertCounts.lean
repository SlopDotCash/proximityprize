/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TiltedHilbertEval

/-! # Combinatorial soundness of tilted Taylor-Hilbert slice counts

Proves that `countFn`, `cappedFn`, `lossFn`, `prefixFn`, `omittedSumFn`, `discardedFn`,
and `discardedSumFn` equal (or lower-bound) the exact cardinalities of the corresponding
lattice-point sets in `hilbert-slices.md` (1)-(4).
-/
set_option autoImplicit false
namespace ProximityGap.TiltedHilbertCounts
open Finset ProximityGap.TiltedHilbertQuasi ProximityGap.TiltedHilbertEval

/-- Nonnegative triples `(i, j, r)` with `i + j + r ≤ t` and `i + 2j + 3r < a`. -/
def triples (t a : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range a ×ˢ range a ×ˢ range a).filter fun x =>
    x.1 + x.2.1 + x.2.2 ≤ t ∧ x.1 + 2 * x.2.1 + 3 * x.2.2 < a

def triplesCap (t a c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples t a).filter fun x => x.2.2 ≤ c

def triplesTilt (t a c B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triplesCap t a c).filter fun x => 2 * x.1 + 5 * x.2.1 + 8 * x.2.2 ≤ B

/-- Nonnegative pairs `(j, r)` with `j + r ≤ t` and `j + 2r < a`. -/
def pairs (t a : ℕ) : Finset (ℕ × ℕ) :=
  (range a ×ˢ range a).filter fun x => x.1 + x.2 ≤ t ∧ x.1 + 2 * x.2 < a

/-- Unrestricted `(1, 2)` partition count `F2(n) = F(n) - F(n - 3)`. -/
def F2z (n : ℤ) : ℤ := Fz n - Fz (n - 3)

theorem Fz_nonpos {n : ℤ} (h : n ≤ 0) : Fz n = 0 := by simp [Fz, h]
theorem Hz_nonpos {n : ℤ} (h : n ≤ 0) : Hz n = 0 := by simp [Hz, h]
theorem Gz_nonpos {n : ℤ} (h : n ≤ 0) : Gz n = 0 := by simp [Gz, h]
theorem Pz_nonpos {n : ℤ} (h : n ≤ 0) : Pz n = 0 := by simp [Pz, h]

theorem Fz_nat (n : ℕ) : Fz n = (F n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp [Fz, F, Fnum, poly3]
  · unfold Fz; rw [ite_eq_right (by omega : ¬((n : ℤ) ≤ 0)), Int.toNat_natCast]

theorem Hz_nat (n : ℕ) : Hz n = (H n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp [Hz, H, Hnum, poly3]
  · unfold Hz; rw [ite_eq_right (by omega : ¬((n : ℤ) ≤ 0)), Int.toNat_natCast]

theorem Gz_nat (n : ℕ) : Gz n = (G n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp [Gz, G, Gcoeffs, poly3]
  · unfold Gz; rw [ite_eq_right (by omega : ¬((n : ℤ) ≤ 0)), Int.toNat_natCast]

theorem Pz_nat (n : ℕ) : Pz n = (P n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; simp [Pz, P, Pnum]
  · unfold Pz; rw [ite_eq_right (by omega : ¬((n : ℤ) ≤ 0)), Int.toNat_natCast]

/-- Exact `F2z` card identity for all `n : ℕ`. -/
theorem F2z_eq_card (n : ℕ) :
    F2z n = ((range n ×ˢ range n).filter fun x => x.1 + 2 * x.2 < n).card := by
  unfold F2z
  let S : Finset (ℕ × ℕ × ℕ) :=
    (range n ×ˢ range n ×ˢ range n).filter fun x => x.1 + 2 * x.2.1 + 3 * x.2.2 < n
  have hpart : S.card =
      ((range n ×ˢ range n).filter fun x => x.1 + 2 * x.2 < n).card +
      (S.filter fun x => 0 < x.2.2).card := by
    rw [← card_filter_add_card_filter_not (s := S) (p := fun x => x.2.2 = 0)]
    congr 1
    · refine card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1)) ?_ ?_ ?_
      · rintro ⟨i, j, r⟩ h; simp only [S, mem_filter, mem_product, mem_range] at h ⊢; omega
      · rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
        simp only [S, mem_filter] at h1 h2; cases he; have := h1.2.trans h2.2.symm; subst this; rfl
      · rintro ⟨i, j⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        exact ⟨(i, j, 0), by simp [S, mem_filter, mem_product, mem_range]; omega, rfl⟩
    · congr 1; ext ⟨i, j, r⟩
      simp only [mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hrest : ((S.filter fun x => 0 < x.2.2).card : ℤ) = Fz ((n : ℤ) - 3) := by
    by_cases h3 : n < 3
    · rw [Fz_nonpos (by omega)]
      have he : S.filter (fun x => 0 < x.2.2) = ∅ := by
        ext ⟨i, j, r⟩; simp only [S, mem_filter, mem_product, mem_range, notMem_empty, iff_false]
        omega
      simp [he]
    · rw [show (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) by omega, Fz_nat, F_eq_card]
      exact_mod_cast (card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - 1))
        (by rintro ⟨i, j, r⟩ h; simp only [S, mem_filter, mem_product, mem_range] at h ⊢; omega)
        (by rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
            simp only [S, mem_filter] at h1 h2
            simp only [Prod.mk.injEq] at he
            rcases he with ⟨rfl, rfl, hr⟩
            have hp1 : 0 < r1 := h1.2
            have hp2 : 0 < r2 := h2.2
            change r1 - 1 = r2 - 1 at hr
            change r1 - 1 = r2 - 1 at hr
            exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))
        (by rintro ⟨i, j, r⟩ h; simp only [mem_filter, mem_product, mem_range] at h
            exact ⟨(i, j, r + 1), by simp [S, mem_filter, mem_product, mem_range]; omega, by simp⟩))
  rw [Fz_nat, F_eq_card]; change (S.card : ℤ) - _ = _
  rw [hpart]; push_cast; linarith [hrest]

/-- Exact 4-term inclusion-exclusion for `pairs t a`. -/
theorem pairs_card_eq (t a : ℕ) :
    ((pairs t a).card : ℤ) =
      F2z a - F2z ((a : ℤ) - t - 1) - F2z ((a : ℤ) - t - 2) + F2z ((a : ℤ) - 2 * t - 3) := by
  have hF2 : ∀ x : ℤ, F2z x = if x ≤ 0 then 0 else
      (((range x.toNat ×ˢ range x.toNat).filter fun p => p.1 + 2 * p.2 < x.toNat).card : ℤ) := by
    intro x; by_cases hx : x ≤ 0
    · simp only [ite_eq_left hx, F2z, Fz_nonpos hx, Fz_nonpos (by omega : x - 3 ≤ 0), sub_self]
    · simp only [ite_eq_right hx]
      have := F2z_eq_card x.toNat
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at this
  induction t generalizing a with
  | zero =>
    have hp : (pairs 0 a).card = if a = 0 then 0 else 1 := by
      by_cases ha : a = 0
      · subst ha; simp [pairs]
      · simp only [ite_eq_right ha]
        have : pairs 0 a = {(0, 0)} := by
          ext ⟨j, r⟩; simp only [pairs, mem_filter, mem_product, mem_range, mem_singleton,
            Prod.mk.injEq]; omega
        rw [this, card_singleton]
    rw [hp]
    by_cases ha : a = 0
    · subst ha; simp [F2z, Fz_nonpos]
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
      rcases this with rfl | rfl | rfl | ha4
      · simp [F2z, Fz, F, Fnum, poly3]
      · simp [F2z, Fz, F, Fnum, poly3]
      · simp [F2z, Fz, F, Fnum, poly3]
      · rw [ite_eq_right ha, hF2, hF2, hF2, hF2]
        have hpos0 : ¬((a : ℤ) ≤ 0) := by omega
        have hpos1 : ¬((a : ℤ) - 1 ≤ 0) := by omega
        have hpos2 : ¬((a : ℤ) - 2 ≤ 0) := by omega
        have hpos3 : ¬((a : ℤ) - 3 ≤ 0) := by omega
        simp only [Nat.cast_zero, mul_zero, sub_zero,
                   ite_eq_right hpos0, ite_eq_right hpos1, ite_eq_right hpos2, ite_eq_right hpos3]
        have hs : ∀ m : ℕ, 1 ≤ m →
            ((range m ×ˢ range m).filter fun p => p.1 + 2 * p.2 < m).card =
              ((range (m - 1) ×ˢ range (m - 1)).filter fun p => p.1 + 2 * p.2 < m - 1).card +
              ((m - 1) / 2 + 1) := by
          intro m hm
          let T : Finset (ℕ × ℕ) := (range m ×ˢ range m).filter fun p => p.1 + 2 * p.2 < m
          rw [← card_filter_add_card_filter_not (s := T) (p := fun p => p.1 + 2 * p.2 < m - 1)]
          congr 1
          · congr 1; ext ⟨j, r⟩; simp only [T, mem_filter, mem_product, mem_range]; omega
          · have : (T.filter fun p => ¬(p.1 + 2 * p.2 < m - 1)).card =
                (range ((m - 1) / 2 + 1)).card := by
              refine card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
              · rintro ⟨j, r⟩ h; simp only [T, mem_filter, mem_product, mem_range] at h ⊢; omega
              · rintro ⟨j1, r1⟩ h1 ⟨j2, r2⟩ h2 he
                simp only [T, mem_filter] at h1 h2; dsimp only at he; subst he
                exact Prod.ext (by omega) rfl
              · intro r hr; simp only [mem_range] at hr
                exact ⟨(m - 1 - 2 * r, r),
                  by simp only [T, mem_filter, mem_product, mem_range]; omega, rfl⟩
            rw [this, card_range]
        have h1 := hs a (by omega)
        have h2 := hs (a - 1) (by omega)
        have h3 := hs (a - 2) (by omega)
        rw [show ((a : ℤ) - 1).toNat = a - 1 by omega,
            show ((a : ℤ) - 2).toNat = a - 2 by omega,
            show ((a : ℤ) - 3).toNat = a - 3 by omega,
            Int.toNat_natCast]
        have h1' : a - 1 - 1 = a - 2 := by omega
        have h2' : a - 2 - 1 = a - 3 := by omega
        rw [h1'] at h2
        rw [h2'] at h3
        have hq : (a - 1) / 2 = (a - 3) / 2 + 1 := by omega
        push_cast; omega
  | succ t ih =>
    have hstep : (pairs (t + 1) a).card = (pairs t a).card +
        (if a ≤ t + 1 then 0 else min (t + 2) (a - (t + 1))) := by
      let P := pairs (t + 1) a
      rw [← card_filter_add_card_filter_not (s := P) (p := fun p => p.1 + p.2 ≤ t)]
      congr 1
      · congr 1; ext ⟨j, r⟩; simp only [P, pairs, mem_filter, mem_product, mem_range]
        constructor <;> intro h <;> omega
      · split_ifs with ha
        · have he : P.filter (fun p => ¬(p.1 + p.2 ≤ t)) = ∅ := by
            ext ⟨j, r⟩
            simp only [P, pairs, mem_filter, mem_product, mem_range, notMem_empty, iff_false]
            omega
          rw [he, card_empty]
        · have : (P.filter fun p => ¬(p.1 + p.2 ≤ t)).card =
              (range (min (t + 2) (a - (t + 1)))).card := by
            refine card_bij (fun p _ => p.2) ?_ ?_ ?_
            · rintro ⟨j, r⟩ h
              simp only [P, pairs, mem_filter, mem_product, mem_range] at h ⊢; omega
            · rintro ⟨j1, r1⟩ h1 ⟨j2, r2⟩ h2 he
              simp only [P, pairs, mem_filter] at h1 h2; subst he; congr 1; omega
            · intro r hr; simp only [mem_range] at hr
              exact ⟨(t + 1 - r, r),
                by simp only [P, pairs, mem_filter, mem_product, mem_range]; omega, rfl⟩
          rw [this, card_range]
    have hF2_diff : ∀ m : ℤ,
        F2z m - F2z (m - 1) = if m ≤ 0 then 0 else ((m.toNat - 1) / 2 + 1 : ℕ) := by
      intro m
      by_cases hm : m ≤ 0
      · simp [hm, hF2, show m - 1 ≤ 0 by omega]
      · by_cases hm1 : m = 1
        · subst hm1; simp [F2z, Fz, F, Fnum, poly3]
        · rw [ite_eq_right hm, hF2 m, hF2 (m - 1),
              ite_eq_right hm, ite_eq_right (by omega : ¬(m - 1 ≤ 0))]
          have hsub : (m - 1).toNat = m.toNat - 1 := by omega
          rw [hsub]
          let T : Finset (ℕ × ℕ) :=
            (range m.toNat ×ˢ range m.toNat).filter fun p => p.1 + 2 * p.2 < m.toNat
          have hsc : T.card =
              ((range (m.toNat - 1) ×ˢ range (m.toNat - 1)).filter
                fun p => p.1 + 2 * p.2 < m.toNat - 1).card +
              ((m.toNat - 1) / 2 + 1) := by
            rw [← card_filter_add_card_filter_not
              (s := T) (p := fun p => p.1 + 2 * p.2 < m.toNat - 1)]
            congr 1
            · congr 1; ext ⟨j, r⟩; simp only [T, mem_filter, mem_product, mem_range]; omega
            · have : (T.filter fun p => ¬(p.1 + 2 * p.2 < m.toNat - 1)).card =
                  (range ((m.toNat - 1) / 2 + 1)).card := by
                refine card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
                · rintro ⟨j, r⟩ h; simp only [T, mem_filter, mem_product, mem_range] at h ⊢; omega
                · rintro ⟨j1, r1⟩ h1 ⟨j2, r2⟩ h2 he
                  simp only [T, mem_filter] at h1 h2; dsimp only at he; subst he
                  exact Prod.ext (by omega) rfl
                · intro r hr; simp only [mem_range] at hr
                  exact ⟨(m.toNat - 1 - 2 * r, r),
                    by simp only [T, mem_filter, mem_product, mem_range]; omega, rfl⟩
              rw [this, card_range]
          change (T.card : ℤ) - _ = _
          rw [hsc]; push_cast; ring
    rw [hstep, Nat.cast_add, ih a]
    have hd1 := hF2_diff ((a : ℤ) - t - 1)
    have hd2 := hF2_diff ((a : ℤ) - 2 * t - 3)
    have hd3 := hF2_diff ((a : ℤ) - 2 * t - 4)
    have hRHS :
        (F2z a - F2z ((a : ℤ) - (t + 1 : ℕ) - 1) - F2z ((a : ℤ) - (t + 1 : ℕ) - 2) +
          F2z ((a : ℤ) - 2 * (t + 1 : ℕ) - 3)) -
        (F2z a - F2z ((a : ℤ) - t - 1) - F2z ((a : ℤ) - t - 2) + F2z ((a : ℤ) - 2 * t - 3)) =
        (F2z ((a : ℤ) - t - 1) - F2z ((a : ℤ) - t - 3)) -
        (F2z ((a : ℤ) - 2 * t - 3) - F2z ((a : ℤ) - 2 * t - 5)) := by
      push_cast
      rw [show (a : ℤ) - ((t : ℤ) + 1) - 1 = (a : ℤ) - (t : ℤ) - 2 by ring,
          show (a : ℤ) - ((t : ℤ) + 1) - 2 = (a : ℤ) - (t : ℤ) - 3 by ring,
          show (a : ℤ) - 2 * ((t : ℤ) + 1) - 3 = (a : ℤ) - 2 * (t : ℤ) - 5 by ring]
      ring
    have hdiff_id :
        (F2z ((a : ℤ) - t - 1) - F2z ((a : ℤ) - t - 3)) -
          (F2z ((a : ℤ) - 2 * t - 3) - F2z ((a : ℤ) - 2 * t - 5)) =
        ((if a ≤ t + 1 then 0 else min (t + 2) (a - (t + 1)) : ℕ) : ℤ) := by
      have h1 := hF2_diff ((a : ℤ) - t - 1)
      have h2 := hF2_diff ((a : ℤ) - t - 2)
      have h3 := hF2_diff ((a : ℤ) - 2 * t - 3)
      have h4 := hF2_diff ((a : ℤ) - 2 * t - 4)
      rw [show (a : ℤ) - t - 1 - 1 = (a : ℤ) - t - 2 by ring] at h1
      rw [show (a : ℤ) - t - 2 - 1 = (a : ℤ) - t - 3 by ring] at h2
      rw [show (a : ℤ) - 2 * t - 3 - 1 = (a : ℤ) - 2 * t - 4 by ring] at h3
      rw [show (a : ℤ) - 2 * t - 4 - 1 = (a : ℤ) - 2 * t - 5 by ring] at h4
      have hadd1 : F2z ((a : ℤ) - t - 1) - F2z ((a : ℤ) - t - 3) =
          (if (a : ℤ) - t - 1 ≤ 0 then 0 else ((((a : ℤ) - t - 1).toNat - 1) / 2 + 1 : ℕ)) +
          (if (a : ℤ) - t - 2 ≤ 0 then 0 else ((((a : ℤ) - t - 2).toNat - 1) / 2 + 1 : ℕ)) := by
        linarith
      have hadd2 : F2z ((a : ℤ) - 2 * t - 3) - F2z ((a : ℤ) - 2 * t - 5) =
          (if (a : ℤ) - 2 * t - 3 ≤ 0 then 0 else ((((a : ℤ) - 2 * t - 3).toNat - 1) / 2 + 1 : ℕ)) +
          (if (a : ℤ) - 2 * t - 4 ≤ 0 then 0
            else ((((a : ℤ) - 2 * t - 4).toNat - 1) / 2 + 1 : ℕ)) := by
        linarith
      rw [hadd1, hadd2]
      by_cases c1 : a ≤ t + 1
      · simp only [c1, ite_true, Nat.cast_zero,
          ite_eq_left (by omega : (a : ℤ) - t - 1 ≤ 0),
          ite_eq_left (by omega : (a : ℤ) - t - 2 ≤ 0),
          ite_eq_left (by omega : (a : ℤ) - 2 * t - 3 ≤ 0),
          ite_eq_left (by omega : (a : ℤ) - 2 * t - 4 ≤ 0)]
        norm_num
      · by_cases c2 : a = t + 2
        · subst c2
          simp only [ite_eq_right c1,
            ite_eq_right (by omega : ¬((t + 2 : ℕ) - (t : ℤ) - 1 ≤ 0)),
            ite_eq_left (by omega : (t + 2 : ℕ) - (t : ℤ) - 2 ≤ 0),
            ite_eq_left (by omega : (t + 2 : ℕ) - 2 * (t : ℤ) - 3 ≤ 0),
            ite_eq_left (by omega : (t + 2 : ℕ) - 2 * (t : ℤ) - 4 ≤ 0)]
          have : ((t + 2 : ℕ) - (t : ℤ) - 1).toNat = 1 := by omega
          rw [this]; omega
        · by_cases c3 : a ≤ 2 * t + 3
          · simp only [ite_eq_right c1,
              ite_eq_right (by omega : ¬((a : ℤ) - t - 1 ≤ 0)),
              ite_eq_right (by omega : ¬((a : ℤ) - t - 2 ≤ 0)),
              ite_eq_left (by omega : (a : ℤ) - 2 * t - 3 ≤ 0),
              ite_eq_left (by omega : (a : ℤ) - 2 * t - 4 ≤ 0)]
            have ha1 : ((a : ℤ) - t - 1).toNat = a - t - 1 := by omega
            have ha2 : ((a : ℤ) - t - 2).toNat = a - t - 2 := by omega
            rw [ha1, ha2]; omega
          · by_cases c4 : a = 2 * t + 4
            · subst c4
              simp only [ite_eq_right c1,
                ite_eq_right (by omega : ¬(((2 * t + 4 : ℕ) : ℤ) - t - 1 ≤ 0)),
                ite_eq_right (by omega : ¬(((2 * t + 4 : ℕ) : ℤ) - t - 2 ≤ 0)),
                ite_eq_right (by omega : ¬(((2 * t + 4 : ℕ) : ℤ) - 2 * t - 3 ≤ 0)),
                ite_eq_left (by omega : ((2 * t + 4 : ℕ) : ℤ) - 2 * t - 4 ≤ 0)]
              have ha1 : (((2 * t + 4 : ℕ) : ℤ) - t - 1).toNat = t + 3 := by omega
              have ha2 : (((2 * t + 4 : ℕ) : ℤ) - t - 2).toNat = t + 2 := by omega
              have ha3 : (((2 * t + 4 : ℕ) : ℤ) - 2 * t - 3).toNat = 1 := by omega
              rw [ha1, ha2, ha3]; omega
            · simp only [ite_eq_right c1,
                ite_eq_right (by omega : ¬((a : ℤ) - t - 1 ≤ 0)),
                ite_eq_right (by omega : ¬((a : ℤ) - t - 2 ≤ 0)),
                ite_eq_right (by omega : ¬((a : ℤ) - 2 * t - 3 ≤ 0)),
                ite_eq_right (by omega : ¬((a : ℤ) - 2 * t - 4 ≤ 0))]
              have ha1 : ((a : ℤ) - t - 1).toNat = a - t - 1 := by omega
              have ha2 : ((a : ℤ) - t - 2).toNat = a - t - 2 := by omega
              have ha3 : ((a : ℤ) - 2 * t - 3).toNat = a - 2 * t - 3 := by omega
              have ha4 : ((a : ℤ) - 2 * t - 4).toNat = a - 2 * t - 4 := by omega
              rw [ha1, ha2, ha3, ha4]; omega
    push_cast at *; linarith [hdiff_id]

/-- Exact 8-term expansion of `countFn f x y` for any zero-extended `f` when `0 ≤ x`. -/
theorem countFn_eq_eight (f : ℤ → ℤ) (hf0 : ∀ z, z ≤ 0 → f z = 0) {x : ℤ} (hx : 0 ≤ x) (y : ℤ) :
    countFn f x y = f y - f (y - x - 1) - f (y - x - 2) - f (y - x - 3)
      + f (y - 2 * x - 3) + f (y - 2 * x - 4) + f (y - 2 * x - 5) - f (y - 3 * x - 6) := by
  unfold countFn
  by_cases h1 : y ≤ 0
  · rw [ite_eq_left h1]
    rw [hf0 y h1, hf0 (y - x - 1) (by omega), hf0 (y - x - 2) (by omega),
        hf0 (y - x - 3) (by omega), hf0 (y - 2 * x - 3) (by omega),
        hf0 (y - 2 * x - 4) (by omega), hf0 (y - 2 * x - 5) (by omega),
        hf0 (y - 3 * x - 6) (by omega)]
    ring
  · rw [ite_eq_right h1]
    by_cases h2 : y ≤ x + 1
    · rw [ite_eq_left h2]
      rw [hf0 (y - x - 1) (by omega), hf0 (y - x - 2) (by omega),
          hf0 (y - x - 3) (by omega), hf0 (y - 2 * x - 3) (by omega),
          hf0 (y - 2 * x - 4) (by omega), hf0 (y - 2 * x - 5) (by omega),
          hf0 (y - 3 * x - 6) (by omega)]
      ring
    · rw [ite_eq_right h2]
      by_cases h3 : y - x - 1 ≤ x + 2
      · rw [ite_eq_left h3]
        rw [hf0 (y - 2 * x - 3) (by omega), hf0 (y - 2 * x - 4) (by omega),
            hf0 (y - 2 * x - 5) (by omega), hf0 (y - 3 * x - 6) (by omega)]
        ring
      · rw [ite_eq_right h3]; ring

/-- Exact 8-term inclusion-exclusion for `triples t a`. -/
theorem countFn_Fz_eq_card (t a : ℕ) :
    countFn Fz t a = ((triples t a).card : ℤ) := by
  have hstep : ∀ m : ℕ, countFn Fz (m + 1 : ℕ) a - countFn Fz m a =
      if a ≤ m + 1 then 0 else ((pairs (m + 1) (a - (m + 1))).card : ℤ) := by
    intro m
    rw [countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by omega : (0 : ℤ) ≤ (m + 1 : ℕ)),
        countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by omega : (0 : ℤ) ≤ (m : ℕ))]
    by_cases ha : a ≤ m + 1
    · simp only [ite_eq_left ha]
      rw [Fz_nonpos (by omega : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 2 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 3 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 3 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 4 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 5 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 3 * ((m + 1 : ℕ) : ℤ) - 6 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - (m : ℤ) - 1 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - (m : ℤ) - 2 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - (m : ℤ) - 3 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * (m : ℤ) - 3 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * (m : ℤ) - 4 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 2 * (m : ℤ) - 5 ≤ 0),
          Fz_nonpos (by omega : (a : ℤ) - 3 * (m : ℤ) - 6 ≤ 0)]
      ring
    · simp only [ite_eq_right ha]
      have h1 : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = (a : ℤ) - (m : ℤ) - 2 := by push_cast; ring
      have h2 : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 2 = (a : ℤ) - (m : ℤ) - 3 := by push_cast; ring
      have h3 : (a : ℤ) - ((m + 1 : ℕ) : ℤ) - 3 = (a : ℤ) - (m : ℤ) - 4 := by push_cast; ring
      have h4 : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 3 = (a : ℤ) - 2 * (m : ℤ) - 5 := by
        push_cast; ring
      have h5 : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 4 = (a : ℤ) - 2 * (m : ℤ) - 6 := by
        push_cast; ring
      have h6 : (a : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) - 5 = (a : ℤ) - 2 * (m : ℤ) - 7 := by
        push_cast; ring
      have h7 : (a : ℤ) - 3 * ((m + 1 : ℕ) : ℤ) - 6 = (a : ℤ) - 3 * (m : ℤ) - 9 := by
        push_cast; ring
      rw [h1, h2, h3, h4, h5, h6, h7]
      rw [pairs_card_eq]
      have hs : ((a - (m + 1) : ℕ) : ℤ) = (a : ℤ) - (m : ℤ) - 1 := by omega
      unfold F2z; rw [hs]; push_cast
      rw [show (a : ℤ) - (m : ℤ) - 1 - 3 = (a : ℤ) - (m : ℤ) - 4 by ring,
          show (a : ℤ) - (m : ℤ) - 1 - ((m : ℤ) + 1) - 1 = (a : ℤ) - 2 * (m : ℤ) - 3 by ring,
          show (a : ℤ) - (m : ℤ) - 1 - ((m : ℤ) + 1) - 2 = (a : ℤ) - 2 * (m : ℤ) - 4 by ring,
          show (a : ℤ) - (m : ℤ) - 1 - 2 * ((m : ℤ) + 1) - 3 = (a : ℤ) - 3 * (m : ℤ) - 6 by ring,
          show (a : ℤ) - 2 * (m : ℤ) - 3 - 3 = (a : ℤ) - 2 * (m : ℤ) - 6 by ring,
          show (a : ℤ) - 2 * (m : ℤ) - 4 - 3 = (a : ℤ) - 2 * (m : ℤ) - 7 by ring,
          show (a : ℤ) - 3 * (m : ℤ) - 6 - 3 = (a : ℤ) - 3 * (m : ℤ) - 9 by ring]
      ring
  induction t generalizing a with
  | zero =>
    have ht0 : (triples 0 a).card = if a = 0 then 0 else 1 := by
      by_cases ha : a = 0
      · subst ha; simp [triples]
      · simp only [ite_eq_right ha]
        have : triples 0 a = {(0, 0, 0)} := by
          ext ⟨i, j, r⟩; simp only [triples, mem_filter, mem_product, mem_range, mem_singleton,
            Prod.mk.injEq]; omega
        rw [this, card_singleton]
    rw [ht0]
    by_cases ha : a = 0
    · subst ha; simp [countFn]
    · rw [ite_eq_right ha, Nat.cast_zero,
          countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by decide : (0 : ℤ) ≤ 0)]
      have hp0 := pairs_card_eq 0 a
      have hp0_val : (pairs 0 a).card = 1 := by
        have : pairs 0 a = {(0, 0)} := by
          ext ⟨j, r⟩; simp only [pairs, mem_filter, mem_product, mem_range, mem_singleton,
            Prod.mk.injEq]; omega
        rw [this, card_singleton]
      rw [hp0_val] at hp0
      have halg :
          Fz a - Fz ((a : ℤ) - 0 - 1) - Fz ((a : ℤ) - 0 - 2) - Fz ((a : ℤ) - 0 - 3)
          + Fz ((a : ℤ) - 2 * 0 - 3) + Fz ((a : ℤ) - 2 * 0 - 4) + Fz ((a : ℤ) - 2 * 0 - 5)
          - Fz ((a : ℤ) - 3 * 0 - 6) =
          F2z a - F2z ((a : ℤ) - 0 - 1) - F2z ((a : ℤ) - 0 - 2) + F2z ((a : ℤ) - 2 * 0 - 3) := by
        unfold F2z
        rw [show (a : ℤ) - 0 - 1 - 3 = (a : ℤ) - 2 * 0 - 4 by ring,
            show (a : ℤ) - 0 - 2 - 3 = (a : ℤ) - 2 * 0 - 5 by ring,
            show (a : ℤ) - 2 * 0 - 3 - 3 = (a : ℤ) - 3 * 0 - 6 by ring,
            show (a : ℤ) - 3 = (a : ℤ) - 0 - 3 by ring]
        ring
      rw [halg]; push_cast at hp0; exact hp0.symm
  | succ t ih =>
    have htri : (triples (t + 1) a).card = (triples t a).card +
        (if a ≤ t + 1 then 0 else (pairs (t + 1) (a - (t + 1))).card) := by
      let T := triples (t + 1) a
      rw [← card_filter_add_card_filter_not (s := T) (p := fun x => x.1 + x.2.1 + x.2.2 ≤ t)]
      congr 1
      · congr 1; ext ⟨i, j, r⟩; simp only [T, triples, mem_filter, mem_product, mem_range]; omega
      · split_ifs with ha
        · have he : T.filter (fun x => ¬(x.1 + x.2.1 + x.2.2 ≤ t)) = ∅ := by
            ext ⟨i, j, r⟩
            simp only [T, triples, mem_filter, mem_product, mem_range, notMem_empty, iff_false]
            omega
          simp only [he, card_empty]
        · refine card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.2.1, x.2.2)) ?_ ?_ ?_
          · rintro ⟨i, j, r⟩ h
            simp only [T, triples, pairs, mem_filter, mem_product, mem_range] at h ⊢
            omega
          · rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
            simp only [T, triples, mem_filter] at h1 h2; dsimp only at he; cases he
            exact Prod.ext (by omega) rfl
          · rintro ⟨j, r⟩ h; simp only [pairs, mem_filter, mem_product, mem_range] at h
            exact ⟨(t + 1 - j - r, j, r),
              by simp only [T, triples, mem_filter, mem_product, mem_range]; omega, rfl⟩
    have hs := hstep t
    have hi := ih a hstep
    rw [htri]
    push_cast at hs ⊢
    linarith [hi, hs]

/-- Exact 2-term formula for `triplesCap t a c`. -/
theorem cappedFn_Fz_eq_card (t a c : ℕ) :
    cappedFn Fz t a c = ((triplesCap t a c).card : ℤ) := by
  unfold cappedFn
  have hpart : (triples t a).card =
      (triplesCap t a c).card + ((triples t a).filter fun x => c < x.2.2).card := by
    rw [← card_filter_add_card_filter_not (s := triples t a) (p := fun x => x.2.2 ≤ c)]
    congr 1; apply congrArg Finset.card; ext x; simp only [mem_filter]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hbig : ((triples t a).filter fun x => c < x.2.2).card =
      if t ≤ c ∨ a ≤ 3 * (c + 1) then 0 else (triples (t - c - 1) (a - 3 * (c + 1))).card := by
    split_ifs with h
    · have he : (triples t a).filter (fun x => c < x.2.2) = ∅ := by
        ext ⟨i, j, r⟩
        simp only [triples, mem_filter, mem_product, mem_range, notMem_empty, iff_false]
        omega
      simp [he]
    · push Not at h
      refine card_bij (fun (x : ℕ × ℕ × ℕ) _ => (x.1, x.2.1, x.2.2 - (c + 1))) ?_ ?_ ?_
      · rintro ⟨i, j, r⟩ hx; simp only [triples, mem_filter, mem_product, mem_range] at hx ⊢; omega
      · rintro ⟨i1, j1, r1⟩ h1 ⟨i2, j2, r2⟩ h2 he
        simp only [triples, mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl, hr⟩
        have hp1 : c < r1 := h1.2
        have hp2 : c < r2 := h2.2
        change r1 - (c + 1) = r2 - (c + 1) at hr
        change r1 - (c + 1) = r2 - (c + 1) at hr
        exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
      · rintro ⟨i, j, r⟩ hx; simp only [triples, mem_filter, mem_product, mem_range] at hx
        exact ⟨(i, j, r + (c + 1)),
          by simp only [triples, mem_filter, mem_product, mem_range]; omega, by simp⟩
  rw [hbig] at hpart
  split_ifs with h
  · have : t ≤ c ∨ a ≤ 3 * (c + 1) := by omega
    rw [ite_eq_left this, add_zero] at hpart
    rw [← hpart, countFn_Fz_eq_card]
  · have : ¬(t ≤ c ∨ a ≤ 3 * (c + 1)) := by omega
    rw [ite_eq_right this] at hpart
    rw [show (t : ℤ) - c - 1 = ((t - c - 1 : ℕ) : ℤ) by omega,
        show (a : ℤ) - 3 * (c + 1) = ((a - 3 * (c + 1) : ℕ) : ℤ) by omega,
        countFn_Fz_eq_card, countFn_Fz_eq_card, hpart]
    push_cast; ring

theorem Pz_sub_Pz (x : ℤ) : Pz x - Pz (x - 1) = Fz (x - 1) := by
  by_cases hx : x ≤ 1
  · have h1 : Pz x = 0 := by
      by_cases h0 : x ≤ 0
      · exact Pz_nonpos h0
      · have : x = 1 := by omega
        subst this; simp [Pz, P, Pnum]
    rw [h1, Pz_nonpos (by omega), Fz_nonpos (by omega)]; ring
  · rw [show x = (x.toNat : ℤ) by omega,
        show (x.toNat : ℤ) - 1 = ((x.toNat - 1 : ℕ) : ℤ) by omega,
        Pz_nat, Pz_nat, Fz_nat, P_eq_sum, P_eq_sum]
    conv_lhs => rw [show x.toNat = (x.toNat - 1) + 1 by omega, sum_range_succ]
    push_cast; ring

theorem countFn_Pz_eq_sum (t : ℕ) (a : ℕ) :
    countFn Pz t a = ∑ w ∈ range a, countFn Fz t w := by
  induction a with
  | zero => simp [countFn]
  | succ k ih =>
    rw [sum_range_succ, ← ih,
        countFn_eq_eight Pz (fun _ h => Pz_nonpos h) (by omega : (0 : ℤ) ≤ (t : ℤ)),
        countFn_eq_eight Pz (fun _ h => Pz_nonpos h) (by omega : (0 : ℤ) ≤ (t : ℤ)),
        countFn_eq_eight Fz (fun _ h => Fz_nonpos h) (by omega : (0 : ℤ) ≤ (t : ℤ))]
    have hs : ∀ c : ℤ, Pz (((k + 1 : ℕ) : ℤ) - c) - Pz ((k : ℤ) - c) = Fz ((k : ℤ) - c) :=
      fun c => by
      have := Pz_sub_Pz (((k + 1 : ℕ) : ℤ) - c)
      rwa [show ((k + 1 : ℕ) : ℤ) - c - 1 = (k : ℤ) - c by push_cast; ring] at this
    have e1 : Pz (((k + 1 : ℕ) : ℤ) - t - 1) - Pz ((k : ℤ) - t - 1) = Fz ((k : ℤ) - t - 1) := by
      have := hs ((t : ℤ) + 1)
      rwa [show ((k + 1 : ℕ) : ℤ) - ((t : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) - t - 1 by ring,
           show (k : ℤ) - ((t : ℤ) + 1) = (k : ℤ) - t - 1 by ring] at this
    have e2 : Pz (((k + 1 : ℕ) : ℤ) - t - 2) - Pz ((k : ℤ) - t - 2) = Fz ((k : ℤ) - t - 2) := by
      have := hs ((t : ℤ) + 2)
      rwa [show ((k + 1 : ℕ) : ℤ) - ((t : ℤ) + 2) = ((k + 1 : ℕ) : ℤ) - t - 2 by ring,
           show (k : ℤ) - ((t : ℤ) + 2) = (k : ℤ) - t - 2 by ring] at this
    have e3 : Pz (((k + 1 : ℕ) : ℤ) - t - 3) - Pz ((k : ℤ) - t - 3) = Fz ((k : ℤ) - t - 3) := by
      have := hs ((t : ℤ) + 3)
      rwa [show ((k + 1 : ℕ) : ℤ) - ((t : ℤ) + 3) = ((k + 1 : ℕ) : ℤ) - t - 3 by ring,
           show (k : ℤ) - ((t : ℤ) + 3) = (k : ℤ) - t - 3 by ring] at this
    have e4 : Pz (((k + 1 : ℕ) : ℤ) - 2 * t - 3) - Pz ((k : ℤ) - 2 * t - 3) =
        Fz ((k : ℤ) - 2 * t - 3) := by
      have := hs (2 * (t : ℤ) + 3)
      rwa [show ((k + 1 : ℕ) : ℤ) - (2 * (t : ℤ) + 3) = ((k + 1 : ℕ) : ℤ) - 2 * t - 3 by ring,
           show (k : ℤ) - (2 * (t : ℤ) + 3) = (k : ℤ) - 2 * t - 3 by ring] at this
    have e5 : Pz (((k + 1 : ℕ) : ℤ) - 2 * t - 4) - Pz ((k : ℤ) - 2 * t - 4) =
        Fz ((k : ℤ) - 2 * t - 4) := by
      have := hs (2 * (t : ℤ) + 4)
      rwa [show ((k + 1 : ℕ) : ℤ) - (2 * (t : ℤ) + 4) = ((k + 1 : ℕ) : ℤ) - 2 * t - 4 by ring,
           show (k : ℤ) - (2 * (t : ℤ) + 4) = (k : ℤ) - 2 * t - 4 by ring] at this
    have e6 : Pz (((k + 1 : ℕ) : ℤ) - 2 * t - 5) - Pz ((k : ℤ) - 2 * t - 5) =
        Fz ((k : ℤ) - 2 * t - 5) := by
      have := hs (2 * (t : ℤ) + 5)
      rwa [show ((k + 1 : ℕ) : ℤ) - (2 * (t : ℤ) + 5) = ((k + 1 : ℕ) : ℤ) - 2 * t - 5 by ring,
           show (k : ℤ) - (2 * (t : ℤ) + 5) = (k : ℤ) - 2 * t - 5 by ring] at this
    have e7 : Pz (((k + 1 : ℕ) : ℤ) - 3 * t - 6) - Pz ((k : ℤ) - 3 * t - 6) =
        Fz ((k : ℤ) - 3 * t - 6) := by
      have := hs (3 * (t : ℤ) + 6)
      rwa [show ((k + 1 : ℕ) : ℤ) - (3 * (t : ℤ) + 6) = ((k + 1 : ℕ) : ℤ) - 3 * t - 6 by ring,
           show (k : ℤ) - (3 * (t : ℤ) + 6) = (k : ℤ) - 3 * t - 6 by ring] at this
    have e0 : Pz ((k + 1 : ℕ) : ℤ) - Pz (k : ℤ) = Fz (k : ℤ) := by simpa using hs 0
    linarith [e0, e1, e2, e3, e4, e5, e6, e7]

#print axioms F2z_eq_card
#print axioms pairs_card_eq
#print axioms countFn_Fz_eq_card
#print axioms cappedFn_Fz_eq_card
#print axioms countFn_Pz_eq_sum
end ProximityGap.TiltedHilbertCounts
