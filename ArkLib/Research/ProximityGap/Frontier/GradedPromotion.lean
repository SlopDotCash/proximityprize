/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedRank
import Mathlib.Data.Nat.Find

/-! # Applying curvature to the triangular promotion test

At fixed positive exponents i,j,a,r, the full grade is 5x+3b
before promotion, where x is the sum of positive exponents. The
unused grade bounds the number of extra factors. We identify the
order in the rank estimate with the greatest accepted promotion.
-/

set_option autoImplicit false
open Finset

namespace ProximityGap.GradedCurvature

structure Tuple where
  i : ℕ
  j : ℕ
  a : ℕ
  r : ℕ

namespace Tuple

variable (t : Tuple)

def slots : ℕ := t.i + t.j + t.a + t.r
def wt : ℕ := t.i + 2*t.j + 3*t.a + 4*t.r

/-- c is the remaining fourth-slot allowance. -/
def need (c d : ℕ) : ℕ := max ((d+3)/4) ((d-c+2)/3)

def extra (c i d : ℕ) : ℕ :=
  max ((d-i-need c d+2)/3) ((d-i-need c d-c+1)/2)

def loss (z d : ℕ) : ℕ := d-t.i-t.j-z

/-- z is the unused weight. h is the number of available factors. -/
def accept (z c h d : ℕ) : Prop :=
  need c d ≤ h ∧ t.loss z d ≤ min t.a c ∧
    need c d + extra c t.i d + t.loss z d ≤ z

instance (z c h : ℕ) : DecidablePred (t.accept z c h) :=
  fun _ => by unfold accept; infer_instance

theorem need_le {c d h : ℕ} : need c d ≤ h ↔ d ≤ 3*h + min h c := by
  unfold need
  omega

theorem need_mono (c : ℕ) : Monotone (need c) := by
  intro d e h
  rw [need_le]
  exact h.trans (need_le.mp le_rfl)

theorem extra_mono (c i : ℕ) : Monotone (extra c i) := by
  intro d e h
  have ha : need c e ≤ need c d + (e-d) := by
    rw [need_le]
    have hb : d ≤ 3*need c d + min (need c d) c := need_le.mp le_rfl
    omega
  have hb : d-i-need c d ≤ e-i-need c e := by omega
  unfold extra
  omega

theorem accept_down {z c h d e : ℕ} (hle : d ≤ e) (he : t.accept z c h e) :
    t.accept z c h d := by
  have hu := need_mono c hle
  have hv := extra_mono c t.i hle
  have hg : t.loss z d ≤ t.loss z e := by unfold loss; omega
  exact ⟨hu.trans he.1, hg.trans he.2.1, (Nat.add_le_add (Nat.add_le_add hu hv) hg).trans he.2.2⟩

def promotion (z c h : ℕ) : ℕ := Nat.findGreatest (t.accept z c h) (4*h)

theorem promotion_iff {z c h d : ℕ} :
    d ≤ t.promotion z c h ↔ t.accept z c h d := by
  unfold promotion
  constructor
  · intro hd
    apply t.accept_down hd
    exact Nat.findGreatest_spec (Nat.zero_le _) (show t.accept z c h 0 by
      simp [accept,need,extra,loss])
  · intro hd
    have hb := need_le.mp hd.1
    exact Nat.le_findGreatest (by omega) hd

theorem promotion_mono (z c : ℕ) : Monotone (t.promotion z c) := by
  intro h k hle
  have hh : t.accept z c h (t.promotion z c h) := t.promotion_iff.mp le_rfl
  exact t.promotion_iff.mpr ⟨hh.1.trans hle,hh.2⟩

theorem clipped (z c b h : ℕ) :
    t.promotion z c (min b h) = min (t.promotion z c b) (3*h+min h c) := by
  apply le_antisymm
  · have hp := t.promotion_mono z c (min_le_left b h)
    have hh : t.accept z c (min b h) (t.promotion z c (min b h)) :=
      t.promotion_iff.mp le_rfl
    exact le_min hp (need_le.mp (hh.1.trans (min_le_right _ _)))
  · rw [t.promotion_iff]
    have hb := t.promotion_iff.mp (min_le_left (t.promotion z c b) (3*h+min h c))
    exact ⟨le_min hb.1 (need_le.mpr (min_le_right _ _)), hb.2⟩

/-- All available exponents for the support W,V,k,C, assuming the
positive tuple itself is admitted. -/
def row (W V k C : ℕ) : Row where
  G := C-5*t.slots
  c := k-t.r
  s := (range (V+1)).filter fun b => b+t.slots ≤ V ∧ 5*t.slots+3*b ≤ C
  δ := t.promotion (W-t.wt) (k-t.r)
  allowed := by
    intro b hb
    have hg := (mem_filter.mp hb).2.2
    omega
  increasing := t.promotion_mono _ _

theorem order_eq (W V k C b : ℕ) :
    (t.row W V k C).order b =
      ↑(b + t.promotion (W-t.wt) (k-t.r) (min b ((C-5*t.slots-3*b)/2))) := by
  rw [t.clipped]
  simp only [Row.order,row,level,falling]
  congr 1
  omega

end Tuple

#print axioms Tuple.order_eq
end ProximityGap.GradedCurvature
