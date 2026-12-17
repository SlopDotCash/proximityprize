/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.SectionBoundary

/-! # From two bounded equations to three-slot counts

The first shift consists of d-w horizontal and w diagonal steps.
The second consists of u horizontal and z vertical steps. The chamber
assumption keeps the slot-zero face unchanged under horizontal shifts.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open private flat from ArkLib.Research.ProximityGap.Frontier.SectionBoundary

variable (A B : ℕ)

private theorem horizontalDrop (d u z : ℕ) (h : B+d+u+1 ≤ A) :
    (face A B d 0 0).ncard ≤ (face A B (d+u) z 0).ncard + z*(triangle A B).ncard := by
  have same : face A B (d+u) z 0 = face A B d z 0 := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [Nat.add_succ, flat A B (d+u) z (by omega)]
      exact ih (by omega)
  rw [same]
  clear same
  induction z with
  | zero => simp
  | succ z ih =>
    have step := horizontal A B d z (by omega)
    rw [Nat.succ_mul]
    omega

private theorem diagonalDrop (d w u z P : ℕ)
    (hp : ∀ s ≤ w+z, (boundary A B s).ncard ≤ P) :
    (face A B d w 1).ncard ≤
      (face A B (d+u) (w+z) 1).ncard + (u*(triangle A B).ncard + z*P) := by
  have hx : (face A B d w 1).ncard ≤
      (face A B (d+u) w 1).ncard + u*(triangle A B).ncard := by
    induction u with
    | zero => simp
    | succ u ih =>
      have h := diagonal A B (d+u) w
      rw [Nat.succ_mul, Nat.add_succ]
      simp only [Nat.succ_eq_add_one]
      omega
  induction z with
  | zero => simpa using hx
  | succ z ih =>
    have prev := ih (fun s hs => hp s (by omega))
    have step := vertical A B (d+u) (w+z)
    have bound := hp (w+z) (by omega)
    rw [Nat.succ_mul, Nat.add_succ]
    simp only [Nat.succ_eq_add_one]
    omega

private theorem shifted (k w u z P : ℕ) (ha : B+(k+w)+u ≤ A)
    (hp : ∀ s ≤ w+z, (boundary A B s).ncard ≤ P) :
    (box A B 0 0).ncard + (box A B (k+w+u) (w+z)).ncard ≤
      (box A B (k+w) w).ncard + (box A B u z).ncard +
        k*(z*(triangle A B).ncard) + w*(u*(triangle A B).ncard + z*P) := by
  induction w with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, Nat.zero_mul]
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have hi := horizontalDrop A B k u z (by omega)
      have lo := removeSlot A B k 0 0
      have high := removeSlot A B (k+u) z 0
      change (box A B (k+1) 0).ncard + _ = _ at lo
      change (box A B (k+u+1) z).ncard + _ = _ at high
      rw [Nat.succ_add, Nat.succ_mul]
      simp only [Nat.succ_eq_add_one]
      omega
  | succ w ih =>
    have prev := ih (by omega) (fun s hs => hp s (by omega))
    have hi := diagonalDrop A B (k+w) w u z P (fun s hs => hp s (by omega))
    have lo := removeSlot A B (k+w) w 1
    have high := removeSlot A B (k+w+u) (w+z) 1
    change (box A B (k+w+1) (w+1)).ncard + _ = _ at lo
    change (box A B (k+w+u+1) (w+z+1)).ncard + _ = _ at high
    rw [Nat.add_succ, Nat.succ_add, Nat.succ_add, Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    omega

open MvPolynomial Module

/-- Evaluate the actual-pair differences before enlarging any cap. -/
theorem graphInput {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {H G : MvPolynomial (Fin 5) K} (hH : Prime H) (proper : ¬ H ∣ G)
    (φ : MvPolynomial (Fin 5) K →ₐ[K] R) (hh : φ H = 0) (hg : φ G = 0)
    {d w u z P : ℕ} (hd : deg H = d) (hw : weightedTotalDegree (fun j => j.val) H = w)
    (hu : deg G = u) (hz : weightedTotalDegree (fun j => j.val) G = z)
    (hwd : w ≤ d) (ha : B+d+u ≤ A)
    (hp : ∀ s ≤ w+z, (boundary A B s).ncard ≤ P) :
    finrank K ((slice K (fun j : Fin 5 => j.val) A B 0 0).map φ.toLinearMap) ≤
      (d-w)*(z*(triangle A B).ncard) + w*(u*(triangle A B).ncard + z*P) := by
  have h := twoCuts (fun j : Fin 5 => j.val) A B hH proper φ hh hg
  rw [hd,hw,hu,hz] at h
  have h' := shifted A B (d-w) w u z P (by omega) hp
  rw [Nat.sub_add_cancel hwd] at h'
  unfold box at h'
  omega

#print axioms graphInput
end ProximityGap.SectionHilbert
