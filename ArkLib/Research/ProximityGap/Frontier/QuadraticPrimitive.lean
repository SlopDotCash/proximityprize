/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuadraticForward

/-! # Quadratic contact at primitive sites

Choose a maximal-weight nonzero source in one homogeneous block.
Its own forward column has no competing summand. In particular a
primitive site of the degree-sixteen weight-eight support has contact
at most twenty-four. The argument is characteristic-free.
-/
set_option autoImplicit false
open Polynomial Finset
namespace ProximityGap.TraceBands.Quadratic

open Forward

private theorem ways_self (k : Key) : ways k k = 1 := by
  simp [ways]

private theorem ways_later {k f : Key} (h : ways k f ≠ 0) (hfk : f ≠ k) :
    wt k < wt f := by
  unfold ways at h
  dsimp only at h
  split at h
  · by_contra! hle
    unfold wt at hle
    have hi : f.i = k.i := by omega
    have hj : f.j = k.j := by omega
    have ha : f.a = k.a := by omega
    have hr : f.r = k.r := by omega
    exact hfk (by cases f; cases k; congr)
  · contradiction

variable {K : Type*} [Field K] {B : Key → K[X][X]} {a z : K} {g : ℕ}

theorem from_unit {e : Key} {j : ℕ} (hc : QuadraticContact B a z g)
    (he : wt e ≤ 8) (h : translated B a z e 0 j ≠ 0) :
    g ≤ j + len e + 8 - wt e := by
  classical
  let t := j + len e
  let U : Key → Prop := fun f => wt e ≤ wt f ∧ len f ≤ t ∧
    translated B a z f (wt f-wt e) (t-len f) ≠ 0
  have hu : (board.filter U).Nonempty := by
    exact ⟨e,mem_filter.mpr ⟨(mem_board _).mpr he,le_rfl,by dsimp [t];omega,
      by simpa [t] using h⟩⟩
  obtain ⟨k,hk,hmax⟩ := (board.filter U).exists_max_image wt hu
  obtain ⟨hk₀,hk₁,hk₂,hk₃⟩ := mem_filter.mp hk
  have hw := (mem_board _).mp hk₀
  by_contra! hbad
  have hv := hc (t + wt k - wt e) (t-len k) k (by have hh : t+8-wt e < g := hbad; omega)
  unfold quadraticOutput at hv
  rw [sum_eq_single_of_mem k hk₀] at hv
  · rw [ways_self,Nat.cast_one,one_mul,ite_eq_left (by omega),
      show t+wt k-wt e+wt k-(t-len k+len k+wt k) = wt k-wt e by omega,
      show t-len k+len k-len k = t-len k by omega] at hv
    exact hk₃ hv
  · intro f hf hfk
    by_cases hz : ways k f = 0
    · simp [hz]
    have hlt := ways_later hz hfk
    apply mul_eq_zero.mpr
    right
    split
    · by_contra hne
      apply (not_le.mpr hlt)
      apply hmax
      refine mem_filter.mpr ⟨hf,by omega,by omega,?_⟩
      rw [show t+wt k-wt e+wt f-(t-len k+len k+wt k) = wt f-wt e by omega,
        show t-len k+len k-len f = t-len f by omega] at hne
      exact hne
    · rfl

theorem primitive_cap {e : Key} (hc : QuadraticContact B a z g)
    (he : wt e ≤ 8) (hdegree : (B e).natDegree + len e ≤ 16)
    (hp : (B e).map (evalRingHom a) ≠ 0) : g ≤ 24 := by
  have hn : (taylor (C z) (B e)).map (evalRingHom a) ≠ 0 := by
    rw [map_taylor]
    simpa using hp
  obtain ⟨j,hj⟩ := support_nonempty.mpr hn
  rw [mem_support_iff,coeff_map,coe_evalRingHom] at hj
  have h : translated B a z e 0 j ≠ 0 := by rwa [translated,taylor_coeff_zero]
  have hj' : (taylor (C z) (B e)).coeff j ≠ 0 := by intro he'; simp [he'] at hj
  have hd := le_natDegree_of_ne_zero hj'
  rw [natDegree_taylor] at hd
  have hb := from_unit hc he h
  omega

#print axioms primitive_cap
end ProximityGap.TraceBands.Quadratic
