/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonTwoOrders

/-! # Weight-eight last-quadratic forward contact

The multiple of Y₄² is the only new key beyond the last-linear
support. A short integral combination recovers this input for
parameter orders zero and one. The column of weight eight suffices
from order two on. Only characteristic two is excluded.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
open Finset Polynomial
namespace ProximityGap.TraceBands.Quadratic
open Forward NewtonSylvester

def top : Key := ⟨0,0,0,2⟩

private def table : List Key :=
  ((List.range 9).flatMap fun i => (List.range 5).flatMap fun j =>
    (List.range 3).flatMap fun a => (List.range 3).map fun r =>
      (⟨i,j,a,r⟩ : Key)).filter fun f => decide (wt f ≤ 8)

def board : Finset Key := table.toFinset

theorem mem_board (e : Key) : e ∈ board ↔ wt e ≤ 8 := by
  simp only [board, List.mem_toFinset, table, List.mem_filter, List.mem_flatMap,
    List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    unfold wt at h
    exact ⟨⟨e.i, by omega, e.j, by omega, e.a, by omega, e.r, by omega, rfl⟩, h⟩

private def rowCoeff : ℕ → Key → ℤ
  | 0, ⟨6,0,0,0⟩ => 40
  | 0, ⟨4,1,0,0⟩ => 9
  | 0, ⟨3,0,1,0⟩ => -1
  | 0, ⟨2,2,0,0⟩ => 2
  | 0, ⟨2,0,0,1⟩ => 1
  | 0, ⟨1,1,1,0⟩ => -1
  | 0, ⟨0,3,0,0⟩ => 2
  | 0, ⟨0,1,0,1⟩ => -1
  | 0, ⟨0,0,2,0⟩ => 2
  | 0, ⟨5,0,0,0⟩ => -25
  | 0, ⟨3,1,0,0⟩ => -4
  | 0, ⟨2,0,1,0⟩ => 1
  | 0, ⟨4,0,0,0⟩ => 4
  | 0, ⟨0,0,0,1⟩ => -3
  | 0, ⟨0,0,1,0⟩ => -5
  | 1, ⟨7,0,0,0⟩ => -805
  | 1, ⟨5,1,0,0⟩ => -320
  | 1, ⟨4,0,1,0⟩ => -48
  | 1, ⟨3,2,0,0⟩ => -129
  | 1, ⟨3,0,0,1⟩ => 3
  | 1, ⟨2,1,1,0⟩ => -24
  | 1, ⟨1,3,0,0⟩ => -44
  | 1, ⟨1,1,0,1⟩ => 3
  | 1, ⟨1,0,2,0⟩ => -8
  | 1, ⟨0,2,1,0⟩ => -8
  | 1, ⟨0,0,1,1⟩ => 2
  | 1, ⟨6,0,0,0⟩ => 400
  | 1, ⟨4,1,0,0⟩ => 144
  | 1, ⟨3,0,1,0⟩ => 21
  | 1, ⟨2,2,0,0⟩ => 46
  | 1, ⟨1,1,1,0⟩ => 5
  | 1, ⟨0,3,0,0⟩ => 14
  | 1, ⟨0,0,2,0⟩ => -2
  | 1, ⟨5,0,0,0⟩ => -60
  | 1, ⟨3,1,0,0⟩ => -21
  | 1, ⟨2,0,1,0⟩ => -8
  | 1, ⟨4,0,0,0⟩ => -16
  | 1, ⟨2,1,0,0⟩ => -8
  | 1, ⟨3,0,0,0⟩ => -5
  | 2, ⟨0,0,0,2⟩ => 2
  | _, _ => 0

private def test (u : ℕ) : Bool :=
  table.all fun f => decide ((rowCoeff u f ≠ 0 → wt f ≤ 6+u) ∧
    (u = 2 ∨ 8 ≤ u+wt f → (table.map fun k => rowCoeff u k * (ways k f : ℤ)).sum =
      if f = top then (2 : ℤ) else 0))

set_option maxHeartbeats 4000000 in
private theorem test_ok (u : ℕ) (hu : u ≤ 2) : test u = true := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl <;> decide +kernel

private theorem coeff_test {u : ℕ} (hu : u ≤ 2) {f : Key} (hf : f ∈ board) :
    (rowCoeff u f ≠ 0 → wt f ≤ 6+u) ∧
    (u = 2 ∨ 8 ≤ u+wt f → (∑ k ∈ board, rowCoeff u k * (ways k f : ℤ)) =
      if f = top then (2 : ℤ) else 0) := by
  have h := test_ok u hu
  simp only [test,List.all_eq_true,decide_eq_true_eq] at h
  have hn : table.Nodup := by decide +kernel
  unfold board at hf ⊢
  rw [List.sum_toFinset _ hn]
  exact h f (List.mem_toFinset.mp hf)

variable {K : Type*} [Field K]
noncomputable section

/-- Coefficient at T^q Z₀^d Z^k after the forward substitution.
For each source f the parameter power spent is
d + len k + wt k - wt f, and the input ordinate power is d + len k - len f. -/
def quadraticOutput (B : Key → K[X][X]) (a y : K) (q d : ℕ) (k : Key) : K :=
  ∑ f ∈ board, (ways k f : K) *
    if len f ≤ d + len k ∧ d + len k + wt k ≤ q + wt f then
      translated B a y f (q + wt f - (d + len k + wt k)) (d + len k - len f)
    else 0

/-- Global forward contact, with cancellations between all source terms. -/
def QuadraticContact (B : Key → K[X][X]) (a y : K) (g : ℕ) : Prop :=
  ∀ q d k, q < g → quadraticOutput B a y q d k = 0

private def source (B : Key → K[X][X]) (a y : K) (u t : ℕ) (f : Key) : K :=
  if len f ≤ t ∧ 8 ≤ u + wt f then translated B a y f (u + wt f - 8) (t - len f)
  else 0

private def raw (B : Key → K[X][X]) (a y : K) (u t : ℕ) (k : Key) : K :=
  ∑ f ∈ board, (ways k f : K) * source B a y u t f

private theorem column_zero {B : Key → K[X][X]} {a y : K} {g u t : ℕ} {k : Key}
    (hc : QuadraticContact B a y g) (hl : wt k + u + t < g + 8) :
    raw B a y u t k = 0 := by
  unfold raw
  by_cases hh : len k ≤ t ∧ 8 ≤ wt k + u + t
  · rw [← hc (wt k + u + t - 8) (t - len k) k (by omega)]
    apply sum_congr rfl
    intro f _
    unfold source
    congr 1
    split <;> split
    · congr 1 <;> omega
    · omega
    · omega
    · rfl
  · apply sum_eq_zero
    intro f _
    by_cases hz : ways k f = 0
    · simp [hz]
    obtain ⟨h₁,h₂⟩ := ways_bounds hz
    have : ¬(len f ≤ t ∧ 8 ≤ u + wt f) := by omega
    simp [source, this]

private theorem recover (B : Key → K[X][X]) (a y : K) (u t : ℕ) :
    ∑ k ∈ board, (rowCoeff (min u 2) k : K) * raw B a y u t k =
      2 * source B a y u t top := by
  unfold raw
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ board, (if f = top then (2 : K) else 0) * source B a y u t f := by
      apply sum_congr rfl
      intro f hf
      by_cases h : min u 2 = 2 ∨ 8 ≤ min u 2 + wt f
      · have hh := (coeff_test (min_le_right u 2) hf).2 h
        have he := congrArg (fun z : ℤ => (z : K)) hh
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite,
          Int.cast_zero, Int.cast_ofNat] at he
        split at he
        · rename_i hh'
          rw [ite_eq_left hh', ← he, Finset.sum_mul]
          simp only [mul_assoc]
        · rename_i hh'
          rw [ite_eq_right hh', ← he, Finset.sum_mul]
          simp only [mul_assoc]
      · have hz : ¬(len f ≤ t ∧ 8 ≤ u + wt f) := by omega
        simp [source,hz]
    _ = _ := by simp [ite_mul, show top ∈ board by exact (mem_board _).mpr (by decide)]

theorem contact_bound {B : Key → K[X][X]} {a y : K} {g u j : ℕ}
    (h₂ : (2 : K) ≠ 0) (hc : QuadraticContact B a y g)
    (hm : translated B a y top u j ≠ 0) :
    g ≤ 2*u+j ∧ g ≤ u+j+2 := by
  have he : source B a y u (j+2) top = translated B a y top u j := by
    unfold source
    have ht : len top = 2 := rfl
    have hw : wt top = 8 := rfl
    rw [ht,hw,ite_eq_left (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel]
  have hb : g ≤ min u 2 + u + j := by
    by_contra! hlt
    have hz : ∑ k ∈ board, (rowCoeff (min u 2) k : K) * raw B a y u (j+2) k = 0 := by
      apply sum_eq_zero
      intro k hk
      by_cases hk' : rowCoeff (min u 2) k = 0
      · simp [hk']
      have hw := (coeff_test (min_le_right u 2) hk).1 hk'
      rw [column_zero hc (by omega : wt k + u + (j+2) < g+8),mul_zero]
    rw [recover,he] at hz
    exact mul_ne_zero h₂ hm hz
  omega

theorem top_bound {B : Key → K[X][X]} {a y : K} {g b d : ℕ}
    (h₂ : (2 : K) ≠ 0) (hc : QuadraticContact B a y g)
    (h : TwoOrders (B top) a y b d) :
    g ≤ b+d ∧ g ≤ b+2 := by
  obtain ⟨u,j,hf,he⟩ := h.first
  obtain ⟨v,k,hq,he'⟩ := h.second
  have ha := contact_bound (u := u) (j := j) h₂ hc hf.nonzero
  have hb := contact_bound (u := v) (j := k) h₂ hc hq.nonzero
  omega

#print axioms top_bound
end
end ProximityGap.TraceBands.Quadratic
