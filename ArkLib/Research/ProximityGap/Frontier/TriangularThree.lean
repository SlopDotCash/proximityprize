/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularAllocation
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderCappedLists
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Three-derivative count by slice

Specialize the four-derivative triangular plans to zero last exponent.
For fixed positive jet exponents i,j,a, sum the remaining coefficient
lengths over the zero-slot exponent by two arithmetic progressions.
-/

namespace ProximityGap.TriangularThree
open TriangularContact Finset ThirdOrderAllWidthLists
noncomputable section

/-- Capping the fourth exponent at zero gives order three. -/
def caps (W V : ℕ) : Caps := ⟨V,W,0,fun _ => V⟩

def allowance (W i j a : ℕ) : ℕ :=
  let z := W-i-2*j-3*a
  min (3*z) (min (z+i+j) ((6*z+3*i)/4))

set_option maxHeartbeats 1000000 in
private theorem accepted {e : Jet} {W V d : ℕ} (he : Fits (caps W V) e)
    (hd : d ≤ min (3*e.b) (allowance W e.i e.j e.a)) :
    Accepts (caps W V) e d := by
  let z := W-e.i-2*e.j-3*e.a
  change d ≤ min (3*e.b) (min (3*z) (min (z+e.i+e.j) ((6*z+3*e.i)/4))) at hd
  have hr : e.r = 0 := Nat.eq_zero_of_le_zero he.2.2.1
  have ht : e.b + e.pos ≤ V := he.1
  have hw : W - e.wt = z := by simp only [Jet.wt,hr,z]; omega
  let u := max ((d+3)/4) ((d+2)/3)
  let v := max ((d+2-e.i-u)/3) ((d+1-e.i-u)/2)
  have hu : u = (d+2)/3 := by omega
  have hv : v = (d+1-e.i-u)/2 := by omega
  have hz : u+v ≤ z := by omega
  unfold Accepts
  simp only [caps, hw, Nat.zero_sub, Nat.sub_zero]
  change u ≤ e.b ∧ e.pos+u ≤ V ∧ _ ∧ _ ∧ u+v+_ ≤ z
  omega

private theorem point {W V : ℕ} (m : ℕ) (e : ↥(jets (caps W V))) :
    m - depth (caps W V) m e.val ≤
      m-e.val.b-min (3*e.val.b) (allowance W e.val.i e.val.j e.val.a) := by
  let d := min (3*e.val.b) (allowance W e.val.i e.val.j e.val.a)
  have he := mem_jets.mp e.property
  have hd := accepts_reaches he (accepted he (show d ≤ d from le_rfl))
  obtain ⟨z,c,u,k,hp,hk,hz,hc,hu⟩ := hd
  have low : min m (e.val.b+d) ≤ depth (caps W V) m e.val :=
    depth_ge (min_le_left _ _) ⟨z,c,u,k,hp,(min_le_right _ _).trans hk,hz,hc,hu⟩
  omega

/-- Sum of a truncated decreasing arithmetic progression. -/
def strip (m k n : ℕ) : ℕ :=
  let r := min n ((m+k-1)/k)
  r*m - k*(r*(r-1)/2)

private theorem strip_eq (m k n : ℕ) (hk : k=1 ∨ k=4) :
    strip m k n = ∑ b ∈ range n, (m-k*b) := by
  let r := min n ((m+k-1)/k)
  have h : (∑ b ∈ range r, (m-k*b)) + k*(r*(r-1)/2) = r*m := by
    rw [← sum_range_id, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range r, m := by
        apply sum_congr rfl
        intro b hb
        rw [mem_range] at hb
        apply Nat.sub_add_cancel
        rcases hk with rfl | rfl <;> omega
      _ = _ := by simp
  have he : (∑ b ∈ range r, (m-k*b)) = ∑ b ∈ range n, (m-k*b) := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro b hb hr
    rw [mem_range] at hb hr
    rcases hk with rfl | rfl <;> omega
  change r*m-k*(r*(r-1)/2) = _
  rw [← he]
  omega

def slice (m n d : ℕ) : ℕ :=
  let p := min n ((d+2)/3)
  strip m 4 p + strip (m-d-p) 1 (n-p)

private theorem slice_eq (m n d : ℕ) :
    slice m n d = ∑ b ∈ range n, (m-b-min (3*b) d) := by
  let p := min n ((d+2)/3)
  have hp : p ≤ n := min_le_left _ _
  have hs := sum_range_add (fun b => m-b-min (3*b) d) p (n-p)
  rw [Nat.add_sub_of_le hp] at hs
  rw [hs]
  change strip m 4 p + strip (m-d-p) 1 (n-p) = _
  rw [strip_eq _ _ _ (Or.inr rfl),strip_eq _ _ _ (Or.inl rfl)]
  congr 1
  · apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    omega
  · apply sum_congr rfl
    intro b hb
    rw [mem_range] at hb
    omega

/-- Kernel evaluator. The cost is cubic in W and independent of V and m
apart from the size of the integers. -/
def fast (m W V : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => sumTo (fun i =>
      slice m (V+1-a-j-i) (allowance W i j a))
    (W+1-3*a-2*j)) ((W-3*a)/2+1)) (W/3+1)

private abbrev Index := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

private def board (W V : ℕ) : Finset Index :=
  (range (W/3+1)).sigma fun a =>
    (range ((W-3*a)/2+1)).sigma fun j =>
      (range (W+1-3*a-2*j)).sigma fun i => range (V+1-a-j-i)

private def price (m W : ℕ) (p : Index) : ℕ :=
  m-p.2.2.2-min (3*p.2.2.2) (allowance W p.2.2.1 p.2.1 p.1)

theorem budget_le_fast (m W V : ℕ) : budget (caps W V) m ≤ fast m W V := by
  classical
  let key (e : ↥(jets (caps W V))) : Index := ⟨e.val.a,e.val.j,e.val.i,e.val.b⟩
  have inj : Function.Injective key := by
    rintro ⟨⟨b,i,j,a,r⟩,he⟩ ⟨⟨b',i',j',a',r'⟩,hf⟩ eq
    have h₁ := (mem_jets.mp he).2.2.1
    have h₂ := (mem_jets.mp hf).2.2.1
    change r ≤ 0 at h₁
    change r' ≤ 0 at h₂
    have ea : a=a' := congrArg (fun p : Index => p.1) eq
    have ej : j=j' := congrArg (fun p : Index => p.2.1) eq
    have ei : i=i' := congrArg (fun p : Index => p.2.2.1) eq
    have eb : b=b' := congrArg (fun p : Index => p.2.2.2) eq
    have er : r=r' := by omega
    subst a' j' i' b' r'
    rfl
  calc
    _ ≤ ∑ p ∈ board W V, price m W p := by
      unfold budget
      refine sum_le_sum_of_injOn key inj.injOn ?_ (fun e _ => point m e)
        (fun _ _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      have he := mem_jets.mp e.property
      simp only [Fits,caps, Jet.total,Jet.pos,Jet.wt] at he
      simp only [board, key, mem_sigma, mem_range]
      omega
    _ = fast m W V := by
      simp only [fast, sumTo_eq, slice_eq, board, sum_sigma, price]

#print axioms budget_le_fast

end
end ProximityGap.TriangularThree
