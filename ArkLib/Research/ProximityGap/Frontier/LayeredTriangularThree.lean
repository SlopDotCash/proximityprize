/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayeredTriangularContact
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! # Explicit order-three rank for a weight bound depending on total degree -/
namespace ProximityGap.LayeredTriangularThree
open TriangularContact Finset ThirdOrderAllWidthLists
noncomputable section

def caps (W : ℕ → ℕ) (V : ℕ) : LayeredTriangularContact.Caps := ⟨V,W,0,fun _ => V⟩

set_option maxHeartbeats 1000000 in
-- The local expansion normalizes the nested jet-index inequalities.
private theorem accepted {e : Jet} {W V d : ℕ} (he : Fits (TriangularThree.caps W V) e)
    (hd : d ≤ min (3 * e.b) (TriangularThree.allowance W e.i e.j e.a)) :
    Accepts (TriangularThree.caps W V) e d := by
  let z := W - e.i - 2 * e.j - 3 * e.a
  change d ≤ min (3 * e.b) (min (3 * z) (min (z + e.i + e.j) ((6 * z + 3 * e.i) / 4))) at hd
  have hr : e.r = 0 := Nat.eq_zero_of_le_zero he.2.2.1
  have ht : e.b + e.pos ≤ V := he.1
  have hw : W - e.wt = z := by simp only [Jet.wt,hr,z]; omega
  let u := max ((d + 3) / 4) ((d + 2) / 3)
  let v := max ((d + 2 - e.i - u) / 3) ((d + 1 - e.i - u) / 2)
  have hu : u = (d + 2) / 3 := by omega
  have hv : v = (d + 1 - e.i - u) / 2 := by omega
  have hz : u + v ≤ z := by omega
  unfold Accepts
  simp only [TriangularThree.caps, hw, Nat.zero_sub, Nat.sub_zero]
  change u ≤ e.b ∧ e.pos + u ≤ V ∧ _ ∧ _ ∧ u + v+_ ≤ z
  omega

private theorem point {W : ℕ → ℕ} {V : ℕ} (m : ℕ)
    (e : ↥(LayeredTriangularContact.jets (caps W V))) :
    m - LayeredTriangularContact.depth (caps W V) m e.val ≤
      m - e.val.b - min (3 * e.val.b)
        (TriangularThree.allowance (W e.val.total) e.val.i e.val.j e.val.a) := by
  let d := min (3 * e.val.b)
        (TriangularThree.allowance (W e.val.total) e.val.i e.val.j e.val.a)
  have he := LayeredTriangularContact.mem_jets.mp e.property
  have he' : Fits (TriangularThree.caps (W e.val.total) V) e.val := he
  obtain ⟨z,c,u,k,hp,hk,hz,hc,hu⟩ :=
    accepts_reaches he' (accepted he' (show d ≤ d from le_rfl))
  have low : min m (e.val.b + d) ≤ LayeredTriangularContact.depth (caps W V) m e.val :=
    LayeredTriangularContact.depth_ge (min_le_left _ _)
      ⟨z,c,u,k,hp,(min_le_right _ _).trans hk,hz,hc,hu⟩
  omega

/-- One homogeneous slice of the contact bound. -/
def layer (m W t : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => sumTo (fun i =>
    if a + j + i ≤ t then
      m - (t - a - j - i) - min (3 * (t - a - j - i)) (TriangularThree.allowance W i j a)
    else 0) (W + 1 - 3 * a - 2 * j)) ((W - 3 * a) / 2 + 1)) (W / 3 + 1)

/-- Sum the separate homogeneous slices. -/
def fast (m : ℕ) (W : ℕ → ℕ) (V : ℕ) : ℕ :=
  sumTo (fun t => layer m (W t) t) (V + 1)

private abbrev Index := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
private def board (W : ℕ → ℕ) (V : ℕ) : Finset Index :=
  (range (V + 1)).sigma fun t => (range (W t / 3 + 1)).sigma fun a =>
    (range ((W t - 3 * a) / 2 + 1)).sigma fun j => range (W t + 1 - 3 * a - 2 * j)
private def price (m : ℕ) (W : ℕ → ℕ) (p : Index) : ℕ :=
  if p.2.1 + p.2.2.1 + p.2.2.2 ≤ p.1 then
    m - (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) - min (3 * (p.1 - p.2.1 - p.2.2.1 - p.2.2.2))
      (TriangularThree.allowance (W p.1) p.2.2.2 p.2.2.1 p.2.1)
  else 0

theorem budget_le_fast (m : ℕ) (W : ℕ → ℕ) (V : ℕ) :
    LayeredTriangularContact.budget (caps W V) m ≤ fast m W V := by
  classical
  let key (e : ↥(LayeredTriangularContact.jets (caps W V))) : Index :=
    ⟨e.val.total,e.val.a,e.val.j,e.val.i⟩
  have inj : Function.Injective key := by
    rintro ⟨⟨b,i,j,a,r⟩,he⟩ ⟨⟨b',i',j',a',r'⟩,hf⟩ eq
    have h₁ := (LayeredTriangularContact.mem_jets.mp he).2.2.1
    have h₂ := (LayeredTriangularContact.mem_jets.mp hf).2.2.1
    change r ≤ 0 at h₁
    change r' ≤ 0 at h₂
    have et := congrArg (fun p : Index => p.1) eq
    have ea : a=a' := congrArg (fun p : Index => p.2.1) eq
    have ej : j=j' := congrArg (fun p : Index => p.2.2.1) eq
    have ei : i=i' := congrArg (fun p : Index => p.2.2.2) eq
    change b + (i + j + a + r) = b'+(i'+j'+a'+r') at et
    have er : r=r' := by omega
    have eb : b=b' := by omega
    subst a' j' i' b' r'
    rfl
  calc
    _ ≤ ∑ p ∈ board W V, price m W p := by
      unfold LayeredTriangularContact.budget
      refine sum_le_sum_of_injOn key inj.injOn ?_ ?_ (fun _ _ _ => Nat.zero_le _)
      · intro p hp
        obtain ⟨e,_,rfl⟩ := mem_image.mp hp
        have he := LayeredTriangularContact.mem_jets.mp e.property
        simp only [LayeredTriangularContact.Fits,caps, Jet.total,Jet.pos,Jet.wt] at he
        simp only [board, key, mem_sigma, mem_range, Jet.total, Jet.pos]
        omega
      · intro e _
        have he := LayeredTriangularContact.mem_jets.mp e.property
        have hr : e.val.r = 0 := Nat.eq_zero_of_le_zero he.2.2.1
        have ht : e.val.a + e.val.j + e.val.i ≤ e.val.total := by
          simp only [Jet.total,Jet.pos]; omega
        have hb : e.val.total - e.val.a - e.val.j - e.val.i = e.val.b := by
          simp only [Jet.total,Jet.pos]; omega
        simpa only [price,key,ite_eq_left ht,hb] using point m e
    _ = fast m W V := by simp only [fast, layer, sumTo_eq, board, sum_sigma, price]


open TriangularThree
private theorem strip_eq (m k n : ℕ) (hk : k = 1 ∨ k = 4) :
    strip m k n = ∑ b ∈ range n, (m - k * b) := by
  let r := min n ((m + k - 1) / k)
  have h : (∑ b ∈ range r, (m - k * b)) + k * (r * (r - 1) / 2) = r * m := by
    rw [← sum_range_id, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range r, m := by
        apply sum_congr rfl
        intro b hb
        rw [mem_range] at hb
        apply Nat.sub_add_cancel
        rcases hk with rfl | rfl <;> omega
      _ = _ := by simp
  have he : (∑ b ∈ range r, (m - k * b)) = ∑ b ∈ range n, (m - k * b) := by
    apply sum_subset (range_mono (min_le_left _ _))
    intro b hb hr
    rw [mem_range] at hb hr
    rcases hk with rfl | rfl <;> omega
  change r * m - k * (r * (r - 1) / 2) = _
  rw [← he]
  omega

private theorem slice_eq (m n d : ℕ) :
    slice m n d = ∑ b ∈ range n, (m - b - min (3 * b) d) := by
  let p := min n ((d + 2) / 3)
  have hp : p ≤ n := min_le_left _ _
  have hs := sum_range_add (fun b => m - b - min (3 * b) d) p (n - p)
  rw [Nat.add_sub_of_le hp] at hs
  rw [hs]
  change strip m 4 p + strip (m - d - p) 1 (n - p) = _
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


private theorem shifted_sum (m d x n : ℕ) :
    (∑ t ∈ range n, if x ≤ t then m - (t - x) - min (3 * (t - x)) d else 0) =
      slice m (n - x) d := by
  rw [slice_eq]
  by_cases hx : x ≤ n
  · rw [← Nat.add_sub_of_le hx, sum_range_add]
    have hz : (∑ t ∈ range x, if x ≤ t then m - (t - x) - min (3 * (t - x)) d else 0) = 0 := by
      apply sum_eq_zero
      intro t ht
      rw [mem_range] at ht
      exact ite_eq_right (by omega)
    rw [hz,zero_add]
    apply sum_congr (by congr 1; omega)
    intro t _
    simp
  · have hn : n - x = 0 := by omega
    rw [hn,sum_range_zero]
    apply sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    exact ite_eq_right (by omega)

/-- Summing constant-weight layers recovers the fast arithmetic-progression evaluator. -/
theorem constant_fast (m W V : ℕ) : fast m (fun _ => W) V = TriangularThree.fast m W V := by
  simp only [fast,layer,TriangularThree.fast,sumTo_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he : ∀ t, t - a - j - i = t - (a + j + i) := by intro t; omega
  simp_rw [he]
  rw [shifted_sum]

#print axioms constant_fast

#print axioms budget_le_fast
end
end ProximityGap.LayeredTriangularThree
