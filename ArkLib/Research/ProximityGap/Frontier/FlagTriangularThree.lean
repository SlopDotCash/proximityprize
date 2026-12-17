/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayeredTriangularContact
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! # Order-three rank with two degree-dependent ceilings -/
namespace ProximityGap.FlagTriangularThree
open TriangularContact Finset ThirdOrderAllWidthLists
noncomputable section

def caps (W X : ℕ → ℕ) (V : ℕ) : LayeredTriangularContact.Caps := ⟨V,W,0,X⟩

set_option maxHeartbeats 1000000 in
-- The local expansion normalizes the nested jet-index inequalities.
private theorem accepted {e : Jet} {W V X d : ℕ}
    (he : Fits ⟨V, W, 0, fun _ => X⟩ e)
    (hd : d ≤ min (3 * e.b) (TriangularThree.allowance W e.i e.j e.a))
    (hx : d ≤ 3 * (X - e.pos)) : Accepts ⟨V, W, 0, fun _ => X⟩ e d := by
  let z := W - e.i - 2 * e.j - 3 * e.a
  change d ≤ min (3 * e.b) (min (3 * z) (min (z + e.i + e.j) ((6 * z + 3 * e.i) / 4))) at hd
  have hr : e.r = 0 := Nat.eq_zero_of_le_zero he.2.2.1
  have ht : e.pos ≤ X := he.2.2.2
  have hw : W - e.wt = z := by simp only [Jet.wt,hr,z]; omega
  let u := max ((d + 3) / 4) ((d + 2) / 3)
  let v := max ((d + 2 - e.i - u) / 3) ((d + 1 - e.i - u) / 2)
  have hu : u = (d + 2) / 3 := by omega
  have hv : v = (d + 1 - e.i - u) / 2 := by omega
  have hz : u + v ≤ z := by omega
  unfold Accepts
  simp only [hw, Nat.zero_sub, Nat.sub_zero]
  change u ≤ e.b ∧ e.pos + u ≤ X ∧ _ ∧ _ ∧ u + v+_ ≤ z
  omega

private theorem point {W X : ℕ → ℕ} {V : ℕ} (m : ℕ)
    (e : ↥(LayeredTriangularContact.jets (caps W X V))) :
    m - LayeredTriangularContact.depth (caps W X V) m e.val ≤
      m - e.val.b - min (3 * (X e.val.total - e.val.pos)) (min (3 * e.val.b)
        (TriangularThree.allowance (W e.val.total) e.val.i e.val.j e.val.a)) := by
  let d := min (3 * (X e.val.total - e.val.pos)) (min (3 * e.val.b)
        (TriangularThree.allowance (W e.val.total) e.val.i e.val.j e.val.a))
  have he := LayeredTriangularContact.mem_jets.mp e.property
  have he' : Fits ⟨V,W e.val.total,0,fun _ => X e.val.total⟩ e.val := he
  obtain ⟨z,c,u,k,hp,hk,hz,hc,hu⟩ :=
    accepts_reaches he' (accepted he' (min_le_right _ _) (min_le_left _ _))
  have low : min m (e.val.b + d) ≤ LayeredTriangularContact.depth (caps W X V) m e.val :=
    LayeredTriangularContact.depth_ge (min_le_left _ _)
      ⟨z,c,u,k,hp,(min_le_right _ _).trans hk,hz,hc,hu⟩
  omega

/-- One homogeneous slice of the contact bound. -/
def layer (m W X t : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun j => sumTo (fun i =>
    if a + j + i ≤ min t X then
      m - (t - a - j - i) - min (3 * (X - (a + j + i)))
        (min (3 * (t - a - j - i)) (TriangularThree.allowance W i j a))
    else 0) (W + 1 - 3 * a - 2 * j)) ((W - 3 * a) / 2 + 1)) (W / 3 + 1)

/-- Sum the separate homogeneous slices. -/
def fast (m : ℕ) (W X : ℕ → ℕ) (V : ℕ) : ℕ :=
  sumTo (fun t => layer m (W t) (X t) t) (V + 1)

private abbrev Index := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
private def board (W _X : ℕ → ℕ) (V : ℕ) : Finset Index :=
  (range (V + 1)).sigma fun t => (range (W t / 3 + 1)).sigma fun a =>
    (range ((W t - 3 * a) / 2 + 1)).sigma fun j => range (W t + 1 - 3 * a - 2 * j)
private def price (m : ℕ) (W X : ℕ → ℕ) (p : Index) : ℕ :=
  if p.2.1 + p.2.2.1 + p.2.2.2 ≤ min p.1 (X p.1) then
    m - (p.1 - p.2.1 - p.2.2.1 - p.2.2.2) - min (3 * (X p.1 - (p.2.1 + p.2.2.1 + p.2.2.2)))
      (min (3 * (p.1 - p.2.1 - p.2.2.1 - p.2.2.2))
      (TriangularThree.allowance (W p.1) p.2.2.2 p.2.2.1 p.2.1))
  else 0

theorem budget_le_fast (m : ℕ) (W X : ℕ → ℕ) (V : ℕ) :
    LayeredTriangularContact.budget (caps W X V) m ≤ fast m W X V := by
  classical
  let key (e : ↥(LayeredTriangularContact.jets (caps W X V))) : Index :=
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
    _ ≤ ∑ p ∈ board W X V, price m W X p := by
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
        have ht : e.val.a + e.val.j + e.val.i ≤ min e.val.total (X e.val.total) := by
          have hx := he.2.2.2
          change e.val.pos ≤ X e.val.total at hx
          simp only [Jet.total,Jet.pos] at *
          omega
        have hb : e.val.total - e.val.a - e.val.j - e.val.i = e.val.b := by
          simp only [Jet.total,Jet.pos]; omega
        have hp : e.val.a + e.val.j + e.val.i = e.val.pos := by simp only [Jet.pos]; omega
        have ht' : e.val.pos ≤ min e.val.total (X e.val.total) := hp ▸ ht
        simpa only [price,key,hp,ite_eq_left ht',hb] using point m e
    _ = fast m W X V := by simp only [fast, layer, sumTo_eq, board, sum_sigma, price]

#print axioms budget_le_fast
end
end ProximityGap.FlagTriangularThree
