/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularContact

/-!
# Scalar contact allocation for the fourth-order forward chart

The local rank bound is an explicit sum of natural numbers. The only
maximization at a single exponent is the choice of a gain up to m.
A candidate gain is tested by two ceilings, one positive part and three
resource checks. No polynomial model or finite characteristic assumption
is needed for the allocation.
-/

namespace ProximityGap.TriangularContact

open Module Finset
noncomputable section

private theorem retag {e : Jet} {z c u k : ℕ} {b i j a r Z C U K : ℕ}
    (p : Plan e z c u k) (hb : e.b = b) (hi : e.i = i) (hj : e.j = j)
    (ha : e.a = a) (hr : e.r = r) (hz : z = Z) (hc : c = C) (hu : u = U) (hk : k = K) :
    Plan ⟨b,i,j,a,r⟩ Z C U K := by
  subst b i j a r Z C U K
  exact p

private theorem special (g : ℕ) : Plan ⟨g,0,0,g,0⟩ (3*g) g g (5*g) := by
  induction g with
  | zero => exact .base _
  | succ g ih =>
    apply retag (ih.pair .p0) <;> first | omega | simp only [Jet.plus]

private theorem unit₀ {n : ℕ} (hn : n ≤ 3) :
    Plan ⟨1,n,0,0,0⟩ 1 (n-2) 1 (2+n) := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact .p1
  · exact .p2
  · exact .p3
  · exact .p4

private theorem unit₁ {n i j : ℕ} (hn : n ≤ 2) (hij : i+j ≤ n) :
    Plan ⟨1,i,j,0,0⟩ (2+n-i-j) (n-1) 1 (3+n) := by
  have : (n=0 ∧ i=0 ∧ j=0) ∨ (n=1 ∧ i=0 ∧ j=0) ∨ (n=1 ∧ i=1 ∧ j=0) ∨
      (n=1 ∧ i=0 ∧ j=1) ∨ (n=2 ∧ i=0 ∧ j=0) ∨ (n=2 ∧ i=1 ∧ j=0) ∨
      (n=2 ∧ i=0 ∧ j=1) ∨ (n=2 ∧ i=2 ∧ j=0) ∨ (n=2 ∧ i=1 ∧ j=1) ∨
      (n=2 ∧ i=0 ∧ j=2) := by omega
  rcases this with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact .p5
  · exact .p6
  · exact .p7
  · exact .p8
  · exact .p9
  · exact .p10
  · exact .p11
  · exact .p12
  · exact .p13
  · exact .p14

private theorem group₀ {h n : ℕ} (hn : n ≤ 3*h) :
    Plan ⟨h,n,0,0,0⟩ h (n-2*h) h (2*h+n) := by
  induction h generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact .base _
  | succ h ih =>
    let k := min 2 n + min 1 (n-2*(h+1))
    have hk : k ≤ 3 := by omega
    have h' := ih (n := n-k) (by omega)
    apply retag ((unit₀ hk).pair h') <;> first | omega | (simp only [Jet.plus]; all_goals omega)

private theorem group₁ {v n i j : ℕ} (hn : n ≤ 2*v) (hij : i+j ≤ n) :
    Plan ⟨v,i,j,0,0⟩ (2*v+n-i-j) (n-v) v (3*v+n) := by
  induction v generalizing n i j with
  | zero =>
    obtain rfl : n = 0 := by omega
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact .base _
  | succ v ih =>
    let k := min 1 n + min 1 (n-(v+1))
    let I := min i k
    let J := min j (k-I)
    have hk : k ≤ 2 := by omega
    have hk' : I+J ≤ k := by omega
    have h' := ih (n := n-k) (i := i-I) (j := j-J) (by omega) (by omega)
    apply retag ((unit₁ hk hk').pair h') <;> first | omega | (simp only [Jet.plus]; all_goals omega)

/-- The remainder after allocating the special pivots. -/
private theorem remaining_plan {u v i j c n : ℕ}
    (hv : v ≤ u) (hn : n ≤ 2*u-v+min u c) (hi : n ≤ i+v+min v c) :
    ∃ i' j' c', i' ≤ i ∧ j' ≤ j ∧ i'+j' = min n (i+j) ∧ c' ≤ c ∧
      Plan ⟨u,i',j',0,0⟩ (u+v+n-i'-j') c' u (2*u+v+n) := by
  let A := min n (v + min v c)
  let B := n-A
  have h₀ : B ≤ 3*(u-v) := by omega
  have h₁ : A ≤ 2*v := by omega
  have hb : B ≤ i := by omega
  let I := min (i-B) A
  let J := min j (A-I)
  have hij : I+J ≤ A := by omega
  refine ⟨B+I,J,(B-2*(u-v))+(A-v),by omega,by omega,by omega,by omega,?_⟩
  apply retag ((group₀ h₀).pair (group₁ h₁ hij)) <;> first | omega | (simp only [Jet.plus]; all_goals omega)

/-- A candidate gain over the exponent in slot zero. -/
def Accepts (s : Caps) (e : Jet) (d : ℕ) : Prop :=
  let z := s.W-e.wt
  let c := s.c-e.r
  let u := max ((d+3)/4) ((d+2-c)/3)
  let v := max ((d+2-e.i-u)/3) ((d+1-e.i-u-c)/2)
  let g := d-e.i-e.j-z
  u ≤ e.b ∧ e.pos+u ≤ s.X e.total ∧ g ≤ e.a ∧ g ≤ c ∧ u+v+g ≤ z

instance (s : Caps) (e : Jet) (d : ℕ) : Decidable (Accepts s e d) := by
  unfold Accepts
  infer_instance

private theorem combine_plans {s : Caps} {e : Jet} {d z c u v g : ℕ}
    (hz : e.wt+z ≤ s.W) (hc : e.r+c ≤ s.c)
    (hb : u ≤ e.b) (hx : e.pos+u ≤ s.X e.total) (ha : g ≤ e.a)
    (hgc : g ≤ c) (hw : u+v+g ≤ z)
    (hv : v ≤ u) (hg : g ≤ v)
    (h₀ : u+v+2*g ≤ d) (h₁ : d ≤ 3*u+min u c)
    (h₂ : d ≤ e.i+u+2*v+min v c) (h₃ : d ≤ z+e.i+e.j+g) :
    Reaches s e (e.b+d) := by
  let N := d-u-v-2*g
  have hN : N ≤ 2*(u-g)-(v-g)+min (u-g) (c-g) := by omega
  have hI : N ≤ e.i+(v-g)+min (v-g) (c-g) := by omega
  obtain ⟨I,J,C,hI',hJ',hIJ,hC,p⟩ := remaining_plan (j := e.j)
    (show v-g ≤ u-g by omega) hN hI
  let rest : Jet := ⟨e.b-u, e.i-I, e.j-J, e.a-g, e.r⟩
  refine ⟨3*g+((u-g)+(v-g)+N-I-J),g+C,u,e.b+d,?_,le_rfl,by omega,by omega,hx⟩
  have h := ((special g).pair p).pair (.base rest)
  exact retag (b := e.b) (i := e.i) (j := e.j) (a := e.a) (r := e.r) h
    (by simp only [Jet.plus, rest]; omega) (by simp only [Jet.plus, rest]; omega)
    (by simp only [Jet.plus, rest]; omega) (by simp only [Jet.plus, rest]; omega)
    (by simp [Jet.plus, rest]) (by omega) (by omega) (by omega)
    (by simp only [rest]; omega)

/-- The scalar test supplies an explicit product plan, without any rank hypothesis. -/
theorem accepts_reaches {s : Caps} {e : Jet} {d : ℕ}
    (he : Fits s e) (hd : Accepts s e d) : Reaches s e (e.b+d) := by
  let c := s.c-e.r
  let z := s.W-e.wt
  let u := max ((d+3)/4) ((d+2-c)/3)
  let v := max ((d+2-e.i-u)/3) ((d+1-e.i-u-c)/2)
  let g := d-e.i-e.j-z
  change u ≤ e.b ∧ e.pos+u ≤ s.X e.total ∧ g ≤ e.a ∧ g ≤ c ∧ u+v+g ≤ z at hd
  obtain ⟨hb,hx,ha,hgc,hw⟩ := hd
  have hu : d ≤ 3*u+min u c := by omega
  have hv : d ≤ e.i+u+2*v+min v c := by omega
  have huv : v ≤ u := by omega
  have hgv : g ≤ v := by omega
  have h₀ : u+v+2*g ≤ d := by
    by_cases h : g = 0
    · have : u+v ≤ d := by omega
      omega
    · omega
  exact combine_plans (z := z) (c := c) (by have := he.2.1; omega)
    (by have := he.2.2.1; omega) hb hx ha hgc hw huv hgv h₀ hu hv (by omega)

/-- Number of accepted gains up to truncation. -/
def saving (s : Caps) (m : ℕ) (e : Jet) : ℕ :=
  ((range (m-e.b)).filter (fun l => Accepts s e (l+1))).card

/-- Fully explicit integer cost of the forward map. -/
def cost (s : Caps) (m : ℕ) : ℕ :=
  ∑ j : ↥(jets s), (m - j.val.b - saving s m j.val)

theorem budget_le_cost (s : Caps) (m : ℕ) : budget s m ≤ cost s m := by
  unfold budget cost
  apply sum_le_sum
  intro j _
  let e := j.val
  have he : Fits s e := mem_jets.mp j.property
  have basic : min m e.b ≤ depth s m e := by
    apply depth_ge (min_le_left _ _)
    exact ⟨0,0,0,e.b,.base e,min_le_right _ _,he.2.1,he.2.2.1,he.2.2.2⟩
  have hs : saving s m e ≤ depth s m e - e.b := by
    unfold saving
    rw [← card_range (depth s m e - e.b)]
    apply card_le_card
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    rw [mem_range] at h₁ ⊢
    have := depth_ge (show e.b+(l+1) ≤ m by omega) (accepts_reaches he h₂)
    omega
  change m - depth s m e ≤ m-e.b-saving s m e
  omega

/-- Contact rank bounded by one explicit sum over the capped exponent set. -/
theorem rank_le_cost {R F M : Type*} [CommRing R] [Field F]
    [AddCommGroup M] [Module F M] (s : Caps) (m : ℕ) (q : Chart R) (f : R →+ M)
    (hf : ∀ P : R, q.T^m ∣ P → f P = 0) :
    finrank F (Submodule.span F (output s q f)) ≤ cost s m :=
  (rank_le_budget s m q f hf).trans (budget_le_cost s m)

#print axioms rank_le_cost

end
end ProximityGap.TriangularContact
