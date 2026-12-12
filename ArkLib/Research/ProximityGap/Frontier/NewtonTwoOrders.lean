/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonFace
import ArkLib.Research.ProximityGap.Frontier.NewtonBudget

/-! # Discriminant charge from the ordinary and double parameter orders

For two exposed weights b and b+y the pair (b+y,b-y) is an admissible
Sylvester profile with denominator two. This proves the covariance
discriminant estimate without passing to valuations or adjoining roots.
-/

set_option autoImplicit false
open Polynomial Finset
namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K] {F G : K[X][X]} {a z : K} {b y d w : ℕ}

/-- Exact minima of u+j and 2u+j in the translated polynomial. -/
structure TwoOrders (F : K[X][X]) (a z : K) (b y : ℕ) : Prop where
  first : ∃ u j, Face a 1 1 (taylor (C z) F) u j ∧ u+j = b
  second : ∃ u j, Face a 2 1 (taylor (C z) F) u j ∧ 2*u+j = b+y

theorem exists_two_orders (a z : K) (h : F ≠ 0) :
    ∃ b y, TwoOrders F a z b y := by
  let R := taylor (C z) F
  have hn : R ≠ 0 := by simpa [R] using h
  obtain ⟨x,hx⟩ := exists_diagram R a 1 hn
  obtain ⟨t,ht⟩ := exists_diagram R a 2 hn
  have p := hx.face 0
  have q := ht.face 0
  have hle := p.least _ _ q.nonzero
  let b := (R.coeff (x 0)).rootMultiplicity a + x 0
  let v := 2*(R.coeff (t 0)).rootMultiplicity a + t 0
  refine ⟨b,v-b,⟨_,_,p,rfl⟩,⟨_,_,q,?_⟩⟩
  dsimp only [v,b]
  omega

theorem TwoOrders.mul (hf : TwoOrders F a z b y) (hg : TwoOrders G a z d w) :
    TwoOrders (F*G) a z (b+d) (y+w) := by
  obtain ⟨u,j,hp,he⟩ := hf.first
  obtain ⟨v,k,hq,hf'⟩ := hg.first
  obtain ⟨r,l,hr,he'⟩ := hf.second
  obtain ⟨s,n,hs,hg'⟩ := hg.second
  constructor
  · rw [taylor_mul]
    exact ⟨_,_,hp.mul hq (by decide),by omega⟩
  · rw [taylor_mul]
    exact ⟨_,_,hr.mul hs (by decide),by omega⟩

theorem two_content {P : K[X]} (hp : P ≠ 0) (a z : K) :
    TwoOrders (C P) a z (P.rootMultiplicity a) (P.rootMultiplicity a) := by
  constructor
  · rw [taylor_C]
    exact ⟨_,_,content_face a 1 1 hp,by omega⟩
  · rw [taylor_C]
    exact ⟨_,_,content_face a 2 1 hp,by omega⟩

theorem TwoOrders.le (h : TwoOrders F a z b y) {u j : ℕ}
    (hn : mixed a (taylor (C z) F) u j ≠ 0) : b ≤ u+j ∧ b+y ≤ 2*u+j := by
  obtain ⟨v,k,hp,he⟩ := h.first
  obtain ⟨r,l,hq,hf⟩ := h.second
  have h₁ := hp.least _ _ hn
  have h₂ := hq.least _ _ hn
  omega

theorem TwoOrders.bounds (h : TwoOrders F a z b y)
    (hp : F.map (evalRingHom a) ≠ 0) : y ≤ b ∧ b+y ≤ F.natDegree := by
  obtain ⟨u,j,hf,he⟩ := h.first
  have ht := (h.le hf.nonzero).2
  have hn : (taylor (C z) F).map (evalRingHom a) ≠ 0 := by
    rw [map_taylor]
    simpa using hp
  obtain ⟨k,hk⟩ := support_nonempty.mpr hn
  rw [mem_support_iff, coeff_map, coe_evalRingHom] at hk
  have hm : mixed a (taylor (C z) F) 0 k ≠ 0 := by
    rwa [mixed,taylor_coeff_zero]
  have hk' : (taylor (C z) F).coeff k ≠ 0 := by intro he'; simp [he'] at hk
  have hd := le_natDegree_of_ne_zero hk'
  rw [natDegree_taylor] at hd
  have hv := (h.le hm).2
  omega

private theorem double_fee (hy : y ≤ b) :
    (b+y)*(b+y-1)+(b-y)*(b-y-1) = 2*(b*(b-1)+y^2) := by
  have aux (n : ℕ) : n*(n-1)+n = n^2 := by
    cases n with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one,← Nat.mul_succ,sq]
  have h₁ := aux (b+y)
  have h₂ := aux (b-y)
  have h₃ := aux b
  have he : (b+y)^2 + (b-y)^2 = 2*(b^2+y^2) := by
    zify [hy]
    ring
  omega

theorem TwoOrders.discriminant (h : TwoOrders F a z b y)
    (hp : F.map (evalRingHom a) ≠ 0)
    (hd : 0 < F.natDegree) (hd' : F.derivative.natDegree = F.natDegree-1)
    (hne : resultant F F.derivative ≠ 0) {P : K[X]}
    (hP : resultant F F.derivative = F.leadingCoeff * P) :
    b*(b-1)+y^2 ≤ P.rootMultiplicity a := by
  obtain ⟨hy,ht⟩ := h.bounds hp
  let x : Fin 2 → ℕ := ![b+y,b-y]
  have hf : Profile (taylor (C z) F) a 2 x := by
    intro j hj
    have hm := TraceCentre.content_term (a := a) hj (q := 1) (by simp)
    rw [mul_one] at hm
    have ha := h.le (u := ((taylor (C z) F).coeff j).rootMultiplicity a) (j := j) hm
    rw [price,Fin.sum_univ_two]
    change b+y-j + (b-y-j) ≤ _
    omega
  have hx : ∀ i, x i ≤ F.natDegree := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change b-y ≤ _
      omega
  have hdisc := diagonal_at_mark (by decide : 0 < 2) hd hd' hf hx hne
  have hprod : F.leadingCoeff * P ≠ 0 := by rw [← hP]; exact hne
  have hfee : ∑ i, x i * (x i-1) = 2*(b*(b-1)+y^2) := by
    rw [Fin.sum_univ_two]
    exact double_fee hy
  rw [hfee,hP,rootMultiplicity_mul hprod] at hdisc
  omega

theorem two_order_budget (I : Finset K) (z : K → K) (b y : K → ℕ) {D E : ℕ}
    (hd : 0 < F.natDegree) (hd' : F.derivative.natDegree = F.natDegree-1)
    (hb : DegreeBound F F.natDegree D E 0)
    (hne : resultant F F.derivative ≠ 0)
    (hp : ∀ a ∈ I, F.map (evalRingHom a) ≠ 0)
    (h : ∀ a ∈ I, TwoOrders F a (z a) (b a) (y a)) :
    ∑ a ∈ I, (b a*(b a-1)+(y a)^2) ≤
      F.natDegree*(F.natDegree-1)*D + 2*(F.natDegree-1)*E := by
  obtain ⟨P,hP,hl⟩ := discriminant_factor hd hd' hb hne
  exact (sum_le_sum (s := I) fun a ha =>
    (h a ha).discriminant (hp a ha) hd hd' hne hP).trans
      ((TraceCentre.content_charge I P).trans hl)

#print axioms exists_two_orders
#print axioms TwoOrders.mul
#print axioms two_order_budget
end ProximityGap.NewtonSylvester
