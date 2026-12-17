/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaRemovedFace
import ArkLib.Research.ProximityGap.Frontier.McaSitePackets

/-! # Contact after removing copies from a top coefficient

Write the coefficient as Q * P, with R^j dividing P. All nonlinear
factors of Q divide R. A pure term of Q pays exactly the ordinary order
at any cut. If this term is missing, each copy of R either contributes
positive horizontal order or costs an extra unit of total degree.
-/

set_option autoImplicit false
namespace ProximityGap.McaContactCut

open Polynomial Finset McaRemovedFace NewtonSylvester

variable {F : Type*} [Field F] {Q P R : F[X][X]} {y z : F}
  {j u v b r S i : ℕ}

private theorem unique {a c : ℕ} (hs : 0 < S)
    (h : Face y S i P u v) (h' : Face y S i P a c) : u = a ∧ v = c := by
  have hl := h.least _ _ h'.nonzero
  have hr := h'.least _ _ h.nonzero
  have he : v = c := by
    rcases lt_trichotomy v c with hv | hv | hv
    · exact False.elim ((h.last _ _ h'.nonzero hv).not_ge hr)
    · exact hv
    · exact False.elim ((h'.last _ _ h.nonzero hv).not_ge hl)
  subst c
  exact ⟨Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel (le_antisymm hl hr)), rfl⟩

private theorem cut (hp : P ≠ 0) (y z : F) (S : ℕ) (hi : 0 < i) :
    ∃ u v, Face y S i (taylor (C z) P) u v := by
  obtain ⟨_, he⟩ := exists_diagram (taylor (C z) P) y S (by simpa using hp)
  have h := he.face (i - 1)
  rw [Nat.sub_add_cancel hi] at h
  exact ⟨_, _, h⟩

private theorem ordinary_mul {a : ℕ} (h : Order P y z a) (hr : Order R y z r)
    (j : ℕ) : Order (R ^ j * P) y z (j * r + a) := by
  obtain ⟨u,v,hf,rfl⟩ := h
  obtain ⟨s,t,hg,rfl⟩ := hr
  refine ⟨j * s + u, j * t + v, ?_, ?_⟩
  · rw [taylor_mul, taylor_pow]
    exact (hg.pow one_pos j).mul hf one_pos
  · rw [mul_add]
    omega

/-- If R has no pure ordinate term of minimum total degree, every
exposed coefficient of P either spends at least j horizontal units or
has a total degree at least j above the ordinary order. -/
theorem gap (hp : P ≠ 0) (hdiv : R ^ j ∣ P) (hr : Order R y z r)
    (hbad : mixed y (taylor (C z) R) 0 r = 0) (hj : 0 < j)
    (hi : 0 < i) (hs : 0 < S) (hf : Face y S i (taylor (C z) P) u v) :
    ∃ a, Order P y z a ∧ (j ≤ u ∨ a + j ≤ u + v) := by
  obtain ⟨D, rfl⟩ := hdiv
  have hd := right_ne_zero_of_mul hp
  have hn : R ≠ 0 := by
    rintro rfl
    simp [zero_pow hj.ne'] at hp
  obtain ⟨a, ha⟩ := exists_order hd y z
  refine ⟨_, ordinary_mul ha hr j, ?_⟩
  obtain ⟨s,t,hg⟩ := cut hn y z S hi
  obtain ⟨e,k,hk⟩ := cut hd y z S hi
  rw [taylor_mul, taylor_pow] at hf
  obtain ⟨rfl, rfl⟩ := unique hs ((hg.pow hs j).mul hk hs) hf
  by_cases h : s = 0
  · right
    subst s
    have hgt : r + 1 ≤ t := by
      have hl := hr.le hg.nonzero
      have hne : r ≠ t := by rintro rfl; exact hg.nonzero hbad
      omega
    have ht := Nat.mul_le_mul_left j hgt
    rw [mul_add, mul_one] at ht
    have := ha.le hk.nonzero
    omega
  · exact Or.inl (Nat.le_trans (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero h))
      (Nat.le_add_right _ _))

/-- Recovery can charge any offset between min(j,u) and j for a
coefficient at horizontal order u. -/
theorem contact_of_gap {g : ℕ} {τ : ℕ → ℕ}
    (ho : Order Q y z b) (hp : P ≠ 0) (hdiv : R ^ j ∣ P) (hr : Order R y z r)
    (propagate : mixed y (taylor (C z) Q) 0 b = 0 →
      mixed y (taylor (C z) R) 0 r = 0)
    (hj : 0 < j) (hi : 0 < i) (hsi : i ≤ S)
    (hf : Face y S i (taylor (C z) P) u v)
    (hlo : min j u ≤ τ u) (hhi : ∀ a, τ a ≤ j)
    (recov : ∀ a c, mixed y (taylor (C z) (Q * P)) a c ≠ 0 → g ≤ a+c+τ a) :
    g ≤ b + (u + v + τ u) := by
  have hs := hi.trans_le hsi
  rw [taylor_mul] at recov
  by_cases h : mixed y (taylor (C z) Q) 0 b = 0
  · obtain ⟨a,ha,hgap⟩ := gap hp hdiv hr (propagate h) hj hi hs hf
    have hle := ha.le hf.nonzero
    obtain ⟨e,k,hq,he⟩ := ho
    obtain ⟨s,t,hh,ht⟩ := ha
    have hw := recov _ _ (hq.mul hh one_pos).nonzero
    have := hhi (e + s)
    omega
  · have hw := recov _ _ ((ho.fixed h hi hsi).mul hf hs).nonzero
    rw [zero_add] at hw
    omega

open McaNewtonCuts McaSite McaSitePackets

/-- A top coefficient after removing linear factors and copies beyond j.
The order of the removed part is charged once. The rest is computed
entirely from the same clipped roots as in the grid discriminants. -/
theorem packet_contact {K : Type} [Field K] {G I : Type*}
    (s : Finset G) (m : G → ℕ) (f : G → K[X][X])
    (hp : ∀ a ∈ s, (f a).IsPrimitive)
    (sep : ∀ a, ((f a).map (algebraMap K[X] (RatFunc K))).Separable)
    (c : K[X]) (hc : c ≠ 0) (y z : K) (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1)
    (Q R : K[X][X]) (ho : Order Q y z b) (hj : 0 < j)
    (hdiv : R ^ j ∣ ∏ a ∈ s, (f a) ^ m a)
    (L : Finset I) (l : I → K[X][X]) (hl : ∀ a ∈ L, (l a).IsPrimitive)
    (hd : ∀ a ∈ L, (l a).natDegree ≤ 1) (N : ℕ)
    (hdv : Q ∣ (∏ a ∈ L, l a) * R ^ N)
    (g : ℕ) (τ : ℕ → ℕ) (hlo : ∀ n, min j n ≤ τ n) (hhi : ∀ n, τ n ≤ j)
    (recov : ∀ a d, mixed y
      (taylor (C z) (Q * (C c * ∏ i ∈ s, (f i) ^ m i))) a d ≠ 0 → g ≤ a+d+τ a) :
    let chartAt := fun a => chart (f a) y z (sep a)
    ∃ n : ℕ, (n : ℚ) = c.rootMultiplicity y +
        ∑ a ∈ s, m a * ∑ r ∈ below (chartAt a).roots (chartAt a).x t, (chartAt a).x r ∧
      g ≤ b + (n + (∑ a ∈ s, m a * ((chartAt a).roots.filter fun r =>
        t ≤ (chartAt a).x r).card) + τ n) := by
  intro chartAt
  have hprod : ∏ i ∈ s, (f i) ^ m i ≠ 0 :=
    prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (hp a ha).ne_zero
  have hn : R ≠ 0 := by
    intro he
    exact hprod (zero_dvd_iff.mp (by simpa only [he, zero_pow hj.ne'] using hdiv))
  obtain ⟨r, hr⟩ := exists_order hn y z
  obtain ⟨n, he, hf⟩ := product_vertex s m f hp sep c hc y z t ht ht'
  have hi : 0 < t.num.toNat := by
    have : 0 < t.num := Rat.num_pos.mpr ht
    omega
  have hsi : t.num.toNat ≤ t.den := by
    have hq := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg t.den)
    rw [Rat.den_mul_eq_num, mul_one] at hq
    have h : t.num ≤ (t.den : ℤ) := by exact_mod_cast hq
    exact Int.toNat_le.mpr h
  refine ⟨n, he, ?_⟩
  exact contact_of_gap ho (mul_ne_zero (C_ne_zero.mpr hc) hprod)
    (dvd_mul_of_dvd_right hdiv _) hr (ho.transfer hr L l hl hd hdv)
    hj hi hsi hf (hlo n) hhi recov

#print axioms packet_contact
#print axioms gap
#print axioms contact_of_gap

end ProximityGap.McaContactCut
