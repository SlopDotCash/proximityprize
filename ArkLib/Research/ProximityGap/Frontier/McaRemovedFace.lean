/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaNewtonCuts

/-! # Ordinary order and exposed coefficients of the removed product

No separability is required. A pure ordinate term of minimum total
degree stays exposed at every positive cut through one.
-/
set_option autoImplicit false
namespace ProximityGap.McaRemovedFace
open Polynomial Finset NewtonSylvester McaLayerDiscriminant

variable {F : Type*} [Field F] {Q : F[X][X]} {y z : F} {b : ℕ}

/-- The order in the maximal ideal at the marked point. -/
def Order (Q : F[X][X]) (y z : F) (b : ℕ) : Prop :=
  ∃ u j, Face y 1 1 (taylor (C z) Q) u j ∧ u + j = b

theorem exists_order (h : Q ≠ 0) (y z : F) : ∃ b, Order Q y z b := by
  obtain ⟨x,hx⟩ := exists_diagram (taylor (C z) Q) y 1 (by simpa using h)
  exact ⟨_,_,_,hx.face 0,rfl⟩

theorem Order.le (h : Order Q y z b) {u j : ℕ}
    (hn : mixed y (taylor (C z) Q) u j ≠ 0) : b ≤ u+j := by
  obtain ⟨v,k,hf,he⟩ := h
  have := hf.least _ _ hn
  omega

private theorem pure (hp : Q.IsPrimitive) (y z : F) :
    ∃ k ≤ Q.natDegree, mixed y (taylor (C z) Q) 0 k ≠ 0 := by
  have hn : (taylor (C z) Q).map (evalRingHom y) ≠ 0 := by
    rw [map_taylor]
    simpa using McaNewtonCuts.primitive_specializes hp y
  obtain ⟨k,hk⟩ := support_nonempty.mpr hn
  rw [mem_support_iff, coeff_map, coe_evalRingHom] at hk
  have hk' : (taylor (C z) Q).coeff k ≠ 0 := by intro he; simp [he] at hk
  exact ⟨k,by simpa using le_natDegree_of_ne_zero hk',by rwa [mixed,taylor_coeff_zero]⟩

theorem Order.bound (h : Order Q y z b) (hp : Q.IsPrimitive) : b ≤ Q.natDegree := by
  obtain ⟨k,hk,hn⟩ := pure hp y z
  simpa using (h.le hn).trans (Nat.add_le_add_left hk 0)

/-- All extreme terms have total degree between the ordinary order and
the first surviving pure ordinate degree (hence the vertical degree). -/
theorem Order.vertex (h : Order Q y z b) (hp : Q.IsPrimitive)
    (t : ℚ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ u j, Face y t.den t.num.toNat (taylor (C z) Q) u j ∧
      b ≤ u + j ∧ u + j ≤ Q.natDegree ∧ u ≤ b := by
  have he : (t.den : ℚ) * t = t.num.toNat := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht.le)]
  have hi : 0 < t.num.toNat := by
    have hv := mul_pos (Nat.cast_pos.mpr t.den_pos : (0 : ℚ) < t.den) ht
    rw [he] at hv
    exact_mod_cast hv
  have hs : t.num.toNat ≤ t.den := by
    have hv := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg t.den)
    rw [he,mul_one] at hv
    exact_mod_cast hv
  let R := taylor (C z) Q
  obtain ⟨x,hx⟩ := exists_diagram R y t.den (by simpa [R] using hp.ne_zero)
  have hf := hx.face (t.num.toNat - 1)
  rw [Nat.sub_add_cancel hi] at hf
  refine ⟨_,_,hf,h.le hf.nonzero,?_,?_⟩
  · obtain ⟨k,hk,hn⟩ := pure hp y z
    refine le_trans (Nat.le_of_mul_le_mul_left ?_ hi) hk
    rw [mul_add]
    simpa only [mul_zero, zero_add] using
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _).trans (hf.least _ _ hn)
  · obtain ⟨v,k,hg,rfl⟩ := h
    apply Nat.le_of_mul_le_mul_left _ t.den_pos
    rw [mul_add]
    exact (Nat.le_add_right _ _).trans ((hf.least _ _ hg.nonzero).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right k hs) _))

/-- This case contributes no horizontal order to any of the cuts. -/
theorem Order.fixed (h : Order Q y z b)
    (hn : mixed y (taylor (C z) Q) 0 b ≠ 0) {S i : ℕ} (hi : 0 < i) (hs : i ≤ S) :
    Face y S i (taylor (C z) Q) 0 b := by
  refine ⟨hn,?_,?_⟩
  · intro v k hk
    rw [mul_zero,zero_add]
    have hv := Nat.mul_le_mul_left i (h.le hk)
    rw [mul_add] at hv
    exact hv.trans (Nat.add_le_add_right (Nat.mul_le_mul_right v hs) _)
  · intro v k _ hlt
    rw [mul_zero,zero_add]
    exact (Nat.mul_lt_mul_of_pos_left hlt hi).trans_le (Nat.le_add_left _ _)

theorem Order.hit (h : Order Q y z b) {f : F[X]} (hf : f.eval y = z)
    (hne : Q.eval f ≠ 0) : b ≤ (Q.eval f).rootMultiplicity y := by
  -- Specialize the argument of TraceBands.Forward.hit_dvd directly to Order.
  have hd : X ^ b ∣ taylor y (Q.eval f) := by
    have hx : (X : F[X]) ∣ taylor y (f - C z) := by
      rw [X_dvd_iff, taylor_coeff_zero, eval_sub, eval_C, hf, sub_self]
    rw [← taylor_eval_sub (C z) Q f, eval_eq_sum, sum_def, map_sum]
    apply Finset.dvd_sum
    intro j _
    rw [taylor_mul, taylor_pow]
    apply dvd_trans (pow_dvd_pow X (show b ≤ (b - j) + j by omega))
    rw [pow_add]
    refine mul_dvd_mul (X_pow_dvd_iff.mpr ?_) (pow_dvd_pow_of_dvd hx j)
    intro u hu
    by_contra hn
    have hv := h.le (u := u) (j := j) hn
    omega
  by_contra! hlt
  have hz := TraceCentre.content_term (a := y) hne (q := 1) (by simp)
  rw [mul_one] at hz
  exact hz (X_pow_dvd_iff.mp hd _ hlt)

/-- A single remaining witness pays the orders on all of its marks. -/
theorem marked_budget {D W : ℕ} (hw : Fits D W Q) {f : F[X]} (hf : f.natDegree ≤ D)
    (hne : Q.eval f ≠ 0) (sites : Finset F) (z : F → F) (b : F → ℕ)
    (hm : ∀ y ∈ sites, f.eval y = z y) (ho : ∀ y ∈ sites, Order Q y (z y) (b y)) :
    ∑ y ∈ sites, b y ≤ W := by
  apply le_trans (sum_le_sum fun y hy => (ho y hy).hit (hm y hy) hne)
  apply le_trans (sum_rootMultiplicity_le_natDegree sites)
  rw [eval_eq_sum, sum_def]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_mul_le.trans
  rw [natDegree_pow, mul_comm j]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right j hf) _).trans (hw j (mem_support_iff.mp hj))

/-- A primitive linear factor has a pure ordinate term at its ordinary order. -/
theorem linear_face (hp : Q.IsPrimitive) (hd : Q.natDegree ≤ 1) (y z : F) :
    ∃ j, Face y 1 1 (taylor (C z) Q) 0 j := by
  obtain ⟨b,h⟩ := exists_order hp.ne_zero y z
  obtain ⟨k,hk,hn⟩ := pure hp y z
  have hb := h.le hn
  refine ⟨b,h.fixed ?_ (by decide) le_rfl⟩
  by_cases he : k = b
  · rwa [← he]
  obtain ⟨u,j,hf,hu⟩ := h
  have hu' : u = 0 := by omega
  have hj : j = b := by omega
  rw [hu',hj] at hf
  exact hf.nonzero

/-- A missing pure term at the ordinary order must also be missing from
the retained product if only primitive linear factors can be discarded. -/
theorem Order.transfer {R : F[X][X]} (h : Order Q y z b) {r : ℕ} (hr : Order R y z r)
    {N : ℕ} {G : Type*} (s : Finset G) (l : G → F[X][X])
    (hp : ∀ i ∈ s, (l i).IsPrimitive) (hd : ∀ i ∈ s, (l i).natDegree ≤ 1)
    (hdv : Q ∣ (∏ i ∈ s, l i) * R ^ N) (hbad : mixed y (taylor (C z) Q) 0 b = 0) :
    mixed y (taylor (C z) R) 0 r = 0 := by
  classical
  by_contra hn
  have hprod : ∃ j, Face y 1 1 (taylor (C z) ((∏ i ∈ s, l i) * R ^ N)) 0 j := by
    clear hdv
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty,one_mul,taylor_pow]
      exact ⟨N*r,by simpa using (hr.fixed hn (i := 1) (by decide) le_rfl).pow (by decide) N⟩
    | @insert i s hi ih =>
      obtain ⟨k,hk⟩ := linear_face (hp i (mem_insert_self _ _)) (hd i (mem_insert_self _ _)) y z
      obtain ⟨j,hj⟩ := ih (fun a ha => hp a (mem_insert_of_mem ha))
        (fun a ha => hd a (mem_insert_of_mem ha))
      rw [prod_insert hi,mul_assoc,taylor_mul]
      exact ⟨k+j,hk.mul hj (by decide)⟩
  obtain ⟨T,ht⟩ := hdv
  rw [ht] at hprod
  obtain ⟨k,hk⟩ := hprod
  have ht' : T ≠ 0 := by
    intro hz
    exact hk.nonzero (by simp [hz,mixed])
  rw [taylor_mul] at hk
  obtain ⟨_,v,m,hv,_⟩ := exists_order ht' y z
  obtain ⟨u,j,hf,he⟩ := h
  have hg := hf.mul hv (by decide)
  have h₁ := hk.least _ _ hg.nonzero
  have h₂ := hg.least _ _ hk.nonzero
  have h₃ := hg.last _ _ hk.nonzero
  have hu : u = 0 := by omega
  have hj : j = b := by omega
  rw [hu,hj] at hf
  exact hf.nonzero hbad

#print axioms Order.transfer
#print axioms exists_order
#print axioms Order.bound
#print axioms Order.vertex
#print axioms Order.fixed
#print axioms marked_budget
end ProximityGap.McaRemovedFace
