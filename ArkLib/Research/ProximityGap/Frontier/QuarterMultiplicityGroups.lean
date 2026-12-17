/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact multiplicities in the two highest coefficients

Group the irreducible factors of a bivariate polynomial according to
their **exact** multiplicity. Each group is squarefree. A pair `(m,d)`
records multiplicity and total vertical degree. This checks a finite
discriminant argument for weights eight and nine. The input from the
geometry consists of order pairs, discriminant and linear incidence bounds.
-/

set_option autoImplicit false
namespace ProximityGap.QuarterMultiplicityGroups

abbrev Shape := List (ℕ × ℕ)

/-- All nonempty groups in descending order of multiplicity. -/
def shapes : ℕ → ℕ → List Shape
  | 0, _ => [[]]
  | m+1, cap =>
    (List.range (cap / (m+1) + 1)).flatMap fun d =>
      (shapes m (cap - (m+1)*d)).map fun p =>
        if d = 0 then p else (m+1,d) :: p

def scale : ℕ := 1680

/-- A line uses its incidence count. A higher degree uses a multiple of
the lower bound `u(u-1)+v²` on the local discriminant. In the second
test, repeated quadratic groups are charged at half price. -/
def weight (half : Bool) (m d : ℕ) : ℕ :=
  if d = 1 then 2 * scale * m / 5
  else if half && m > 1 && d = 2 then scale * m / 4
  else scale * m / (2 * (d-1))

def debit (half : Bool) (m d u v : ℕ) : ℕ :=
  weight half m d * (if d = 1 then u else u * (u-1) + v * v)

/-- Unspent part of the vertical allowance, per unit message degree. -/
def saved (half : Bool) : Shape → ℕ
  | [] => 0
  | (m,d) :: p =>
    (if d = 1 then 0 else scale*m*d - weight half m d * (d-1) * d) + saved half p

def least (n start : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range (n+1)).foldr (fun i z => min (f i) z) start

/-- Minimize subject to lower bounds `a` on the ordinary order and `b`
on the order assigning weights 2 and 1. A horizontal zero contributes
one and two respectively. -/
def floorCost (half : Bool) : Shape → ℕ → ℕ → ℕ
  | [], a, b => scale * max a ((b+1)/2)
  | (m,d) :: p, a, b =>
    least d (scale * (a+b)) fun u =>
      least (min u (d-u)) (scale * (a+b)) fun v =>
        debit half m d u v + floorCost half p (a-m*u) (b-m*(u+v))

def test (cap : ℕ) (p : Shape) (half : Bool) : Bool :=
  let a := floorCost half p 4 (cap-3)
  let b := floorCost half p 5 (cap-2)
  a ≤ b && (100*cap+3)*scale < 196*a + 200*b + 100*saved half p

def exceptional : Shape := [(2,4),(1,1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem eight :
    (shapes 8 8).all (fun p => test 8 p false || test 8 p true) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem nine :
    (shapes 9 9).all (fun p => p == exceptional || test 9 p false || test 9 p true) =
      true := by
  decide +kernel

theorem counts : (shapes 8 8).length = 67 ∧ (shapes 9 9).length = 97 := by
  decide +kernel

#print axioms eight
#print axioms nine
#print axioms counts

/-- A nonzero group is recorded just once. Missing multiplicities have
degree zero and do not appear in the list. -/
def Valid : ℕ → Shape → Prop
  | _, [] => True
  | n, (m,d) :: p => 0 < m ∧ m ≤ n ∧ 0 < d ∧ Valid (m-1) p

def total : Shape → ℕ
  | [] => 0
  | (m,d) :: p => m*d + total p

private theorem down {a b : ℕ} {p : Shape} (h : Valid a p) (h' : a ≤ b) :
    Valid b p := by
  match p with
  | [] => trivial
  | (m,d) :: p => exact ⟨h.1, le_trans h.2.1 h', h.2.2⟩

theorem generated {n cap : ℕ} {p : Shape} (h : Valid n p) (hcap : total p ≤ cap) :
    p ∈ shapes n cap := by
  induction n generalizing cap p with
  | zero =>
    match p with
    | [] => simp [shapes]
    | (m,d) :: p => have := h.1; have := h.2.1; omega
  | succ n ih =>
    rw [shapes, List.mem_flatMap]
    by_cases ha : Valid n p
    · refine ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), List.mem_map.mpr ⟨p, ?_, by simp⟩⟩
      simpa using ih ha hcap
    match p with
    | [] => exact False.elim (ha trivial)
    | (m,d) :: p =>
      obtain ⟨hm,hn,hd,hp⟩ := h
      have H : m = n+1 := by
        by_contra e
        exact ha ⟨hm, by omega, hd, hp⟩
      subst m
      simp only [total] at hcap
      have hd' : d ≤ cap / (n+1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
        omega
      refine ⟨d, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨p, ?_, ?_⟩⟩
      · apply ih (down hp (by omega))
        omega
      · simp [Nat.ne_of_gt hd]

theorem passes {cap : ℕ} {p : Shape} (h : Valid cap p) (hc : total p ≤ cap)
    (hs : cap = 8 ∨ cap = 9) (hx : cap = 9 → p ≠ exceptional) :
    ∃ half, test cap p half = true := by
  have mem := generated h hc
  have hp : test cap p false || test cap p true := by
    rcases hs with rfl | rfl
    · exact List.all_eq_true.mp eight p mem
    · have he := List.all_eq_true.mp nine p mem
      simpa [hx rfl] using he
  rcases Bool.or_eq_true_iff.mp hp with h0 | h1
  · exact ⟨false, h0⟩
  · exact ⟨true, h1⟩

private theorem least_le {n start i : ℕ} {f : ℕ → ℕ} (hi : i ≤ n) :
    least n start f ≤ f i := by
  have hf : ∀ l : List ℕ, i ∈ l →
      l.foldr (fun j t => min (f j) t) start ≤ f i := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro h
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | ht
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih ht)
  exact hf _ (List.mem_range.mpr (by omega))

/-- From a local decomposition into a horizontal part and the order
pairs of the groups. The relation allows slack in both lower bounds. -/
inductive Site (half : Bool) : Shape → ℕ → ℕ → ℕ → Prop where
  | horizontal (a b z : ℕ) (ha : a ≤ z) (hb : b ≤ 2*z) : Site half [] a b (scale*z)
  | step {m d a b u v c : ℕ} {p : Shape} (hu : u+v ≤ d) (hv : v ≤ u)
      (rest : Site half p (a-m*u) (b-m*(u+v)) c) :
      Site half ((m,d) :: p) a b (debit half m d u v + c)

theorem Site.lower {half : Bool} {p : Shape} {a b cost : ℕ}
    (h : Site half p a b cost) : floorCost half p a b ≤ cost := by
  induction h with
  | horizontal a b z ha hb =>
    rw [floorCost]
    exact Nat.mul_le_mul_left _ (max_le ha (by omega))
  | @step m d a b u v c p hu hv rest ih =>
    rw [floorCost]
    refine (least_le (i := u) (by omega)).trans ?_
    refine (least_le (i := v) (le_min hv (by omega))).trans ?_
    exact Nat.add_le_add_left ih _

#print axioms generated
#print axioms passes
#print axioms Site.lower

open Finset

/-- A coefficient satisfying the local order demands and the global
discriminant bounds must have one of the exceptional shapes. -/
theorem reduce_shape {ι : Type*} {s : Finset ι} {hi : ι → Prop} [DecidablePred hi]
    {p : Shape} {cap D E : ℕ} (hD : 0 < D)
    (he : 100*E ≤ 3*D) (hs : 396*D ≤ 100*s.card)
    (hb : 2*D ≤ (s.filter hi).card)
    (h : Valid cap p) (hc : total p ≤ cap) (hh : cap = 8 ∨ cap = 9)
    (H : ∀ half, ∃ c : ι → ℕ,
      (∀ i ∈ s, Site half p (if hi i then 5 else 4)
        (if hi i then cap-2 else cap-3) (c i)) ∧
      (∑ i ∈ s, c i) + saved half p * D ≤ scale * (cap * D + E)) :
    cap = 9 ∧ p = exceptional := by
  by_contra hnot
  obtain ⟨half, ok⟩ := passes h hc hh (fun h9 hp => hnot ⟨h9,hp⟩)
  obtain ⟨c,hloc,hcost⟩ := H half
  let a := floorCost half p 4 (cap-3)
  let b := floorCost half p 5 (cap-2)
  have ho : a ≤ b ∧ (100*cap+3)*scale < 196*a + 200*b + 100*saved half p := by
    simpa [test, a, b] using ok
  have lc : s.card * a + (s.filter hi).card * (b-a) ≤ ∑ i ∈ s, c i := by
    calc
      _ = ∑ i ∈ s, (a + if hi i then b-a else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ _ := by
        refine sum_le_sum fun i hmem => ?_
        have hl := (hloc i hmem).lower
        by_cases hx : hi i
        · simpa [hx, Nat.add_sub_of_le ho.1, a, b] using hl
        · simpa [hx, a] using hl
  have h1 := Nat.mul_le_mul_right a hs
  have h2 := Nat.mul_le_mul_right (b-a) hb
  have h3 := Nat.mul_lt_mul_of_pos_right ho.2 hD
  have h4 := Nat.mul_le_mul_left scale he
  have h5 := congrArg (fun r : ℕ => D*r) (Nat.add_sub_of_le ho.1)
  linarith only [lc, hcost, h1, h2, h3, h4, h5]

#print axioms reduce_shape

/-- Raw data for one group at every retained site. The only global
estimate is either the graph bound (a line) or a discriminant bound. -/
def Charge {ι : Type*} (s : Finset ι) (D d e : ℕ) (u v : ι → ℕ) : Prop :=
  if d = 1 then 2 * ∑ i ∈ s, u i ≤ 5*(D+e)
  else (∑ i ∈ s, (u i * (u i - 1) + v i * v i)) ≤ (d-1)*(d*D+2*e)

/-- The budget index counts the actual weighted degrees, including
multiplicities, before the two price functions are chosen. -/
inductive Allocation {ι : Type*} (s : Finset ι) (D : ℕ) :
    Shape → ℕ → (ι → ℕ) → (ι → ℕ) → Prop where
  | horizontal {a b z : ι → ℕ} {e : ℕ} (hz : ∑ i ∈ s, z i ≤ e)
      (ho : ∀ i ∈ s, a i ≤ z i ∧ b i ≤ 2*z i) : Allocation s D [] e a b
  | group {m d e W : ℕ} {p : Shape} {a b u v : ι → ℕ}
      (hu : ∀ i ∈ s, u i + v i ≤ d ∧ v i ≤ u i)
      (hq : Charge s D d e u v)
      (rest : Allocation s D p W (fun i => a i - m*u i) (fun i => b i - m*(u i+v i))) :
      Allocation s D ((m,d) :: p) (m*(d*D+e)+W) a b

private theorem twice_weight (half : Bool) (m d : ℕ) :
    2 * weight half m d * (d-1) ≤ scale*m := by
  unfold weight
  split
  · subst d
    simp
  · split
    · rename_i h
      have hd : d = 2 := by simp at h; tauto
      subst d
      have h' := Nat.div_mul_le_self (scale*m) 4
      simp only [Nat.reduceSub, mul_one]
      omega
    · rw [mul_comm 2, mul_assoc]
      exact Nat.div_mul_le_self _ _

theorem Charge.price {ι : Type*} {s : Finset ι} {D d e : ℕ} {u v : ι → ℕ}
    (h : Charge s D d e u v) (half : Bool) (m : ℕ) :
    (∑ i ∈ s, debit half m d (u i) (v i)) + saved half [(m,d)] * D ≤
      scale * (m*(d*D+e)) := by
  by_cases hd : d = 1
  · subst d
    simp only [Charge, if_true] at h
    simp only [debit, weight, saved, if_true, add_zero, zero_mul, one_mul, ← mul_sum]
    have h₁ := Nat.mul_le_mul_left (scale*m) h
    have h₂ := Nat.mul_le_mul_right (∑ i ∈ s, u i) (Nat.div_mul_le_self (2*scale*m) 5)
    linarith only [h₁, h₂]
  · simp only [Charge, if_neg hd] at h
    simp only [debit, saved, if_neg hd, add_zero, ← mul_sum]
    have h₁ := Nat.mul_le_mul_left (weight half m d) h
    have h₂ := Nat.mul_le_mul_right e (twice_weight half m d)
    have hw : weight half m d * (d-1) ≤ scale*m := by
      have H := twice_weight half m d
      rw [mul_assoc] at H
      omega
    have h₃ := congrArg (fun z : ℕ => z*D)
      (Nat.sub_add_cancel (Nat.mul_le_mul_right d hw))
    linarith only [h₁, h₂, h₃]

theorem Allocation.price {ι : Type*} {s : Finset ι} {D W : ℕ} {p : Shape} {a b : ι → ℕ}
    (h : Allocation s D p W a b) (half : Bool) :
    ∃ c : ι → ℕ, (∀ i ∈ s, Site half p (a i) (b i) (c i)) ∧
      (∑ i ∈ s, c i) + saved half p * D ≤ scale*W := by
  induction h with
  | @horizontal a b z e hz ho =>
    refine ⟨fun i => scale*z i, fun i hi => .horizontal _ _ _ (ho i hi).1 (ho i hi).2, ?_⟩
    simpa only [saved, zero_mul, add_zero, ← mul_sum] using Nat.mul_le_mul_left scale hz
  | @group m d e W p a b u v hu hq rest ih =>
    obtain ⟨c, hloc, hc⟩ := ih
    refine ⟨fun i => debit half m d (u i) (v i) + c i,
      fun i hi => .step (hu i hi).1 (hu i hi).2 (hloc i hi), ?_⟩
    rw [sum_add_distrib]
    have hs : saved half ((m,d)::p) = saved half [(m,d)] + saved half p := by
      simp only [saved, add_zero]
    rw [hs]
    linarith only [hc, hq.price half m]

theorem classify {ι : Type*} {s : Finset ι} {hi : ι → Prop} [DecidablePred hi]
    {p : Shape} {cap D E W : ℕ} (hD : 0 < D) (he : 100*E ≤ 3*D)
    (hs : 396*D ≤ 100*s.card) (hb : 2*D ≤ (s.filter hi).card)
    (h : Valid cap p) (hc : total p ≤ cap) (hh : cap = 8 ∨ cap = 9)
    (hw : W ≤ cap * D + E)
    (raw : Allocation s D p W (fun i => if hi i then 5 else 4)
      (fun i => if hi i then cap-2 else cap-3)) :
    cap = 9 ∧ p = exceptional := by
  refine reduce_shape hD he hs hb h hc hh fun half => ?_
  obtain ⟨c, hsites, hprice⟩ := raw.price half
  exact ⟨c, hsites, hprice.trans (Nat.mul_le_mul_left _ hw)⟩

#print axioms Charge.price
#print axioms Allocation.price
#print axioms classify

end ProximityGap.QuarterMultiplicityGroups
