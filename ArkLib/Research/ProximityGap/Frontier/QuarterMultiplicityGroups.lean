/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact multiplicities in the two highest coefficients

Group the irreducible factors of a bivariate polynomial according to
their **exact** multiplicity. Each group is squarefree. A pair `(m,d)`
records multiplicity and total vertical degree. This checks a finite
discriminant argument for weights eight and nine. The input from the
geometry consists of order pairs and a global bound on their cost.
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

end ProximityGap.QuarterMultiplicityGroups
